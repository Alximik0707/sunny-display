#include <Arduino.h>
#include <math.h>
#include <WiFi.h>
#include <WebServer.h>
#include <Update.h>
#include <esp_now.h>
#include <esp_wifi.h>
#include <HTTPClient.h>
#include <WiFiClientSecure.h>
#include <Preferences.h>
#include <nvs.h>
#include <nvs_flash.h>
#include <SD.h>
#include <SPI.h>
#include <ArduinoJson.h>
#include <PubSubClient.h>
#include <time.h>
#include <vector>
#include <esp32_smartdisplay.h>
#include <esp_heap_caps.h>

LV_FONT_DECLARE(ru_48);
LV_FONT_DECLARE(ru_64);
LV_FONT_DECLARE(ru_24);

#define AP_NAME "SunnyDisplay"
#define AP_PASS "12345678"
#define CFG_NS  "cfg"
#define DEF_LAT "54.907"
#define DEF_LON "100.197"
#define DEF_TZ  8
#define DEF_BRT 60
#define NIGHT_BR 6
#define NIGHT_START 23
#define NIGHT_END   7
#define SUN_RAMP 45   // полурampa утреннего перехода: рассвет-45 .. рассвет+45 (итого 90 мин)
#define EVE_STEP 120  // минут плавного снижения до 30% после заката
#define GH_LOW  5
#define GH_HIGH 40
#define WKND_END 660  // в выходные ночной минимум держится до 11:00

#define NDEV 20     // слотов плиток; на экран выводятся отмеченные чекбоксом, максимум 9 (3x3)
#define NSEN 2      // крупные плитки-датчики справа, как «Теплица»
#define NROOM 8     // плитки-комнаты на вебе (группировка кнопок)
#define NSCEN 6
#define NRULE 8  // автоправила «если — то»
#define NESP 8   // слоты ESP-NOW датчиков
#define NRLY 8   // слоты ESP-NOW реле (в правилах индекс 200+слот)
#define FW_VER "1.30"
#define FW_FIX "6"
#define FW_FULL FW_VER "-fix" FW_FIX
#define FW_BUILD __DATE__ " " __TIME__
#define LOG_MAX_BYTES (128UL * 1024UL)   // порог ротации log.txt на SD
#define AUTO_BAK_DELAY_MS 3000UL          // автобэкап NVS на SD через 3 с после изменения

static Preferences prefs;
static bool sdOk = false;
static SPIClass sdSPI(FSPI);
static WebServer server(80);
static bool updErr = false;
static String updMsg = "";
static bool autoBakPending = false;
static uint32_t autoBakAt = 0;

static bool backupNvsToSD();
static void sdLog(const String &msg);

static void requestAutoBackup() {
  if (!sdOk) return;
  autoBakPending = true;
  autoBakAt = millis();
}

static unsigned long sdTotalMB() {
  if (!sdOk) return 0;
  return (unsigned long)(SD.totalBytes() / (1024ULL * 1024ULL));
}

static unsigned long sdFreeMB() {
  if (!sdOk) return 0;
  uint64_t total = SD.totalBytes();
  uint64_t used = SD.usedBytes();
  return (unsigned long)((total > used ? total - used : 0) / (1024ULL * 1024ULL));
}

static bool sdSafeName(const String &n) {
  if (!n.length() || n.length() > 64) return false;
  if (n.indexOf('/') >= 0 || n.indexOf('\\') >= 0 || n.indexOf("..") >= 0) return false;
  return true;
}

static bool  setupMode = false;
static String latSaved, lonSaved;
static int   tzSaved;
static int   brtSaved;
static int   nightBr = NIGHT_BR;
static bool  autoMode = false;
static int   sunShift = 0;
static bool  nightOverride = false;
static String evtBuf[10];
static int    evtIx = 0, evtCnt = 0;

// ---------- MQTT ----------
static WiFiClient mqttWifi;
static PubSubClient mqtt(mqttWifi);
static String mqttServer, mqttUser, mqttPass;
static int    mqttPort = 1883;
static String devLabel[NDEV], devTopic[NDEV], devVal[NDEV];
static int    devState[NDEV];
static int    devLastState[NDEV];
static bool   devAuto[NDEV];
static String devCmd[NDEV], devPay[NDEV];
static bool   devShow[NDEV];    // показывать плитку на физическом экране
static int    devIconIx[NDEV];  // иконка плитки в веб-панели
static String roomName[NROOM];   // названия плиток-комнат на вебе
static int    devRoom[NDEV];     // комната кнопки (-1 — вне комнат)
static int    devSrc[NDEV];      // 0 - MQTT, 1 - радиодатчик ESP-NOW, 2 - радиореле ESP-NOW
static int    devLink[NDEV];     // слот ESP-NOW 0..7 (-1 - не задан)
static bool   devSyncPending[NDEV]; // плитки радиослотов, ждущие перерисовки (ставится из задачи Wi-Fi)
static String senName[NSEN], senTopic[NSEN], senUnit[NSEN], senVal[NSEN];
static lv_obj_t *pSen[NSEN], *lblSenName[NSEN], *lblSen[NSEN], *lblSenUnit[NSEN];
static unsigned long lastMqttTryMs = 0;

// ---------- погода ----------
struct WxData {
  float temp; int code; int hum; float wind;
  float fTmax, fTmin; int fCode; bool ready;
  int rise, set; bool sunOk;
};
static WxData wx = {0, -1, -1, -1, 0, 0, -1, false, -1, -1, false};
static SemaphoreHandle_t wxMux = nullptr;
static unsigned long lastWeatherMs = 0;
static unsigned long lastBrightMs = 0;

static WxData wxGet();
static bool weather_icon_visible();

static float ghTemp = NAN;
static int ghAlarm = 0;
static lv_obj_t *pGh    = nullptr;
static lv_obj_t *lblGhAlarm = nullptr;

static lv_obj_t *lblTime = nullptr;
static lv_obj_t *lblDate = nullptr;
static lv_obj_t *lblTemp = nullptr;
static lv_obj_t *lblHum  = nullptr;
static lv_obj_t *lblFc   = nullptr;
static lv_obj_t *lblGh   = nullptr;
static lv_obj_t *lblInfo = nullptr;
static lv_obj_t *lblDev[NDEV];
static lv_obj_t *dotDev[NDEV];
static lv_obj_t *tileDev[NDEV];
static lv_obj_t *valDev[NDEV];

// ---------- Wi-Fi ----------
static String wifiOpts;
static unsigned long lastScanMs = 0;
static bool scanBusy = false;

// ---------- сценарии ----------
static String scenName[NSCEN], scenCmds[NSCEN];
static String scenOff[NSCEN];
static String scenStart[NSCEN], scenStop[NSCEN];
static int    scenDur[NSCEN];
static int    scenWday[NSCEN];
static String scenCondT[NSCEN], scenCondV[NSCEN];
static int    scenCondCmp[NSCEN];
static bool   scenCondActive[NSCEN];
static long   scenOnDay[NSCEN], scenOffDay[NSCEN];
static bool   scenEnabled[NSCEN];
// ---------- автоправила ----------
static bool  ruleEn[NRULE];
static int   ruleSen[NRULE];
static int   ruleDir[NRULE];    // 0 — ниже порога, 1 — выше
static float ruleThr[NRULE];
static float ruleHys[NRULE];
static int   ruleAct[NRULE];
static int   ruleActOn[NRULE];  // 1 — вкл, 0 — выкл при срабатывании
static int   ruleState[NRULE];  // применённое состояние (-1 — неизвестно)

// ---------- ESP-NOW: датчики без брокера ----------
static bool  espNowOn = false;
static bool  espNowReady = false;
static String espName[NESP];
static int   espNode[NESP];      // номер узла 0..255 или -1 — не задан
static int   espMetric[NESP];    // 1 — температура C, 2 — влажность %
static float espVal[NESP];
static bool  espSeen[NESP];
static int   espBatt[NESP];      // 0..100 или 255 — нет данных
static unsigned long espMs[NESP];

// ---------- ESP-NOW реле-узлы ----------
static String rlyName[NRLY];
static int    rlyNode[NRLY];   // номер узла или -1 — не задан
static int    rlyIdx[NRLY];    // индекс реле на узле 0..1
static int    rlyState[NRLY];  // -1 неизвестно, 0 выкл, 1 вкл
static int    rlyBatt[NRLY];   // 0..100 или 255 — нет данных
static bool   rlySeen[NRLY];
static bool   rlyThEn[NRLY];   // термостат на узле включён
static bool   rlyThInv[NRLY];  // 0 нагрев (вкл ниже порога), 1 охлаждение (вкл выше)
static float  rlyThThr[NRLY];
static float  rlyThHys[NRLY];
static unsigned long rlyMs[NRLY];
static int    rlyPos[NRLY];   // ворота: 0 ЗАКРЫТО, 1 ЧАСТИЧНО, 2 ОТКРЫТО, 3 НЕТ ДАННЫХ
static int    rlyMov[NRLY];   // ворота: 1 = движется
static int    rlyDir[NRLY];   // ворота: 0 = открывается, 1 = закрывается
static bool   rlyGate[NRLY];  // слот = ворота (Открыть/Закрыть/Стоп)

// прототипы: функции ESP-NOW определены ниже по файлу (.cpp — без автопрототипов Arduino)
static bool nowSendCmd(int node, int ridx, int st);
static bool nowSendCfg(int node, int ridx, bool en, bool inv, float thr, float hys);
static bool nowSendGate(int node, int gate, int act);
static bool condMatch(const String &pvStr, const String &cvStr, int cmp);
static int    scenIconIx[NSCEN];

// ---------- таймеры плиток: включить/выключить через N минут и/или по условию ----------
static int    tmrAct[NDEV];       // 1 — включить, 0 — выключить
static int    tmrMin[NDEV];       // минут до срабатывания (0 — таймер не настроен)
static String tmrCondT[NDEV], tmrCondV[NDEV];
static int    tmrCondCmp[NDEV];   // 0 — равно, 1 — меньше, 2 — больше
static bool   tmrCondOk[NDEV];    // условие сейчас выполнено (по MQTT-топику)
static bool   tmrOn[NDEV];        // таймер запущен
static long   tmrAt[NDEV];        // время срабатывания (unix), 0 — не запущен

// ---------- оверлей «Нет сети» ----------
static bool wifiWasConnected = false;
static unsigned long lastWifiRetryMs = 0;
static String ssidCur, passCur;

// ---------- экранирование ----------
static String htmlEsc(const String &s) {
  String r;
  r.reserve(s.length() + 8);
  for (unsigned int i = 0; i < s.length(); i++) {
    char c = s[i];
    if (c == '&') r += "&amp;";
    else if (c == '<') r += "&lt;";
    else if (c == '>') r += "&gt;";
    else if (c == '"') r += "&quot;";
    else if (c == '\'') r += "&#39;";
    else r += c;
  }
  return r;
}

static String jsonEsc(const String &s) {
  String r;
  r.reserve(s.length() + 8);
  for (unsigned int i = 0; i < s.length(); i++) {
    char c = s[i];
    if (c == '"' || c == '\\') { r += '\\'; r += c; }
    else if (c == '\n') r += "\\n";
    else if (c == '\r') r += "\\r";
    else if (c == '\t') r += "\\t";
    else if ((unsigned char)c < 0x20) { char b[8]; snprintf(b, sizeof(b), "\\u%04x", c); r += b; }
    else r += c;
  }
  return r;
}

// ---------- ночные часы ----------
static lv_obj_t *pNight = nullptr;
static lv_obj_t *lblNightSec = nullptr;
static lv_obj_t *lblNightDate = nullptr;
static lv_obj_t *lblNightFall = nullptr;
static lv_obj_t *canvasNight = nullptr;
static uint16_t *nightBuf = nullptr;
static int dgX[4], dgY;
static uint16_t lastDigit[4] = {0xFFFF, 0xFFFF, 0xFFFF, 0xFFFF};
static int lastNightState = -1;
static int lastNightMin = -1;
static unsigned long nightShowUntil = 0;

static inline uint16_t rgb565(uint32_t col) {
  return (uint16_t)(((col >> 8) & 0xF800) | ((col >> 5) & 0x07E0) | ((col >> 3) & 0x001F));
}

static void nightRect(int x0, int y0, int x1, int y1, uint16_t col) {
  if (!nightBuf) return;
  if (x1 < x0) x1 = x0;
  if (y1 < y0) y1 = y0;
  if (x0 < 0) x0 = 0;
  if (y0 < 0) y0 = 0;
  if (x1 >= 800) x1 = 799;
  if (y1 >= 480) y1 = 479;
  for (int y = y0; y <= y1; y++) {
    uint16_t *row = nightBuf + (uint32_t)y * 800 + x0;
    for (int x = x0; x <= x1; x++) *row++ = col;
  }
}

static void invArea(int x0, int y0, int x1, int y1) {
  if (!canvasNight) return;
  if (x0 < 0) x0 = 0;
  if (y0 < 0) y0 = 0;
  if (x1 >= 800) x1 = 799;
  if (y1 >= 480) y1 = 479;
  lv_area_t a;
  a.x1 = x0; a.y1 = y0; a.x2 = x1; a.y2 = y1;
  lv_obj_invalidate_area(canvasNight, &a);
}

static const uint8_t SEGMAP[10] = {
  0b0111111, 0b0000110, 0b1011011, 0b1001111, 0b1100110,
  0b1101101, 0b1111101, 0b0000111, 0b1111111, 0b1101111
};

static void drawSegDigit(int ox, int oy, int w, int h, int t, int d) {
  uint8_t s = SEGMAP[d];
  int mid = h / 2;
  uint16_t col = rgb565(0xffb74d);
  if (s & 1)  nightRect(ox, oy, ox + w, oy + t, col);
  if (s & 2)  nightRect(ox + w - t, oy, ox + w, oy + mid - t / 2, col);
  if (s & 4)  nightRect(ox + w - t, oy + mid + t / 2, ox + w, oy + h, col);
  if (s & 8)  nightRect(ox, oy + h - t, ox + w, oy + h, col);
  if (s & 16) nightRect(ox, oy + mid + t / 2, ox + t, oy + h, col);
  if (s & 32) nightRect(ox, oy, ox + t, oy + mid - t / 2, col);
  if (s & 64) nightRect(ox, oy + mid - t / 2, ox + w, oy + mid + t / 2, col);
}

static void drawNightTime(int hh, int mm) {
  if (!canvasNight || !nightBuf) return;
  const int w = 140, h = 260, t = 30;
  int d[4] = {hh / 10, hh % 10, mm / 10, mm % 10};
  for (int i = 0; i < 4; i++) {
    if (d[i] == lastDigit[i]) continue;
    nightRect(dgX[i], dgY, dgX[i] + w, dgY + h, 0x0000);
    drawSegDigit(dgX[i], dgY, w, h, t, d[i]);
    invArea(dgX[i] - 2, dgY - 2, dgX[i] + w + 2, dgY + h + 2);
    lastDigit[i] = d[i];
  }
  lastNightMin = hh * 60 + mm;
}

// ---------- иконки погоды ----------
static const int IC = 48;
static uint32_t icon_buf[IC * IC];
static lv_obj_t *canvasIcon = nullptr;
static int lastKind = -1;
static int  curDX = 0, curDY = 0;
static bool curWrap = false;
static bool curVWrap = false;

static void ipx(int x, int y, uint32_t col) {
  x += curDX; y += curDY;
  if (curWrap)  x = ((x % IC) + IC) % IC;
  if (curVWrap) y = ((y % IC) + IC) % IC;
  if (x < 0 || y < 0 || x >= IC || y >= IC) return;
  lv_canvas_set_px(canvasIcon, x, y, lv_color_hex(col), LV_OPA_COVER);
}

static void ico_circle(int cx, int cy, int r, uint32_t col) {
  for (int y = -r; y <= r; y++)
    for (int x = -r; x <= r; x++)
      if (x * x + y * y <= r * r) ipx(cx + x, cy + y, col);
}

static void ico_line(int x0, int y0, int x1, int y1, int w, uint32_t col) {
  int dx = abs(x1 - x0), dy = abs(y1 - y0);
  int sx = x0 < x1 ? 1 : -1, sy = y0 < y1 ? 1 : -1, err = dx - dy;
  for (;;) {
    for (int oy = -w / 2; oy <= w / 2; oy++)
      for (int ox = -w / 2; ox <= w / 2; ox++)
        ipx(x0 + ox, y0 + oy, col);
    if (x0 == x1 && y0 == y1) break;
    int e2 = 2 * err;
    if (e2 > -dy) { err -= dy; x0 += sx; }
    if (e2 < dx)  { err += dx; y0 += sy; }
  }
}

static void ico_cloud(uint32_t col) {
  ico_circle(16, 27, 8, col);
  ico_circle(27, 22, 11, col);
  ico_circle(38, 27, 8, col);
  for (int y = 27; y <= 34; y++)
    for (int x = 12; x <= 41; x++)
      ipx(x, y, col);
}

static const int NPH = 24;
static int icoPhase = 0;

static void draw_icon(int kind, int ph) {
  if (!canvasIcon) return;
  lv_canvas_fill_bg(canvasIcon, lv_color_black(), LV_OPA_TRANSP);
  curWrap = false; curVWrap = false; curDX = 0; curDY = 0;
  switch (kind) {
    case 0: {
      ico_circle(24, 24, 8, 0xffd54f);
      for (int i = 0; i < 8; i++) {
        float a = i * 3.14159f / 4 + ph * (3.14159f / (2 * NPH));
        int len = 15 + (((ph + i * 3) % 8) < 4 ? 2 : -2);
        ico_line(24 + (int)(cosf(a) * 12), 24 + (int)(sinf(a) * 12),
                 24 + (int)(cosf(a) * len), 24 + (int)(sinf(a) * len), 2, 0xffd54f);
      }
      break;
    }
    case 1: {
      curWrap = true;
      curDX = -ph;
      ico_cloud(0xcfd8dc);
      curDX = 14 - ph * 2;
      ico_circle(36, 34, 5, 0xb0bec5);
      ico_circle(41, 37, 4, 0xb0bec5);
      break;
    }
    case 2: {
      int d1 = (int)(sinf(ph * 6.28318f / NPH) * 5);
      curDX = d1;      ico_line(10, 16, 38, 16, 3, 0x9e9e9e);
      curDX = -d1;     ico_line(6, 23, 34, 23, 3, 0x9e9e9e);
      curDX = d1 / 2;  ico_line(12, 30, 42, 30, 3, 0x9e9e9e);
      curDX = -d1 / 2; ico_line(8, 37, 30, 37, 3, 0x9e9e9e);
      break;
    }
    case 3:
    case 4: {
      const int xs[3] = {18, 26, 34};
      int ndrop = (kind == 3) ? 2 : 3;
      for (int i = 0; i < ndrop; i++) {
        int d = (ph * 2 + i * 8) % 12;
        curDY = d;
        ico_line(xs[i], 36, xs[i] - 4, 42, 2, 0x4fc3f7);
        curDY = d - 12;
        ico_line(xs[i], 36, xs[i] - 4, 42, 2, 0x4fc3f7);
      }
      curDY = 0;
      curWrap = true;
      curDX = -ph / 2;
      ico_cloud(0xb0bec5);
      break;
    }
    case 5: {
      curVWrap = true;
      curDY = ph * 2;
      const int xs[4] = {12, 22, 32, 40};
      const int yb[4] = {10, 26, 2, 34};
      for (int i = 0; i < 4; i++) {
        curDX = (int)(sinf((ph + i * 6) * 6.28318f / NPH) * 3);
        ico_circle(xs[i], yb[i], 2, 0xe3f2fd);
      }
      break;
    }
    case 6: {
      curWrap = true;
      curDX = -ph / 2;
      ico_cloud(0x78909c);
      curWrap = false; curDX = 0;
      if ((ph % 8) < 5) {
        ico_line(27, 34, 23, 41, 3, 0xffd54f);
        ico_line(23, 41, 29, 41, 3, 0xffd54f);
        ico_line(29, 41, 25, 47, 3, 0xffd54f);
      }
      break;
    }
  }
}

static int wmo_kind(int c) {
  if (c == 0) return 0;
  if (c <= 3) return 1;
  if (c == 45 || c == 48) return 2;
  if (c >= 51 && c <= 57) return 3;
  if ((c >= 61 && c <= 67) || (c >= 80 && c <= 82)) return 4;
  if ((c >= 71 && c <= 77) || c == 85 || c == 86) return 5;
  if (c >= 95) return 6;
  return 1;
}

static void icon_cb(lv_timer_t *) {
  if (!weather_icon_visible()) return;
  if (!wxMux) return;
  WxData c = wxGet();
  if (!c.ready || !canvasIcon) return;
  icoPhase = (icoPhase + 1) % NPH;
  draw_icon(wmo_kind(c.code), icoPhase);
}

// ---------- SVG-иконки для сценариев и плиток ----------
static const char *IC_PATHS[] = {
  "<path d='M9 18h6'/><path d='M10 21h4'/><path d='M12 3a6 6 0 0 0-4 10.4c.7.7 1.3 1.4 1.4 2.6h5.2c.1-1.2.7-1.9 1.4-2.6A6 6 0 0 0 12 3z'/>",           // 0 лампа
  "<path d='M14 14.5V5a2 2 0 0 0-4 0v9.5a4 4 0 1 0 4 0z'/><path d='M12 10v6'/>",                                                                       // 1 термометр
  "<path d='M12 3s6 6.4 6 10.5a6 6 0 0 1-12 0C6 9.4 12 3 12 3z'/>",                                                                                    // 2 капля
  "<path d='M3 8h9.5a2.5 2.5 0 1 0-2.5-2.5'/><path d='M3 12h13.5a2.5 2.5 0 1 1-2.5 2.5'/><path d='M3 16h6a2 2 0 1 1-2 2'/>",                           // 3 вентиляция
  "<rect x='4' y='4' width='16' height='16' rx='4'/><path d='M9 9v2'/><path d='M15 9v2'/><path d='M9 15h6'/>",                                         // 4 розетка
  "<rect x='6' y='3' width='12' height='18' rx='1.5'/><path d='M14.5 12h.01'/>",                                                                       // 5 дверь
  "<rect x='4' y='3' width='16' height='18' rx='1.5'/><path d='M12 3v18'/><path d='M8 3v5'/><path d='M16 3v5'/>",                                      // 6 шторы
  "<rect x='5' y='11' width='14' height='9' rx='2'/><path d='M8 11V7a4 4 0 0 1 8 0v4'/>",                                                              // 7 замок
  "<path d='M6 9a6 6 0 0 1 12 0c0 6 1.5 7 1.5 7h-15S6 15 6 9z'/><path d='M10.5 20a1.8 1.8 0 0 0 3 0'/>",                                               // 8 звонок
  "<rect x='3' y='5' width='18' height='16' rx='2'/><path d='M8 3v4'/><path d='M16 3v4'/><path d='M3 10h18'/>",                                        // 9 расписание
  "<circle cx='12' cy='13' r='8'/><path d='M12 9v4l3 2'/><path d='M9 2h6'/>",                                                                          // 10 таймер
  "<path d='M8.5 14.5A2.5 2.5 0 0 0 11 12c0-1.38-.5-2-1-3-1.07-2.14-.22-4.05 2-6 .5 2.5 2 4.9 4 6.5 2 1.6 3 3.5 3 5.5a7 7 0 1 1-14 0c0-1.15.43-2.29 1-3a2.5 2.5 0 0 0 2.5 3z'/>", // 11 обогрев
  "<path d='M12 3v18'/><path d='M5 7.5l14 9'/><path d='M19 7.5l-14 9'/>",                                                                              // 12 мороз
  "<path d='M12 21v-8'/><path d='M12 13c0-4 3-6.5 7-6.5 0 4-3 6.5-7 6.5z'/><path d='M12 13c0-3.2-2.4-5.2-6-5.2 0 3.2 2.4 5.2 6 5.2z'/>",              // 13 растение
  "<circle cx='12' cy='12' r='4'/><path d='M12 2v2'/><path d='M12 20v2'/><path d='M4.9 4.9l1.4 1.4'/><path d='M17.7 17.7l1.4 1.4'/><path d='M2 12h2'/><path d='M20 12h2'/><path d='M4.9 19.1l1.4-1.4'/><path d='M17.7 6.3l1.4-1.4'/>", // 14 солнце
  "<path d='M21 12.8A9 9 0 1 1 11.2 3a7 7 0 0 0 9.8 9.8z'/>"                                                                                           // 15 ночь
};
static const int NIC = sizeof(IC_PATHS) / sizeof(IC_PATHS[0]);
static const char *IC_NAMES[NIC] = {
  "лампа", "термометр", "вода", "вентиляция", "розетка", "дверь", "шторы", "замок",
  "звонок", "расписание", "таймер", "обогрев", "мороз", "растение", "солнце", "ночь"
};

static String icoSvg(int ix) {
  if (ix < 0 || ix >= NIC) ix = 0;
  String s;
  s.reserve(240);
  s = "<svg viewBox='0 0 24 24' fill='none' stroke='currentColor' stroke-width='2' stroke-linecap='round' stroke-linejoin='round'>";
  s += IC_PATHS[ix];
  s += "</svg>";
  return s;
}

static const char *wd_ru[7] = {"Воскресенье", "Понедельник", "Вторник", "Среда",
                               "Четверг", "Пятница", "Суббота"};
static const char *mo_ru[12] = {"января", "февраля", "марта", "апреля", "мая", "июня",
                                "июля", "августа", "сентября", "октября", "ноября", "декабря"};

static void build_tz_string(char *buf, size_t n) {
  if (tzSaved >= 0) snprintf(buf, n, "UTC-%d", tzSaved);
  else snprintf(buf, n, "UTC+%d", -tzSaved);
}

static void apply_tz() {
  char buf[16];
  build_tz_string(buf, sizeof(buf));
  setenv("TZ", buf, 1);
  tzset();
}

static int parseHM(const String &s) {
  int t = s.indexOf('T');
  if (t < 0 || (int)s.length() < t + 6) return -1;
  int h = s.substring(t + 1, t + 3).toInt();
  int m = s.substring(t + 4, t + 6).toInt();
  if (h < 0 || h > 23 || m < 0 || m > 59) return -1;
  return h * 60 + m;
}

static int parseClock(const String &s) {
  int c = s.indexOf(':');
  if (c <= 0) return -1;
  int h = s.substring(0, c).toInt();
  int m = s.substring(c + 1).toInt();
  if (h < 0 || h > 23 || m < 0 || m > 59) return -1;
  return h * 60 + m;
}

static bool isNight() {
  time_t now = time(nullptr);
  struct tm t;
  localtime_r(&now, &t);
  return (t.tm_hour >= NIGHT_START || t.tm_hour < NIGHT_END);
}

static void logEvent(const String &s) {
  time_t now = time(nullptr);
  struct tm t;
  localtime_r(&now, &t);
  char ts[8];
  snprintf(ts, sizeof(ts), "%02d:%02d", t.tm_hour, t.tm_min);
  String e = String(ts) + " " + s;
  if (e.length() > 90) e = e.substring(0, 90);
  evtBuf[evtIx] = e;
  evtIx = (evtIx + 1) % 10;
  if (evtCnt < 10) evtCnt++;
}

static String upTimeStr() {
  uint32_t s = millis() / 1000;
  int d = s / 86400;
  s %= 86400;
  char b[24];
  snprintf(b, sizeof(b), "%d дн %02u:%02u", d, (unsigned)(s / 3600), (unsigned)((s % 3600) / 60));
  return String(b);
}

static void timeStrs(String &hm, String &dt) {
  time_t now = time(nullptr);
  struct tm t;
  localtime_r(&now, &t);
  if (t.tm_year < 100) { hm = "--:--:--"; dt = ""; return; }
  static const char *WDS[7] = {"вс", "пн", "вт", "ср", "чт", "пт", "сб"};
  static const char *MOS[12] = {"янв", "фев", "мар", "апр", "май", "июн",
                                "июл", "авг", "сен", "окт", "ноя", "дек"};
  char b[12];
  snprintf(b, sizeof(b), "%02d:%02d:%02d", t.tm_hour, t.tm_min, t.tm_sec);
  hm = b;
  dt = String(WDS[t.tm_wday]) + ", " + String(t.tm_mday) + " " + MOS[t.tm_mon];
}

static String payFor(int i, int on) {
  String p = devPay[i];
  if (!p.length()) p = "1|0";
  int bar = p.indexOf('|');
  String a = (bar > 0) ? p.substring(0, bar) : p;
  String b = (bar > 0) ? p.substring(bar + 1) : String("0");
  if (!a.length()) a = "1";
  if (!b.length()) b = "0";
  return on ? a : b;
}

static String cmdTopicFor(int i) {
  if (devCmd[i].length()) return devCmd[i];
  String nt = devTopic[i];
  int sp = nt.lastIndexOf('/');
  return (sp > 0) ? nt.substring(0, sp) + "/Set" : nt;
}

// «топик» плитки для веба: MQTT-топик или псевдо-топик радиослота (E{n} — датчик, R{n} — реле)
static String devKey(int i) {
  if (devSrc[i] == 1) return "E" + String(devLink[i]);
  if (devSrc[i] == 2) return "R" + String(devLink[i]);
  return devTopic[i];
}

static WxData wxGet() {
  WxData c = wx;
  if (!wxMux) return c;
  xSemaphoreTake(wxMux, portMAX_DELAY);
  c = wx;
  xSemaphoreGive(wxMux);
  return c;
}

static bool weather_icon_visible() {
  return !(pNight && !lv_obj_is_hidden(pNight));
}

static int targetBrightness() {
  if (nightOverride) return nightBr;
  if (!autoMode) return brtSaved;
  WxData c = wxGet();
  time_t now = time(nullptr);
  struct tm t;
  localtime_r(&now, &t);
  bool weekend = (t.tm_wday == 0 || t.tm_wday == 6);

  if (c.sunOk && c.rise >= 0 && c.set > c.rise) {
    int nowX = t.tm_hour * 60 + t.tm_min;
    int rise = c.rise + sunShift;
    if (rise < 0) rise += 1440;
    int set = c.set + sunShift;
    if (set < rise) set += 1440;
    bool early = (nowX < rise);
    int nowMin = early ? nowX + 1440 : nowX;
    int rise2 = rise + 1440;
    int nightEndMin = weekend ? (early ? 1440 + WKND_END : WKND_END) : 0;

    if (weekend) {
      if (nowMin < nightEndMin) return nightBr;
      int rampStart = (rise > nightEndMin ? rise : nightEndMin) - SUN_RAMP;
      if (rampStart < nightEndMin) rampStart = nightEndMin;
      if (nowMin < rampStart) return nightBr;
      if (nowMin < rampStart + 2 * SUN_RAMP) {
        float p = (float)(nowMin - rampStart) / (2.0f * SUN_RAMP);
        int v = nightBr + (int)(p * (brtSaved - nightBr));
        if (v > brtSaved) v = brtSaved;
        return v;
      }
    } else if (early) {
      if (nowMin < rise2 - SUN_RAMP) return nightBr;
      float p = (float)(nowMin - (rise2 - SUN_RAMP)) / (2.0f * SUN_RAMP);
      int v = nightBr + (int)(p * (brtSaved - nightBr));
      if (v > brtSaved) v = brtSaved;
      return v;
    }

    if (nowMin <= set) return brtSaved;
    int low = (brtSaved < 30) ? brtSaved : 30;
    if (nowMin <= set + EVE_STEP) {
      float p = (float)(nowMin - set) / (float)EVE_STEP;
      int v = brtSaved - (int)(p * (brtSaved - low));
      if (v < low) v = low;
      return v;
    }
    return low;
  }

  if (weekend)
    return (t.tm_hour >= 11 && t.tm_hour < NIGHT_START) ? brtSaved : nightBr;
  return isNight() ? nightBr : brtSaved;
}

static void applyBrightness() {
  smartdisplay_lcd_set_backlight(targetBrightness() / 100.0f);
}

static bool nightClockActive() {
  if (setupMode || ghAlarm) return false;
  if (nightOverride) return true;
  if (!autoMode) return false;
  return (targetBrightness() <= nightBr + 1);
}

static uint32_t lv_tick_cb() {
  return millis();
}

// ---------- погода ----------
static void fetchWeather() {
  if (WiFi.status() != WL_CONNECTED) return;
  lastWeatherMs = millis();
  WiFiClientSecure client;
  client.setInsecure();
  HTTPClient http;
  String url = "https://api.open-meteo.com/v1/forecast?latitude=" + latSaved +
               "&longitude=" + lonSaved +
               "&current=temperature_2m,weather_code,relative_humidity_2m,wind_speed_10m"
               "&daily=temperature_2m_max,temperature_2m_min,weather_code,sunrise,sunset"
               "&wind_speed_unit=ms&forecast_days=2&timezone=auto";
  if (!http.begin(client, url)) return;
  int code = http.GET();
  if (code == 200) {
    JsonDocument doc;
    if (deserializeJson(doc, http.getString()) == DeserializationError::Ok) {
      int r = parseHM(doc["daily"]["sunrise"][0] | "");
      int s = parseHM(doc["daily"]["sunset"][0] | "");
      float tC = doc["current"]["temperature_2m"] | 0.0f;
      int   cC = doc["current"]["weather_code"] | -1;
      int   hC = doc["current"]["relative_humidity_2m"] | -1;
      float wC = doc["current"]["wind_speed_10m"] | -1.0f;
      float fmax = doc["daily"]["temperature_2m_max"][1] | 0.0f;
      float fmin = doc["daily"]["temperature_2m_min"][1] | 0.0f;
      int   fcod = doc["daily"]["weather_code"][1] | -1;
      xSemaphoreTake(wxMux, portMAX_DELAY);
      wx.temp  = tC;
      wx.code  = cC;
      wx.hum   = hC;
      wx.wind  = wC;
      wx.fTmax = fmax;
      wx.fTmin = fmin;
      wx.fCode = fcod;
      if (r >= 0 && s >= 0) {
        wx.rise = r;
        wx.set  = s;
        wx.sunOk = true;
      }
      wx.ready = true;
      xSemaphoreGive(wxMux);
      Serial.printf("Sun: rise %02d:%02d, set %02d:%02d\n", r / 60, r % 60, s / 60, s % 60);
      Serial.printf("Weather: %.1f C, code %d, hum %d%%, wind %.1f m/s | tomorrow %.1f..%.1f\n",
                    tC, cC, hC, wC, fmin, fmax);
    }
  } else {
    Serial.printf("Weather HTTP error: %d\n", code);
  }
  http.end();
}

static void weatherTask(void *) {
  for (;;) {
    if (WiFi.status() == WL_CONNECTED) {
      WxData c = wxGet();
      unsigned long now = millis();
      bool due = (!c.ready && now - lastWeatherMs > 15000UL) ||
                 (c.ready && now - lastWeatherMs > 600000UL);
      if (due) fetchWeather();
    }
    vTaskDelay(pdMS_TO_TICKS(1000));
  }
}

// ---------- пульс ----------
static void pulse_cb(void *var, int32_t v) {
  lv_obj_set_style_transform_scale((lv_obj_t *)var, v, 0);
}

static void devPulse(lv_obj_t *dot) {
  if (!dot) return;
  lv_anim_t a;
  lv_anim_init(&a);
  lv_anim_set_var(&a, dot);
  lv_anim_set_exec_cb(&a, pulse_cb);
  lv_anim_set_values(&a, 256, 400);
  lv_anim_set_duration(&a, 120);
  lv_anim_set_playback_duration(&a, 180);
  lv_anim_start(&a);
}

// ---------- MQTT: плитки устройств ----------
static void devRedraw(int i) {
  if (!lblDev[i] || !tileDev[i]) return;
  uint32_t bg, border;
  if (devState[i] == 1)      { bg = 0x2a220a; border = 0xffd166; }
  else if (devState[i] == 0) { bg = 0x0d1117; border = 0x2d333b; }
  else                       { bg = 0x0b0e13; border = 0x2d333b; }

  lv_obj_set_style_bg_color(tileDev[i], lv_color_hex(bg), 0);
  lv_obj_set_style_bg_opa(tileDev[i], LV_OPA_COVER, 0);
  lv_obj_set_style_border_color(tileDev[i], lv_color_hex(border), 0);

  if (devState[i] == 1) {
    lv_obj_set_style_shadow_color(tileDev[i], lv_color_hex(0xffd166), 0);
    lv_obj_set_style_shadow_width(tileDev[i], 24, 0);
    lv_obj_set_style_shadow_opa(tileDev[i], LV_OPA_50, 0);
    lv_obj_set_style_shadow_spread(tileDev[i], 5, 0);
  } else {
    lv_obj_set_style_shadow_width(tileDev[i], 0, 0);
  }

  if (valDev[i]) {
    bool gateT = (devSrc[i] == 2 && devLink[i] >= 0 && devLink[i] < NRLY && rlyGate[devLink[i]]);
    if (gateT) {
      String v = devVal[i].length() ? devVal[i].substring(0, 12) : String("--");
      lv_label_set_text(valDev[i], v.c_str());
      lv_obj_set_style_text_color(valDev[i], devState[i] == 1 ? lv_color_hex(0x00e676) : lv_color_hex(0x8ecae6), 0);
    } else if (devState[i] == 0 || devState[i] == 1) {
      lv_label_set_text(valDev[i], "");
    } else {
      String v = devVal[i].length() ? devVal[i].substring(0, 8) : String("--");
      lv_label_set_text(valDev[i], v.c_str());
      lv_obj_set_style_text_color(valDev[i], lv_color_hex(0x8ecae6), 0);
    }
  }

  if (dotDev[i]) {
    uint32_t col = (devState[i] == 1) ? 0x00e676
                 : (devState[i] == 0) ? 0x39414d
                 : 0x1f262f;
    lv_obj_set_style_bg_color(dotDev[i], lv_color_hex(col), 0);
    lv_obj_set_style_bg_opa(dotDev[i], devState[i] == 1 ? LV_OPA_COVER : LV_OPA_70, 0);
    if (devState[i] == 1) {
      lv_obj_set_style_shadow_color(dotDev[i], lv_color_hex(0x00e676), 0);
      lv_obj_set_style_shadow_width(dotDev[i], 14, 0);
      lv_obj_set_style_shadow_opa(dotDev[i], LV_OPA_60, 0);
      lv_obj_set_style_shadow_spread(dotDev[i], 3, 0);
    } else {
      lv_obj_set_style_shadow_width(dotDev[i], 0, 0);
    }
    if (devState[i] == 1 && devLastState[i] != 1) devPulse(dotDev[i]);
    devLastState[i] = devState[i];
  }

  if (devLabel[i].length() == 0) {
    lv_label_set_text(lblDev[i], "");
    lv_obj_set_hidden(tileDev[i], true);
    return;
  }
  lv_obj_set_hidden(tileDev[i], false);
  String nm = devLabel[i];
  if (devAuto[i]) nm = "* " + nm;
  if (nm.length() > 14) nm = nm.substring(0, 14);
  lv_label_set_text(lblDev[i], nm.c_str());
}

// ---------- ESP-NOW: обновление плиток, привязанных к радиослотам ----------
// Из задачи Wi-Fi (espNowRecv) вызывать LVGL и String нельзя — только ставим флажок,
// отрисовку делает devSyncTick() в основном цикле.
static void devSyncEsp(int slot) {
  if (slot < 0 || slot >= NESP) return;
  for (int i = 0; i < NDEV; i++)
    if (devSrc[i] == 1 && devLink[i] == slot) devSyncPending[i] = true;
}
static void devSyncRly(int slot) {
  if (slot < 0 || slot >= NRLY) return;
  for (int i = 0; i < NDEV; i++)
    if (devSrc[i] == 2 && devLink[i] == slot) devSyncPending[i] = true;
}
static const char *gatePosName(int i) {
  if (rlyMov[i]) return rlyDir[i] ? "ЗАКРЫВАЕТСЯ" : "ОТКРЫВАЕТСЯ";
  switch (rlyPos[i]) {
    case 0:  return "ЗАКРЫТО";
    case 2:  return "ОТКРЫТО";
    case 1:  return "ЧАСТИЧНО";
    case 3:  return "НЕТ ДАННЫХ";
  }
  return "--";
}

static bool devStale[NDEV];

static void devSyncTick() {
  for (int i = 0; i < NDEV; i++) {
    int s = devSrc[i], l = devLink[i];
    bool stale = false;
    if (s == 1 && l >= 0 && l < NESP)
      stale = !(espSeen[l] && millis() - espMs[l] <= 300000UL);
    else if (s == 2 && l >= 0 && l < NRLY && rlyGate[l])
      stale = !(rlySeen[l] && millis() - rlyMs[l] <= 300000UL);
    if (stale != devStale[i]) { devStale[i] = stale; devSyncPending[i] = true; }
    if (!devSyncPending[i]) continue;
    devSyncPending[i] = false;
    if (s == 1 && l >= 0 && l < NESP)
      devVal[i] = stale ? String("--") : String(espVal[l], 1) + (espMetric[l] == 1 ? " C" : " %");
    else if (s == 2 && l >= 0 && l < NRLY) {
      devState[i] = rlyState[l];
      if (rlyGate[l])
        devVal[i] = stale ? String("--") : String(gatePosName(l));
    }
    devRedraw(i);
  }
}

// ---------- сценарии: запуск ----------
static int scenRun(int i, bool onPart) {
  if (!mqtt.connected()) return 0;
  String cs = onPart ? scenCmds[i] : scenOff[i];
  int done = 0, pos = 0;
  while (pos < (int)cs.length() && done < 12) {
    int eol = cs.indexOf('\n', pos);
    if (eol < 0) eol = cs.length();
    String line = cs.substring(pos, eol);
    line.trim();
    pos = eol + 1;
    int eq = line.indexOf('=');
    if (eq <= 0) continue;
    String tp = line.substring(0, eq); tp.trim();
    String pl = line.substring(eq + 1); pl.trim();
    if (tp.length() && pl.length()) { mqtt.publish(tp.c_str(), pl.c_str()); done++; }
  }
  if (done && onPart && scenName[i].length()) logEvent("Сценарий: " + scenName[i]);
  return done;
}

static void scenTick() {
  time_t now = time(nullptr);
  struct tm t;
  localtime_r(&now, &t);
  if (t.tm_year < 100) return;
  int nowMin = t.tm_hour * 60 + t.tm_min;
  int wmask = 1 << ((t.tm_wday + 6) % 7);
  long today = (long)(now / 86400);
  for (int i = 0; i < NSCEN; i++) {
    if (!scenEnabled[i]) continue;
    bool dayOk = (scenWday[i] == 0) || (scenWday[i] & wmask);
    int start = parseClock(scenStart[i]);
    int stop = -1;
    if (scenStop[i].length()) stop = parseClock(scenStop[i]);
    else if (scenDur[i] > 0 && start >= 0) stop = (start + scenDur[i]) % 1440;

    if (start >= 0 && dayOk && nowMin == start && scenOnDay[i] != today) {
      if (scenRun(i, true) > 0) {
        scenOnDay[i] = today;
        Serial.printf("Scen %d: ON по расписанию %02d:%02d\n", i + 1, start / 60, start % 60);
      }
    }
    if (stop >= 0 && nowMin == stop && scenOffDay[i] != today && scenOff[i].length()) {
      if (scenRun(i, false) > 0) {
        scenOffDay[i] = today;
        Serial.printf("Scen %d: OFF по расписанию %02d:%02d\n", i + 1, stop / 60, stop % 60);
      }
    }
  }
}

static void mqttCallback(char *topic, byte *payload, unsigned int len) {
  static char msgBuf[256];
  size_t n = (len < sizeof(msgBuf) - 1) ? len : sizeof(msgBuf) - 1;
  memcpy(msgBuf, payload, n);
  msgBuf[n] = 0;
  String t = topic, p = msgBuf;
  p.trim();

  static int seen = 0;
  if (seen < 10) {
    seen++;
    Serial.printf("MSG[%d]: %s = %s\n", seen, t.c_str(), p.c_str());
  }

  String tlc = t;
  tlc.toLowerCase();
  if (tlc.indexOf("teplica") >= 0 && tlc.indexOf("temp") >= 0 && p.length()) {
    char *endp = nullptr;
    float v = strtof(p.c_str(), &endp);
    if (endp != p.c_str() && v > -60.0f && v < 90.0f) ghTemp = v;
  }
  for (int i = 0; i < NSEN; i++) {
    if (senTopic[i].length() && t == senTopic[i] && p.length()) {
      String v = p;
      if (v.length() > 6) v = v.substring(0, 6);
      senVal[i] = v;
    }
  }

  if (t.startsWith("homeassistant/") && t.endsWith("/config")) {
    JsonDocument doc;
    if (deserializeJson(doc, p) != DeserializationError::Ok) return;
    String name = doc["name"] | "";
    if (!name.length()) name = doc["device"]["name"] | "";
    if (!name.length()) return;
    String st = doc["state_topic"] | doc["stat_t"] | "";
    if (!st.length()) return;
    String ct = doc["command_topic"] | doc["cmd_t"] | "";
    String pon = doc["payload_on"] | doc["pl_on"] | "1";
    String poff = doc["payload_off"] | doc["pl_off"] | "0";
    String comp = t.substring(14);
    int slash = comp.indexOf('/');
    if (slash > 0) comp = comp.substring(0, slash);
    if (comp != "light" && comp != "switch" && comp != "binary_sensor" && comp != "sensor") return;
    for (int i = 0; i < NDEV; i++)
      if (devSrc[i] == 0 && devTopic[i] == st) {
        if (ct.length()) { devCmd[i] = ct; devPay[i] = pon + "|" + poff; }
        return;
      }
    for (int i = 0; i < NDEV; i++) {
      if (devSrc[i] == 0 && !devTopic[i].length()) {
        devLabel[i] = name;
        devTopic[i] = st;
        devState[i] = -1;
        devVal[i]   = "";
        devCmd[i]   = ct;
        devPay[i]   = pon + "|" + poff;
        devAuto[i]  = true;
        devRedraw(i);
        Serial.printf("Discovered: %s -> %s (cmd: %s [%s])\n", name.c_str(), st.c_str(), ct.c_str(), devPay[i].c_str());
        return;
      }
    }
    return;
  }

  if (tlc.startsWith("esp_easy") && t.indexOf('%') < 0 && tlc.indexOf("/status") < 0 && !tlc.endsWith("/lwt")) {
    int s1 = t.indexOf('/');
    int s2 = t.indexOf('/', s1 + 1);
    if (s1 > 0 && s2 > s1) {
      String task = t.substring(s1 + 1, s2);
      if (task.length() && task.length() <= 16) {
        bool have = false;
        for (int i = 0; i < NDEV; i++) if (devSrc[i] == 0 && devTopic[i] == t) { have = true; break; }
        if (!have)
          for (int i = 0; i < NDEV; i++) {
            if (devSrc[i] == 0 && !devTopic[i].length()) {
              devLabel[i] = task;
              devTopic[i] = t;
              devState[i] = -1;
              devVal[i]   = "";
              devCmd[i]   = t.substring(0, s1) + "/cmd";
              devPay[i]   = "1|0";
              devAuto[i]  = true;
              devRedraw(i);
              Serial.printf("Discovered: %s -> %s (cmd: %s)\n", task.c_str(), t.c_str(), devCmd[i].c_str());
              break;
            }
          }
      }
    }
  }

  String pl = p;
  pl.toLowerCase();
  for (int i = 0; i < NDEV; i++) {
    if (devSrc[i] == 0 && devTopic[i].length() && t == devTopic[i]) {
      int prev = devState[i];
      if (pl == "1" || pl == "on" || pl == "true" || pl == "open") { devState[i] = 1; devVal[i] = ""; }
      else if (pl == "0" || pl == "off" || pl == "false" || pl == "close") { devState[i] = 0; devVal[i] = ""; }
      else { devState[i] = -1; devVal[i] = p.length() > 8 ? p.substring(0, 8) : p; }
      if (devState[i] != prev && devState[i] >= 0 && devLabel[i].length())
        logEvent(devLabel[i] + (devState[i] ? ": вкл" : ": выкл"));
      devRedraw(i);
    }
  }

  for (int i = 0; i < NSCEN; i++) {
    if (!scenEnabled[i] || !scenCondT[i].length() || !scenCondV[i].length() || t != scenCondT[i]) continue;
    char *endp = nullptr;
    float pv = strtof(p.c_str(), &endp);
    float cv = scenCondV[i].toFloat();
    bool match;
    if (endp != p.c_str() && endp && *endp == 0) {
      match = (scenCondCmp[i] == 1) ? (pv < cv)
            : (scenCondCmp[i] == 2) ? (pv > cv)
            : (pv == cv);
    } else {
      match = (scenCondCmp[i] == 0) && (p == scenCondV[i]);
    }
    if (match && !scenCondActive[i]) {
      scenCondActive[i] = true;
      scenRun(i, true);
      Serial.printf("Scen %d: условие TRUE (%s=%s)\n", i + 1, t.c_str(), p.c_str());
    } else if (!match && scenCondActive[i]) {
      scenCondActive[i] = false;
      if (scenOff[i].length()) scenRun(i, false);
      Serial.printf("Scen %d: условие FALSE (%s=%s)\n", i + 1, t.c_str(), p.c_str());
    }
  }

  for (int i = 0; i < NDEV; i++) {
    if (!tmrMin[i] || !tmrCondT[i].length() || t != tmrCondT[i]) continue;
    tmrCondOk[i] = condMatch(p, tmrCondV[i], tmrCondCmp[i]);
  }
}

static void mqttConnect() {
  if (WiFi.status() != WL_CONNECTED || mqttServer.length() == 0) return;
  static bool mqttWasUp = false, mqttSeen = false;
  bool up = mqtt.connected();
  if (mqttSeen && up != mqttWasUp)
    logEvent(up ? "MQTT: связь восстановлена" : "MQTT: связь потеряна");
  if (up) mqttSeen = true;
  mqttWasUp = up;
  if (up) return;
  if (millis() - lastMqttTryMs < 5000) return;
  lastMqttTryMs = millis();
  String cid = "SunnyDisplay-" + String((uint32_t)(ESP.getEfuseMac() >> 16), HEX);
  bool ok;
  if (mqttUser.length()) ok = mqtt.connect(cid.c_str(), mqttUser.c_str(), mqttPass.c_str());
  else ok = mqtt.connect(cid.c_str());
  if (!ok) {
    Serial.printf("MQTT connect fail: %d\n", mqtt.state());
    return;
  }
  Serial.println("MQTT connected");
  mqtt.subscribe("#", 0);
}

// ---------- экран ----------
static lv_obj_t *make_panel(int x, int y, int w, int h, uint32_t bg) {
  lv_obj_t *p = lv_obj_create(lv_screen_active());
  lv_obj_set_pos(p, x, y);
  lv_obj_set_size(p, w, h);
  lv_obj_set_style_bg_color(p, lv_color_hex(bg), 0);
  lv_obj_set_style_bg_opa(p, LV_OPA_COVER, 0);
  lv_obj_set_style_border_color(p, lv_color_hex(0x2d333b), 0);
  lv_obj_set_style_border_width(p, 1, 0);
  lv_obj_set_style_radius(p, 18, 0);
  lv_obj_set_style_pad_all(p, 14, 0);
  lv_obj_set_scrollbar_mode(p, LV_SCROLLBAR_MODE_OFF);
  return p;
}

static void makeDevTile(lv_obj_t *parent, int i, int x, int y, int w, int h) {
  tileDev[i] = lv_obj_create(parent);
  lv_obj_set_pos(tileDev[i], x, y);
  lv_obj_set_size(tileDev[i], w, h);
  lv_obj_set_style_bg_color(tileDev[i], lv_color_hex(0x1c212c), 0);
  lv_obj_set_style_bg_opa(tileDev[i], LV_OPA_COVER, 0);
  lv_obj_set_style_border_color(tileDev[i], lv_color_hex(0x2d333b), 0);
  lv_obj_set_style_border_width(tileDev[i], 1, 0);
  lv_obj_set_style_radius(tileDev[i], 14, 0);
  lv_obj_set_style_pad_all(tileDev[i], 0, 0);
  lv_obj_set_scrollbar_mode(tileDev[i], LV_SCROLLBAR_MODE_OFF);
  lv_obj_remove_flag(tileDev[i], LV_OBJ_FLAG_SCROLLABLE);
  lv_obj_remove_flag(tileDev[i], LV_OBJ_FLAG_CLICKABLE);

  dotDev[i] = lv_obj_create(tileDev[i]);
  lv_obj_set_size(dotDev[i], 14, 14);
  lv_obj_align(dotDev[i], LV_ALIGN_TOP_LEFT, 1, 1);
  lv_obj_set_style_radius(dotDev[i], LV_RADIUS_CIRCLE, 0);
  lv_obj_set_style_bg_color(dotDev[i], lv_color_hex(0x1f262f), 0);
  lv_obj_set_style_bg_opa(dotDev[i], LV_OPA_70, 0);
  lv_obj_set_style_border_width(dotDev[i], 0, 0);
  lv_obj_set_scrollbar_mode(dotDev[i], LV_SCROLLBAR_MODE_OFF);

  lblDev[i] = lv_label_create(tileDev[i]);
  lv_obj_set_style_text_font(lblDev[i], &ru_24, 0);
  lv_obj_set_style_text_color(lblDev[i], lv_color_hex(0x9aa7b4), 0);
  lv_label_set_long_mode(lblDev[i], LV_LABEL_LONG_DOT);
  lv_obj_set_width(lblDev[i], w - 14);
  lv_obj_align(lblDev[i], LV_ALIGN_TOP_MID, 0, 10);
  lv_obj_set_style_text_align(lblDev[i], LV_TEXT_ALIGN_CENTER, 0);
  lv_label_set_text(lblDev[i], "");

  valDev[i] = lv_label_create(tileDev[i]);
  lv_obj_set_style_text_font(valDev[i], &ru_24, 0);
  lv_obj_set_style_text_color(valDev[i], lv_color_hex(0x9aa7b4), 0);
  lv_obj_align(valDev[i], LV_ALIGN_BOTTOM_MID, 0, -8);
  lv_label_set_text(valDev[i], "--");
}

// панель с плитками: тайлы пересоздаются по чекбоксу «на экране»
static lv_obj_t *pDevPanel = nullptr;

static void buildDevTiles() {
  for (int i = 0; i < NDEV; i++) {
    if (tileDev[i]) { lv_obj_del(tileDev[i]); tileDev[i] = nullptr; }
    lblDev[i] = nullptr;
    dotDev[i] = nullptr;
    valDev[i] = nullptr;
    devLastState[i] = -1;
  }
  if (!pDevPanel) return;
  int pos = 0;
  for (int i = 0; i < NDEV && pos < 9; i++) {
    if (!devShow[i] || !devLabel[i].length()) continue;
    makeDevTile(pDevPanel, i, 3 + (pos % 3) * (180 + 8), 2 + (pos / 3) * (58 + 6), 180, 58);
    pos++;
  }
  for (int i = 0; i < NDEV; i++) devRedraw(i);
}

static void build_night_clock() {
  pNight = lv_obj_create(lv_screen_active());
  lv_obj_set_pos(pNight, 0, 0);
  lv_obj_set_size(pNight, 800, 480);
  lv_obj_set_style_bg_color(pNight, lv_color_hex(0x000000), 0);
  lv_obj_set_style_bg_opa(pNight, LV_OPA_COVER, 0);
  lv_obj_set_style_radius(pNight, 0, 0);
  lv_obj_set_style_border_width(pNight, 0, 0);
  lv_obj_set_style_pad_all(pNight, 0, 0);
  lv_obj_set_scrollbar_mode(pNight, LV_SCROLLBAR_MODE_OFF);
  lv_obj_set_hidden(pNight, true);

  nightBuf = (uint16_t *)heap_caps_malloc(800 * 480 * 2, MALLOC_CAP_SPIRAM);
  if (nightBuf) {
    canvasNight = lv_canvas_create(pNight);
    lv_canvas_set_buffer(canvasNight, nightBuf, 800, 480, LV_COLOR_FORMAT_RGB565);
    lv_canvas_fill_bg(canvasNight, lv_color_black(), LV_OPA_COVER);
    const int w = 140, h = 260, gap = 26, colonW = 44;
    int cx = (800 - (4 * w + 3 * gap + colonW)) / 2;
    dgY = (480 - h) / 2;
    dgX[0] = cx;
    dgX[1] = cx + w + gap;
    int ccx = cx + 2 * (w + gap) + 4;
    dgX[2] = ccx + colonW;
    dgX[3] = dgX[2] + w + gap;
    uint16_t col = rgb565(0xffb74d);
    nightRect(ccx, dgY + h / 2 - 60, ccx + 34, dgY + h / 2 - 26, col);
    nightRect(ccx, dgY + h / 2 + 26, ccx + 34, dgY + h / 2 + 60, col);
  } else {
    lblNightFall = lv_label_create(pNight);
    lv_obj_set_style_text_font(lblNightFall, &ru_48, 0);
    lv_obj_set_style_text_color(lblNightFall, lv_color_hex(0xffb74d), 0);
    lv_obj_center(lblNightFall);
    lv_label_set_text(lblNightFall, "--:--");
  }

  lblNightDate = lv_label_create(pNight);
  lv_obj_set_style_text_font(lblNightDate, &ru_24, 0);
  lv_obj_set_style_text_color(lblNightDate, lv_color_hex(0x6b7684), 0);
  lv_obj_align(lblNightDate, LV_ALIGN_BOTTOM_MID, 0, -60);
  lv_label_set_text(lblNightDate, "");

  lv_obj_t *lblNightHint = lv_label_create(pNight);
  lv_obj_set_style_text_font(lblNightHint, &ru_24, 0);
  lv_obj_set_style_text_color(lblNightHint, lv_color_hex(0x2a313a), 0);
  lv_obj_align(lblNightHint, LV_ALIGN_BOTTOM_MID, 0, -20);
  lv_label_set_text(lblNightHint, "BOOT - обычный экран на минуту");

  lblNightSec = lv_label_create(pNight);
  lv_obj_set_style_text_font(lblNightSec, &ru_24, 0);
  lv_obj_set_style_text_color(lblNightSec, lv_color_hex(0x3d454f), 0);
  lv_obj_align(lblNightSec, LV_ALIGN_TOP_RIGHT, -16, 12);
  lv_label_set_text(lblNightSec, "");
}

// ---------- оверлей «Нет сети» ----------
static lv_obj_t *pNet = nullptr;
static lv_obj_t *canvasNet = nullptr;
static uint32_t net_buf[IC * IC];
static int netPhase = 0;

static void net_px(int x, int y, uint32_t col) {
  if (x < 0 || y < 0 || x >= IC || y >= IC) return;
  lv_canvas_set_px(canvasNet, x, y, lv_color_hex(col), LV_OPA_COVER);
}

static void net_circle(int cx, int cy, int r, uint32_t col) {
  for (int y = -r; y <= r; y++)
    for (int x = -r; x <= r; x++)
      if (x * x + y * y <= r * r) net_px(cx + x, cy + y, col);
}

static void net_arc(int cx, int cy, int r, int th, int a0, int a1, uint32_t col) {
  for (int a = a0; a <= a1; a += 2) {
    float rad = a * 3.14159f / 180.0f;
    int px = cx + (int)(cosf(rad) * r);
    int py = cy - (int)(sinf(rad) * r);
    for (int oy = -th / 2; oy <= th / 2; oy++)
      for (int ox = -th / 2; ox <= th / 2; ox++)
        net_px(px + ox, py + oy, col);
  }
}

static void draw_net_icon(int ph) {
  if (!canvasNet) return;
  lv_canvas_fill_bg(canvasNet, lv_color_black(), LV_OPA_TRANSP);
  net_circle(24, 40, 4, 0xff8a80);
  for (int i = 0; i < 3; i++) {
    float f = 0.25f + 0.75f * (0.5f + 0.5f * sinf((ph - i * 5) * 3.14159f / 12.0f));
    uint32_t col = (f < 0.5f) ? 0x2a313a : (f < 0.8f ? 0x5a6472 : 0x8ecae6);
    net_arc(24, 40, 10 + i * 7, 3, 90 - (int)(55 * f), 90 + (int)(55 * f), col);
  }
}

static lv_obj_t *l1Net = nullptr;

static bool fontHasAll(const lv_font_t *f, const uint32_t *u, int n) {
  lv_font_glyph_dsc_t gd;
  for (int i = 0; i < n; i++)
    if (!lv_font_get_glyph_dsc(f, &gd, u[i], u[i])) return false;
  return true;
}

static void net_cb(lv_timer_t *) {
  if (WiFi.status() == WL_CONNECTED) wifiWasConnected = true;
  if (setupMode) wifiWasConnected = false;
  bool show = wifiWasConnected && WiFi.status() != WL_CONNECTED;
  if (pNet && show != !lv_obj_is_hidden(pNet)) lv_obj_set_hidden(pNet, !show);
  if (!show) return;
  netPhase = (netPhase + 1) % 24;
  draw_net_icon(netPhase);
  if (l1Net) lv_obj_set_hidden(l1Net, (netPhase % 8) < 4);
}

static void build_net_overlay() {
  pNet = lv_obj_create(lv_screen_active());
  lv_obj_set_pos(pNet, 0, 0);
  lv_obj_set_size(pNet, 800, 480);
  lv_obj_set_style_bg_color(pNet, lv_color_hex(0x120a0a), 0);
  lv_obj_set_style_bg_opa(pNet, LV_OPA_COVER, 0);
  lv_obj_set_style_radius(pNet, 0, 0);
  lv_obj_set_style_border_width(pNet, 0, 0);
  lv_obj_set_style_pad_all(pNet, 0, 0);
  lv_obj_set_scrollbar_mode(pNet, LV_SCROLLBAR_MODE_OFF);
  lv_obj_set_hidden(pNet, true);

  canvasNet = lv_canvas_create(pNet);
  lv_canvas_set_buffer(canvasNet, net_buf, IC, IC, LV_COLOR_FORMAT_ARGB8888);
  lv_canvas_fill_bg(canvasNet, lv_color_black(), LV_OPA_TRANSP);
  lv_obj_align(canvasNet, LV_ALIGN_TOP_MID, 0, 80);

  static const uint32_t AL[5] = {0x0410, 0x0412, 0x0420, 0x0418, 0x042F};
  l1Net = lv_label_create(pNet);
  const lv_font_t *bigF = &ru_24;
  for (int k = 0; k < 2; k++) {
    const lv_font_t *cand = (k == 0) ? &ru_48 : &ru_64;
    if (fontHasAll(cand, AL, 5)) { bigF = cand; break; }
  }
  lv_obj_set_style_text_font(l1Net, bigF, 0);
  lv_obj_set_style_text_color(l1Net, lv_color_hex(0xff5252), 0);
  lv_label_set_text(l1Net, "АВАРИЯ");
  lv_obj_align(l1Net, LV_ALIGN_TOP_MID, 0, 160);

  lv_obj_t *l2 = lv_label_create(pNet);
  lv_obj_set_style_text_font(l2, &ru_24, 0);
  lv_obj_set_style_text_color(l2, lv_color_hex(0x8ecae6), 0);
  lv_label_set_text(l2, "Ищем сеть... переподключение каждые 30 с");
  lv_obj_align(l2, LV_ALIGN_TOP_MID, 0, 260);

  lv_obj_t *l3 = lv_label_create(pNet);
  lv_obj_set_style_text_font(l3, &ru_24, 0);
  lv_obj_set_style_text_color(l3, lv_color_hex(0x6b7684), 0);
  lv_label_set_text(l3, "Точка доступа " AP_NAME ", панель http://192.168.4.1");
  lv_obj_align(l3, LV_ALIGN_BOTTOM_MID, 0, -24);
}

static void ui_cb(lv_timer_t *) {
  static int tickN = 0;
  time_t now = time(nullptr);
  struct tm t;
  localtime_r(&now, &t);
  WxData c = wxGet();
  if (tickN < 10) {
    tickN++;
    Serial.printf("TICK %d: %02d:%02d:%02d ready=%d mqtt=%d\n",
                  tickN, t.tm_hour, t.tm_min, t.tm_sec,
                  (int)c.ready, (int)mqtt.connected());
  }

  if (t.tm_year > 100) {
    lv_label_set_text_fmt(lblTime, "%02d:%02d:%02d", t.tm_hour, t.tm_min, t.tm_sec);
    lv_label_set_text_fmt(lblDate, "%s, %d %s", wd_ru[t.tm_wday], t.tm_mday, mo_ru[t.tm_mon]);
  } else
    lv_label_set_text(lblTime, "NO TIME");

  if (c.ready) {
    char buf[64];
    snprintf(buf, sizeof(buf), "%.1f", c.temp);
    lv_label_set_text(lblTemp, buf);
    int k = wmo_kind(c.code);
    if (k != lastKind) { lastKind = k; draw_icon(k, icoPhase); }

    if (c.hum >= 0 && c.wind >= 0)
      snprintf(buf, sizeof(buf), "Вл. %d%%  Вет. %.0f м/с", c.hum, c.wind);
    else if (c.hum >= 0)
      snprintf(buf, sizeof(buf), "Вл. %d%%", c.hum);
    else
      buf[0] = 0;
    lv_label_set_text(lblHum, buf);

    if (c.fCode >= 0)
      snprintf(buf, sizeof(buf), "%+.0f..%+.0f", c.fTmin, c.fTmax);
    else
      snprintf(buf, sizeof(buf), "нет данных");
    lv_label_set_text(lblFc, buf);
  }

  int newAlarm = 0;
  if (!isnan(ghTemp)) {
    if (ghAlarm == 1) newAlarm = (ghTemp < GH_LOW + 0.5f) ? 1 : 0;
    else if (ghAlarm == 2) newAlarm = (ghTemp > GH_HIGH - 0.5f) ? 2 : 0;
    else {
      if (ghTemp < GH_LOW) newAlarm = 1;
      else if (ghTemp > GH_HIGH) newAlarm = 2;
    }
  }
  if (newAlarm != ghAlarm) {
    ghAlarm = newAlarm;
    Serial.printf("GH alarm -> %d (%.1f C)\n", ghAlarm, ghTemp);
    if (mqtt.connected() && mqttServer.length()) {
      const char *msg = (ghAlarm == 1) ? "ТЕПЛИЦА: ХОЛОД (<5C)"
                      : (ghAlarm == 2) ? "ТЕПЛИЦА: ЖАРА (>40C)"
                      : "ТЕПЛИЦА: норма";
      mqtt.publish("SunnyDisplay/alarm", msg, true);
    }
  }
  if (lblGh) {
    if (!isnan(ghTemp)) {
      char gbuf[16];
      snprintf(gbuf, sizeof(gbuf), "%.1f", ghTemp);
      lv_label_set_text(lblGh, gbuf);
      lv_obj_set_style_text_color(lblGh, lv_color_hex(ghAlarm ? 0xff5252 : 0x81c784), 0);
    } else
      lv_label_set_text(lblGh, "--");
  }
  if (lblGhAlarm) {
    if (ghAlarm == 1) lv_label_set_text(lblGhAlarm, "ХОЛОД!");
    else if (ghAlarm == 2) lv_label_set_text(lblGhAlarm, "ЖАРА!");
    else lv_label_set_text(lblGhAlarm, "");
  }
  for (int i = 0; i < NSEN; i++) {
    if (!lblSen[i]) continue;
    if (senVal[i].length()) {
      char *endp = nullptr;
      float v = strtof(senVal[i].c_str(), &endp);
      char b[16];
      if (endp != senVal[i].c_str())
        snprintf(b, sizeof(b), "%.1f", v);
      else
        snprintf(b, sizeof(b), "%s", senVal[i].c_str());
      if (strlen(b) > 5) b[5] = 0;
      lv_label_set_text(lblSen[i], b);
      lv_obj_set_style_text_font(lblSen[i], (strlen(b) <= 4) ? &ru_48 : &ru_24, 0);
    } else
      lv_label_set_text(lblSen[i], "--");
  }

  if (lblInfo) {
    if (setupMode) {
      lv_label_set_text(lblInfo, AP_NAME "  192.168.4.1");
    } else {
      char ib[96];
      if (c.sunOk && c.rise >= 0 && c.set >= 0)
        snprintf(ib, sizeof(ib), "%s  Восход %02d:%02d  Закат %02d:%02d",
                 WiFi.localIP().toString().c_str(),
                 c.rise / 60, c.rise % 60, c.set / 60, c.set % 60);
      else
        snprintf(ib, sizeof(ib), "%s   Wi-Fi: %s   MQTT: %s",
                 WiFi.localIP().toString().c_str(),
                 (WiFi.status() == WL_CONNECTED) ? "OK" : "НЕТ",
                 mqtt.connected() ? "OK" : "НЕТ");
      lv_label_set_text(lblInfo, ib);
    }
  }

  bool nightOn = nightClockActive();
  if (millis() < nightShowUntil && !nightOverride) nightOn = false;
  if (pNight) {
    if (nightOn != (bool)lastNightState) {
      lastNightState = nightOn;
      lv_obj_set_hidden(pNight, !nightOn);
    }
    if (nightOn && t.tm_year > 100) {
      if (canvasNight && t.tm_hour * 60 + t.tm_min != lastNightMin)
        drawNightTime(t.tm_hour, t.tm_min);
      if (lblNightFall)
        lv_label_set_text_fmt(lblNightFall, "%02d:%02d", t.tm_hour, t.tm_min);
      lv_label_set_text_fmt(lblNightSec, "%02d", t.tm_sec);
      lv_label_set_text_fmt(lblNightDate, "%s, %d %s",
                            wd_ru[t.tm_wday], t.tm_mday, mo_ru[t.tm_mon]);
    }
  }
}

// ---------- крупные плитки-датчики (как «Теплица») ----------
static void makeSenPanels() {
  // теплица и плитки-датчики: три одинаковые панели в колонке справа (640..770),
  // стиль и раскладка — как была у теплицы, только ниже (136 вместо 190)
  pGh = make_panel(640, 25, 130, 136, 0x161b22);
  lv_obj_t *lblGhT = lv_label_create(pGh);
  lv_obj_set_style_text_font(lblGhT, &ru_24, 0);
  lv_obj_set_style_text_color(lblGhT, lv_color_hex(0x9aa7b4), 0);
  lv_obj_align(lblGhT, LV_ALIGN_TOP_MID, 0, 12);
  lv_label_set_text(lblGhT, "Теплица");

  lblGh = lv_label_create(pGh);
  lv_obj_set_style_text_font(lblGh, &ru_48, 0);
  lv_obj_set_style_text_color(lblGh, lv_color_hex(0x81c784), 0);
  lv_obj_align(lblGh, LV_ALIGN_CENTER, 0, 8);
  lv_label_set_text(lblGh, "--");

  lblGhAlarm = lv_label_create(pGh);
  lv_obj_set_style_text_font(lblGhAlarm, &ru_24, 0);
  lv_obj_set_style_text_color(lblGhAlarm, lv_color_hex(0xff5252), 0);
  lv_obj_align(lblGhAlarm, LV_ALIGN_BOTTOM_MID, 0, -8);
  lv_label_set_text(lblGhAlarm, "");

  for (int i = 0; i < NSEN; i++) {
    pSen[i] = make_panel(640, 167 + i * 142, 130, 136, 0x161b22);

    lblSenName[i] = lv_label_create(pSen[i]);
    lv_obj_set_style_text_font(lblSenName[i], &ru_24, 0);
    lv_obj_set_style_text_color(lblSenName[i], lv_color_hex(0x9aa7b4), 0);
    lv_label_set_long_mode(lblSenName[i], LV_LABEL_LONG_DOT);
    lv_obj_set_width(lblSenName[i], 102);
    lv_obj_align(lblSenName[i], LV_ALIGN_TOP_MID, 0, 12);
    lv_label_set_text(lblSenName[i], "");

    lblSen[i] = lv_label_create(pSen[i]);
    lv_obj_set_style_text_font(lblSen[i], &ru_48, 0);
    lv_obj_set_style_text_color(lblSen[i], lv_color_hex(0x81c784), 0);
    lv_obj_align(lblSen[i], LV_ALIGN_CENTER, 0, 8);
    lv_label_set_text(lblSen[i], "--");

    lblSenUnit[i] = lv_label_create(pSen[i]);
    lv_obj_set_style_text_font(lblSenUnit[i], &ru_24, 0);
    lv_obj_set_style_text_color(lblSenUnit[i], lv_color_hex(0x5a6472), 0);
    lv_obj_align(lblSenUnit[i], LV_ALIGN_BOTTOM_MID, 0, -8);
    lv_label_set_text(lblSenUnit[i], "");
  }
}

// применить настройки датчиков: видимость и тексты, перестроить сетку
static void applySenConfig() {
  for (int i = 0; i < NSEN; i++) {
    if (!pSen[i]) continue;
    bool act = senName[i].length() > 0;
    lv_obj_set_hidden(pSen[i], !act);
    if (lblSenName[i]) lv_label_set_text(lblSenName[i], senName[i].c_str());
    if (lblSenUnit[i]) lv_label_set_text(lblSenUnit[i], senUnit[i].c_str());
    if (!act) senVal[i] = "";
  }
  buildDevTiles();
}

static void build_ui() {
  lv_obj_set_style_bg_color(lv_screen_active(), lv_color_hex(0x000000), LV_PART_MAIN);
  lv_obj_set_style_bg_opa(lv_screen_active(), LV_OPA_COVER, LV_PART_MAIN);

  lv_obj_t *pClock = make_panel(30, 25, 320, 190, 0x161b22);
  lblTime = lv_label_create(pClock);
  lv_obj_set_style_text_font(lblTime, &ru_64, 0);
  lv_obj_set_style_text_color(lblTime, lv_color_hex(0xffffff), 0);
  lv_obj_align(lblTime, LV_ALIGN_TOP_MID, 0, 22);
  lv_label_set_text(lblTime, "--:--:--");

  lblDate = lv_label_create(pClock);
  lv_obj_set_style_text_font(lblDate, &ru_24, 0);
  lv_obj_set_style_text_color(lblDate, lv_color_hex(0x9aa7b4), 0);
  lv_obj_align(lblDate, LV_ALIGN_BOTTOM_MID, 0, -15);
  lv_label_set_text(lblDate, "");

  lv_obj_t *pWx = make_panel(365, 25, 255, 190, 0x161b22);
  canvasIcon = lv_canvas_create(pWx);
  lv_canvas_set_buffer(canvasIcon, icon_buf, IC, IC, LV_COLOR_FORMAT_ARGB8888);
  lv_canvas_fill_bg(canvasIcon, lv_color_black(), LV_OPA_TRANSP);
  lv_obj_align(canvasIcon, LV_ALIGN_LEFT_MID, 4, -32);

  lblTemp = lv_label_create(pWx);
  lv_obj_set_style_text_font(lblTemp, &ru_48, 0);
  lv_obj_set_style_text_color(lblTemp, lv_color_hex(0xffd166), 0);
  lv_obj_align(lblTemp, LV_ALIGN_LEFT_MID, 62, -34);
  lv_label_set_text(lblTemp, "---");

  lblHum = lv_label_create(pWx);
  lv_obj_set_style_text_font(lblHum, &ru_24, 0);
  lv_obj_set_style_text_color(lblHum, lv_color_hex(0x8ecae6), 0);
  lv_obj_align(lblHum, LV_ALIGN_BOTTOM_MID, 0, -34);
  lv_label_set_text(lblHum, "");

  lblFc = lv_label_create(pWx);
  lv_obj_set_style_text_font(lblFc, &ru_24, 0);
  lv_obj_set_style_text_color(lblFc, lv_color_hex(0x7f8c9b), 0);
  lv_obj_align(lblFc, LV_ALIGN_BOTTOM_MID, 0, -5);
  lv_label_set_text(lblFc, "");

  pDevPanel = make_panel(30, 235, 590, 222, 0x161b22);
  makeSenPanels();
  applySenConfig();

  lblInfo = lv_label_create(lv_screen_active());
  lv_obj_set_style_text_font(lblInfo, &ru_24, 0);
  lv_obj_set_style_text_color(lblInfo, lv_color_hex(0x5a6472), 0);
  lv_obj_align(lblInfo, LV_ALIGN_BOTTOM_MID, 0, -3);

  build_net_overlay();
  build_night_clock();
}

// ---------- веб-панель ----------
static const char PRO_HEAD[] PROGMEM = R"rawliteral(<!DOCTYPE html><html><head><meta charset="utf-8">
<meta name="viewport" content="width=device-width,initial-scale=1"><meta http-equiv="cache-control" content="no-cache,no-store,must-revalidate"><title>SunnyDisplay</title>
<style>
:root{
  --bg:#0a0d12;--panel:#161b22;--tile:#0d1117;--tile-on:#2a220a;
  --bord:#2d333b;--bord-on:#ffd166;--txt:#e6edf3;--muted:#9aa7b4;--dim:#6b7684;
  --acc:#8ecae6;--amber:#ffd166;--green:#00e676;--blue:#2f6fed;
}
*{box-sizing:border-box}
body{font-family:'Segoe UI',system-ui,sans-serif;color:var(--txt);margin:0;padding:16px;
background:var(--bg) radial-gradient(1200px 500px at 50% -100px,rgba(47,111,237,.12),transparent 70%)}
::-webkit-scrollbar{width:8px;height:8px}
::-webkit-scrollbar-thumb{background:#2d333b;border-radius:8px}
.nav{max-width:1200px;margin:0 auto 14px;display:flex;gap:6px}
.nav a{flex:1;text-align:center;padding:11px;border-radius:12px;text-decoration:none;
font-size:15px;background:var(--panel);color:var(--muted);border:1px solid var(--bord);
transition:background .3s ease,color .3s ease,box-shadow .3s ease}
.nav a:hover{color:var(--txt);border-color:#3d454f}
.nav a.on{background:linear-gradient(135deg,#3a2f0e,#241d08);color:var(--amber);border-color:var(--bord-on);
box-shadow:0 0 16px rgba(255,209,102,.3)}
.card{background:linear-gradient(180deg,#181e27,#12161d);border:1px solid var(--bord);
border-radius:16px;padding:18px;max-width:1200px;margin:0 auto 16px;
box-shadow:0 8px 24px rgba(0,0,0,.35)}
h2{margin:2px 0 12px;font-size:17px;color:var(--acc);padding-bottom:8px;
border-bottom:1px solid rgba(142,202,230,.15)}
input,select{width:100%;padding:10px;margin:5px 0 9px;border:1px solid var(--bord);border-radius:9px;
font-size:14px;background:var(--tile);color:var(--txt);
transition:border-color .25s ease,box-shadow .25s ease}
input:focus,select:focus{outline:none;border-color:#00b050;
box-shadow:0 0 0 3px rgba(0,230,118,.2)}
input[type=checkbox]{width:auto;margin-right:6px;accent-color:#00b050}
input[type=range]{accent-color:#00b050;padding:0;border:0;background:none;box-shadow:none}
button{width:100%;padding:12px;border:1px solid #1f8f4d;border-radius:10px;font-size:15px;margin-top:6px;cursor:pointer;
color:#eafff2;background:linear-gradient(135deg,#0c2a1a,#081d12);
box-shadow:0 0 14px rgba(0,230,118,.22);
transition:box-shadow .25s ease,transform .15s ease,border-color .25s ease}
button:hover{border-color:#00e676;box-shadow:0 0 20px rgba(0,230,118,.4)}
button:active{transform:translateY(1px)}
.drow{display:flex;gap:8px}
.drow input{margin:4px 0}
.row{display:flex;align-items:center;gap:10px;margin:6px 0 10px}
.small{color:var(--dim);font-size:12px}
.ttl{max-width:1200px;margin:20px auto 10px;font-size:16px;color:var(--acc)}
.grid{display:grid;grid-template-columns:repeat(auto-fill,minmax(130px,1fr));gap:10px;
max-width:1200px;margin:0 auto}
.tile{position:relative;background:linear-gradient(180deg,#1a2029,#12161d);
border:1px solid var(--bord);border-radius:16px;padding:16px 8px 12px;text-align:center;
transition:border-color .3s ease,box-shadow .3s ease,transform .2s ease}
.tile::before{content:'';position:absolute;top:9px;left:9px;width:9px;height:9px;border-radius:50%;
background:#39414d;opacity:.75;transition:background .3s ease,box-shadow .3s ease}
.tile.on{background:linear-gradient(180deg,#2f2610,#221c08);border-color:var(--bord-on);
box-shadow:0 0 22px rgba(255,209,102,.25)}
.tile.on::before{background:var(--green);opacity:1;box-shadow:0 0 9px 2px rgba(0,230,118,.55)}
.tile.act{cursor:pointer}
.tile.act:hover{transform:translateY(-2px)}
.tile.act:active{transform:translateY(0)}
.tile.off{opacity:.55}
.tile .ic{width:52px;height:52px;margin:0 auto 8px;border-radius:50%;display:flex;
align-items:center;justify-content:center;font-size:25px;color:var(--dim);
background:radial-gradient(circle at 35% 30%,#2c3441,#20242d);
transition:background .3s ease,color .3s ease,box-shadow .3s ease}
.tile.on .ic{color:var(--amber);
background:radial-gradient(circle at 35% 30%,#3a2f0e,#241d08);
box-shadow:0 0 16px 2px rgba(255,209,102,.3)}
.tile .ic svg{width:26px;height:26px;display:block}
.tile .nm{font-size:12px;color:var(--muted);white-space:nowrap;overflow:hidden;text-overflow:ellipsis}
.tile .vl{font-size:20px;font-weight:700;color:var(--txt);margin-top:2px}
.tile .un{font-size:11px;color:var(--dim)}
.scard{background:linear-gradient(180deg,#181e27,#12161d);border:1px solid var(--bord);
border-radius:16px;max-width:1200px;margin:0 auto 12px;overflow:hidden;
box-shadow:0 8px 24px rgba(0,0,0,.35)}
.scard.off{opacity:.55}
.srow{display:flex;align-items:center;gap:14px;padding:14px 16px}
.sic{width:46px;height:46px;flex:none;border-radius:14px;display:flex;align-items:center;
justify-content:center;font-size:22px;background:linear-gradient(135deg,#243447,#1a2433);
box-shadow:inset 0 0 12px rgba(142,202,230,.12)}
.sic svg{width:24px;height:24px;display:block}
.smid{flex:1;min-width:0}
.snm{font-size:15px;font-weight:600;white-space:nowrap;overflow:hidden;text-overflow:ellipsis}
.ssub{font-size:12px;color:var(--dim);margin-top:2px;white-space:nowrap;overflow:hidden;text-overflow:ellipsis}
.tgl{position:relative;width:44px;height:26px;flex:none}
.tgl input{position:absolute;opacity:0;width:100%;height:100%;margin:0;cursor:pointer;z-index:2}
.tgl .tr{position:absolute;inset:0;border-radius:20px;background:#3a4148;transition:.25s}
.tgl .tr::after{content:'';position:absolute;top:3px;left:3px;width:20px;height:20px;border-radius:50%;
background:#fff;transition:.25s;box-shadow:0 1px 3px rgba(0,0,0,.4)}
.tgl input:checked+.tr{background:#00b050}
.tgl input:checked+.tr::after{transform:translateX(18px)}
.sbtns{display:flex;gap:8px;padding:0 16px 12px}
.sbtns button{flex:1;margin-top:0;padding:9px;font-size:13px}
.sbtns .ghost{background:none;border:1px solid var(--bord);box-shadow:none;color:var(--muted)}
.sbtns .ghost:hover{border-color:#3d454f;color:var(--txt);box-shadow:none}
.sedit{display:none;padding:4px 16px 16px;border-top:1px solid rgba(142,202,230,.1)}
.icpick{display:flex;gap:6px;flex-wrap:wrap;margin:6px 0 10px}
.icpick span{width:38px;height:38px;border-radius:10px;display:flex;align-items:center;
justify-content:center;font-size:19px;cursor:pointer;border:2px solid transparent;background:var(--tile)}
.icpick span svg{width:20px;height:20px;display:block}
.icpick span.sel{border-color:#00b050;background:rgba(0,230,118,.15)}
.rwrap{display:grid;grid-template-columns:repeat(auto-fill,minmax(280px,1fr));
gap:12px;max-width:1200px;margin:0 auto 14px}
.rtile{display:flex;flex-direction:column;background:linear-gradient(180deg,#181e27,#12161d);
border:1px solid var(--bord);border-radius:16px;padding:14px 14px 16px;
box-shadow:0 8px 24px rgba(0,0,0,.35)}
.rname{font-size:15px;font-weight:600;color:var(--acc);margin:0 0 10px 2px}
.rgrid{flex:1;align-content:start;display:grid;
grid-template-columns:repeat(auto-fill,minmax(140px,1fr));gap:10px}
.sw{position:absolute;top:10px;right:10px;width:34px;height:19px;border-radius:10px;
background:#3a4148;transition:background .3s ease}
.sw::after{content:'';position:absolute;top:2px;left:3px;width:15px;height:15px;border-radius:50%;
background:#fff;transition:transform .25s ease;box-shadow:0 1px 3px rgba(0,0,0,.4)}
.tile.on .sw{background:var(--amber)}
.tile.on .sw::after{transform:translateX(15px)}
.tile.act .vl{font-size:14px;color:var(--muted);font-weight:600}
@media(max-width:520px){.nav a{font-size:13px;padding:9px}.grid{gap:8px}
.rwrap{grid-template-columns:1fr}.rgrid{gap:8px}
.bclock{font-size:20px}.bdate{font-size:10px}}
.brand{display:flex;align-items:flex-end;justify-content:space-between;gap:14px;
max-width:1200px;margin:2px auto 16px;font-size:24px;font-weight:700;letter-spacing:.3px}
.btime{text-align:right}
.bclock{font-size:30px;font-weight:600;color:var(--txt);font-variant-numeric:tabular-nums;line-height:1.1}
.bdate{font-size:12px;color:var(--dim);letter-spacing:.5px;margin-top:2px}
.brand small{display:block;font-size:13px;font-weight:400;color:var(--acc);letter-spacing:2px;margin-top:3px}
.sideinfo{display:none}
details.card summary{list-style:none;cursor:pointer;font-size:17px;color:var(--acc)}
details.card summary::-webkit-details-marker{display:none}
details.card summary::after{content:'▾';float:right;color:var(--dim);transition:transform .25s}
details.card[open] summary::after{transform:rotate(180deg)}
details.card summary:hover{color:var(--txt)}
@media(min-width:1000px){
  .nav{position:fixed;top:0;left:0;bottom:0;flex-direction:column;width:220px;margin:0;
  padding:18px 16px;background:#0d1017;border-right:1px solid var(--bord);max-width:none;z-index:5}
  .nav a{flex:none;text-align:left;padding:12px 14px}
  .sideinfo{display:block;margin-top:auto;padding-top:14px;border-top:1px solid var(--bord);
  font-size:12px;color:var(--dim);line-height:1.8}
  .sideinfo b{color:var(--muted);font-weight:600}
  body{padding-left:220px}
}
@media(max-width:999px){.noctbtn{margin-top:0}}
@keyframes gpAmber{0%,100%{box-shadow:0 0 16px rgba(255,209,102,.3)}50%{box-shadow:0 0 26px rgba(255,209,102,.5)}}
.nav a.on{animation:gpAmber 3s ease-in-out infinite}
.noctbtn.on{animation:gpAmber 3s ease-in-out infinite}
@keyframes gpDot{0%,100%{box-shadow:0 0 9px 2px rgba(0,230,118,.55)}50%{box-shadow:0 0 15px 4px rgba(0,230,118,.85)}}
.tile.on::before{animation:gpDot 2.6s ease-in-out infinite}
@keyframes gpGreen{0%,100%{box-shadow:0 0 14px rgba(0,230,118,.22)}50%{box-shadow:0 0 20px rgba(0,230,118,.4)}}
button{animation:gpGreen 3.4s ease-in-out infinite}
.noctbtn{margin-top:12px;cursor:pointer;border:1px solid var(--bord);border-radius:12px;
background:var(--panel);color:var(--muted);padding:12px 14px;display:flex;align-items:center;
gap:8px;font-size:14px;text-align:left;
transition:border-color .3s ease,background .3s ease,box-shadow .3s ease,color .3s ease}
.noctbtn svg{width:20px;height:20px;flex:none}
.noctbtn .nst{margin-left:auto;font-weight:700;color:var(--dim)}
.noctbtn.on{border-color:var(--bord-on);background:linear-gradient(135deg,#3a2f0e,#241d08);
color:var(--amber);box-shadow:0 0 16px rgba(255,209,102,.3)}
.noctbtn.on .nst{color:var(--amber)}
</style>
<script>
function paint(el){
  var on=el.dataset.on==='1';
  el.classList.toggle('on',on);
  var vl=el.querySelector('.vl');
  if(vl)vl.textContent=on?'ВКЛ':'ВЫКЛ';
}
function tg(el){
  var nv=el.dataset.on==='1'?0:1;
  fetch('/cmd?i='+el.dataset.i+'&v='+nv).then(function(r){
    if(r.ok){el.dataset.on=nv?'1':'0';paint(el);}
  });
}
function tglNoct(el){
  fetch('/noct').then(function(r){return r.text();}).then(function(t){
    el.dataset.on=(t==='on')?'1':'0';
    el.classList.toggle('on',t==='on');
    el.querySelector('.nst').textContent=(t==='on')?'ДА':'НЕТ';
  }).catch(function(){});
}
function runScen(i){
  fetch('/runScen?i='+i).then(function(r){return r.text();}).then(function(t){
    if(t!=='ok')alert('Не выполнено: '+t);
  });
}
function tglScen(i,el){
  fetch('/scenEn?i='+i+'&v='+(el.checked?1:0));
  var card=el.closest('.scard');
  if(card) card.classList.toggle('off',!el.checked);
}
function edScen(i){
  var e=document.getElementById('ed'+i);
  e.style.display=(e.style.display==='none')?'block':'none';
}
function pickIc(i,el){
  document.getElementById('icv'+i).value=el.dataset.ix;
  var p=el.parentNode.children;
  for(var k=0;k<p.length;k++) p[k].classList.remove('sel');
  el.classList.add('sel');
}
function saveScen(i){
  var tgl=document.getElementById('tgl'+i);
  var en=(tgl&&tgl.querySelector('input').checked)?1:0;
  var q='i='+i
    +'&n='+encodeURIComponent(document.getElementById('sn'+i).value)
    +'&c='+encodeURIComponent(document.getElementById('sc'+i).value)
    +'&o='+encodeURIComponent(document.getElementById('so'+i).value)
    +'&s='+encodeURIComponent(document.getElementById('ss'+i).value)
    +'&e='+encodeURIComponent(document.getElementById('se'+i).value)
    +'&d='+encodeURIComponent(document.getElementById('sd'+i).value)
    +'&ct='+encodeURIComponent(document.getElementById('sct'+i).value)
    +'&cv='+encodeURIComponent(document.getElementById('scv'+i).value)
    +'&cc='+encodeURIComponent(document.getElementById('scc'+i).value)
    +'&ix='+encodeURIComponent(document.getElementById('icv'+i).value)
    +'&en='+en;
  var w=0;
  for(var k=0;k<7;k++){
    var cb=document.getElementById('sw'+i+'_'+k);
    if(cb&&cb.checked) w|=(1<<k);
  }
  q+='&w='+w;
  fetch('/saveScen?'+q).then(function(r){ if(r.ok) location.reload(); });
}
function edDev(i){
  var e=document.getElementById('ded'+i);
  e.style.display=(e.style.display==='none')?'block':'none';
}
function pickDevIc(id,el){
  document.getElementById('dicv'+id).value=el.dataset.ix;
  var p=el.parentNode.children;
  for(var k=0;k<p.length;k++) p[k].classList.remove('sel');
  el.classList.add('sel');
}
function devShowChk(el,i){
  fetch('/devShow?i='+i+'&v='+(el.checked?1:0));
}
function saveDev(i){
  var q='i='+i
    +'&l='+encodeURIComponent(document.getElementById('dl'+i).value)
    +'&t='+encodeURIComponent(document.getElementById('dt'+i).value)
    +'&c='+encodeURIComponent(document.getElementById('dc'+i).value)
    +'&p='+encodeURIComponent(document.getElementById('dp'+i).value)
    +'&ix='+encodeURIComponent(document.getElementById('dicv'+i).value)
    +'&sh='+(document.getElementById('dsh'+i).checked?1:0)
    +'&r='+encodeURIComponent(document.getElementById('dr'+i).value)
    +'&s='+encodeURIComponent(document.getElementById('dsrc'+i).value)
    +'&sl='+encodeURIComponent(document.getElementById(document.getElementById('dsrc'+i).value==='1'?'dsen'+i:'dsrl'+i).value);
  fetch('/saveDev?'+q).then(function(r){
    if(r.ok) location.reload();
    else r.text().then(function(t){ alert('Ошибка сохранения: '+t); });
  });
}
function saveNew(){
  var q='l='+encodeURIComponent(document.getElementById('dlN').value)
    +'&t='+encodeURIComponent(document.getElementById('dtN').value)
    +'&c='+encodeURIComponent(document.getElementById('dcN').value)
    +'&p='+encodeURIComponent(document.getElementById('dpN').value)
    +'&ix='+encodeURIComponent(document.getElementById('dicvN').value)
    +'&sh='+(document.getElementById('dshN').checked?1:0)
    +'&r='+encodeURIComponent(document.getElementById('drN').value)
    +'&s='+encodeURIComponent(document.getElementById('dsrcN').value)
    +'&sl='+encodeURIComponent(document.getElementById(document.getElementById('dsrcN').value==='1'?'dsenN':'dsrlN').value);
  fetch('/saveDev?'+q).then(function(r){
    if(r.ok) location.reload();
    else r.text().then(function(t){ alert(t==='nofree'?'Свободных слотов нет':'Ошибка: '+t); });
  });
}
function saveTmr(i){
  var q='i='+i
    +'&a='+encodeURIComponent(document.getElementById('tma'+i).value)
    +'&m='+encodeURIComponent(document.getElementById('tmm'+i).value)
    +'&ct='+encodeURIComponent(document.getElementById('tmct'+i).value)
    +'&cv='+encodeURIComponent(document.getElementById('tmcv'+i).value)
    +'&cc='+encodeURIComponent(document.getElementById('tmcc'+i).value)
    +'&go=1';
  reqSend('/tmrSet?'+q,'tmrs');
}
function cancelTmr(i){
  reqSend('/tmrSet?i='+i+'&go=2','tmrs');
}
function reqSend(url,elId){
  var s=document.getElementById(elId);
  if(s)s.textContent='Отправка...';
  fetch(url).then(function(r){
    if(r.ok){location.reload();return;}
    r.text().then(function(t){ reqErr(elId,url,t); });
  }).catch(function(){ reqErr(elId,url,''); });
}
function reqErr(elId,url,txt){
  var s=document.getElementById(elId); if(!s)return;
  while(s.firstChild)s.removeChild(s.firstChild);
  s.appendChild(document.createTextNode(txt?'Ошибка: '+txt+' ':'Плата не отвечает. Проверьте связь. '));
  var b=document.createElement('button');
  b.type='button'; b.className='ghost'; b.style.cssText='width:auto;padding:5px 10px';
  b.textContent='Повторить';
  b.onclick=function(){ reqSend(url,elId); };
  s.appendChild(b);
}
function tmrTxt(tm){
  if(!tm)return '';
  var s=(tm.a?'вкл':'выкл');
  if(tm.on){
    if(tm.l>0)return s+' через '+tm.l+' мин';
    if(tm.w)return s+' ждёт условие';
    return s+' сейчас';
  }
  return s+' через '+tm.m+' мин';
}
function srcTgl(el){
  var a=el.id.substring(4);
  var s=el.value;
  document.getElementById('dsw'+a).style.display=(s==='0'?'none':'inline');
  document.getElementById('dsen'+a).style.display=(s==='1'?'inline':'none');
  document.getElementById('dsrl'+a).style.display=(s==='2'?'inline':'none');
}
function clearDev(i){
  if(!confirm('Убрать плитку полностью?'))return;
  fetch('/clearDev?i='+i).then(function(r){ if(r.ok) location.reload(); });
}
function newDev(){
  var e=document.getElementById('devNew');
  e.style.display=(e.style.display==='none')?'block':'none';
}
function saveSen(i){
  var q='i='+i
    +'&n='+encodeURIComponent(document.getElementById('sn'+i).value)
    +'&t='+encodeURIComponent(document.getElementById('st'+i).value)
    +'&u='+encodeURIComponent(document.getElementById('su'+i).value);
  fetch('/saveSen?'+q).then(function(r){ if(r.ok) location.reload(); });
}
function saveRooms(){
  var q='';
  for(var i=0;i<8;i++){
    q+=(i?'&':'')+'n'+i+'='+encodeURIComponent(document.getElementById('rn'+i).value);
  }
  fetch('/saveRooms?'+q).then(function(r){ if(r.ok) location.reload(); });
}
function poll(){
  if(rebootWait){if(Date.now()-rebootAt<4000)return;fetch('/jstatus').then(function(r){if(r.ok)location.reload();}).catch(function(){});return;}
  fetch('/jstatus').then(function(r){return r.json();}).then(function(j){
    if(j.hm){var pt=j.hm.split(':');clkSet(+pt[0],+pt[1],+pt[2],j.dt);}
    var els=document.querySelectorAll('.dev');
    for(var i=0;i<els.length;i++){
      for(var k=0;k<j.dev.length;k++){
        if(j.dev[k].t===els[i].dataset.t){
          var vl=els[i].querySelector('.vl');
          if(els[i].classList.contains('act')){
            if(j.dev[k].s===0||j.dev[k].s===1){els[i].dataset.on=j.dev[k].s?'1':'0';paint(els[i]);if(j.dev[k].g&&vl)vl.textContent=j.dev[k].v||'--';}
          } else if(vl){
            vl.textContent=j.dev[k].s<0?(j.dev[k].v||'--'):(j.dev[k].s?'ВКЛ':'ВЫКЛ');
          }
          var te=els[i].querySelector('.tmr');
          if(te&&j.dev[k].tm)te.textContent='⏱ '+tmrTxt(j.dev[k].tm);
        }
      }
    }
    var e;
    if((e=document.getElementById('wx_t')))e.textContent=j.temp;
    if((e=document.getElementById('wx_h')))e.textContent=j.hum+'%';
    if((e=document.getElementById('wx_w')))e.textContent=j.wind;
    if((e=document.getElementById('wx_g')))e.textContent=j.gh;
    if(j.esp)for(var i=0;i<j.esp.length;i++){var ev=j.esp[i];var ve=document.getElementById('espv'+ev.i);if(ve)ve.textContent=ev.v;var ce=document.getElementById('espc'+ev.i);if(ce)ce.textContent=ev.c<0?'нет данных':(ev.c+' с назад'+(ev.b<255?' · бат. '+ev.b+'%':''));}
    if(j.rly)for(var i=0;i<j.rly.length;i++){var rv=j.rly[i];var ve2=document.getElementById('rlyv'+rv.i);if(ve2)ve2.textContent=rv.c<0?'нет данных':(rv.g?gTxt(rv):(rv.s<0?'--':(rv.s?'ВКЛ':'ВЫКЛ')));var ce2=document.getElementById('rlyc'+rv.i);if(ce2)ce2.textContent=rv.c<0?'нет данных':(rv.c+' с назад'+(rv.b<255?(rv.g?' · бат. '+(rv.b/10).toFixed(1)+'В':' · бат. '+rv.b+'%'):''));}
    if(j.sen)for(var i=0;i<j.sen.length;i++){var se=j.sen[i];var sv=document.getElementById('senV'+se.i);if(sv)sv.textContent=se.v;}
    var gt=document.getElementById('gh_tile');
    if(gt){
      gt.style.borderColor=j.gal?'#ff5252':'#2d333b';
      gt.querySelector('.nm').textContent=j.gal===1?'Теплица: ХОЛОД!':j.gal===2?'Теплица: ЖАРА!':'Теплица';
    }
    if((e=document.getElementById('brnow')))e.textContent=j.br+'%';
    var n=document.getElementById('noct');
    if(n){
      n.classList.toggle('on',j.noct);
      n.querySelector('.nst').textContent=j.noct?'ДА':'НЕТ';
    }
    var wb=document.getElementById('wifibanner');
    if(wb) wb.style.display=j.lost?'block':'none';
  }).catch(function(er){console.log('poll:',er);});
}
var clkB=-1,clkR=0;
function clkSet(h,m,s,dt){
  if(h>=0&&!isNaN(h)){clkB=h*3600+m*60+s;clkR=Date.now();}
  var e2=document.getElementById('bdate');
  if(dt&&e2)e2.textContent=dt;
}
function tickClock(){
  var e=document.getElementById('bclock');
  if(!e)return;
  if(clkB<0){
    var v=e.textContent;
    if(v.length<8)return;
    clkB=(+v.slice(0,2))*3600+(+v.slice(3,5))*60+(+v.slice(6,8));
    clkR=Date.now();
    if(isNaN(clkB)){clkB=-1;return;}
  }
  if(clkB<0)return;
  var sec=clkB+Math.floor((Date.now()-clkR)/1000);
  var hh=Math.floor(sec/3600)%24,mm=Math.floor(sec/60)%60,ss=sec%60;
  e.textContent=('0'+hh).slice(-2)+':'+('0'+mm).slice(-2)+':'+('0'+ss).slice(-2);
}
setInterval(tickClock,1000);
function updGo(){
  var f=document.getElementById('upf');
  if(!f||!f.files.length){alert('Выбери файл прошивки (.bin)');return;}
  var fd=new FormData();
  fd.append('update',f.files[0]);
  var x=new XMLHttpRequest();
  x.open('POST','/update');
  x.upload.onprogress=function(e){
    if(e.lengthComputable){
      var p=Math.round(e.loaded*100/e.total);
      document.getElementById('upb').style.width=p+'%';
      document.getElementById('upc').textContent='Загрузка '+p+'%';
    }
  };
  x.onload=function(){
    if(x.status==200){
      document.getElementById('upb').style.width='100%';
      document.getElementById('upc').textContent='Прошивка записана. Перезагрузка... страница откроется сама.';
      var n=0;
      var t=setInterval(function(){
        n++;
        if(n>90){clearInterval(t);return;}
        var f2=new XMLHttpRequest();
        f2.open('GET','/',true);
        f2.onload=function(){if(f2.status==200){clearInterval(t);location.href='/';}};
        f2.send();
      },2000);
    } else {
      document.getElementById('upc').textContent='Ошибка: '+(x.responseText||'передача не удалась');
    }
  };
  x.onerror=function(){document.getElementById('upc').textContent='Ошибка сети во время загрузки';};
  x.send(fd);
}
function saveRules(){
  var q='';
  for(var i=0;i<8;i++){
    q+='&r'+i+'e='+(document.getElementById('re'+i).checked?'1':'0');
    q+='&r'+i+'s='+encodeURIComponent(document.getElementById('rs'+i).value);
    q+='&r'+i+'d='+encodeURIComponent(document.getElementById('rd'+i).value);
    q+='&r'+i+'t='+encodeURIComponent(document.getElementById('rt'+i).value);
    q+='&r'+i+'h='+encodeURIComponent(document.getElementById('rh'+i).value);
    q+='&r'+i+'a='+encodeURIComponent(document.getElementById('ra'+i).value);
    q+='&r'+i+'o='+encodeURIComponent(document.getElementById('ro'+i).value);
  }
  fetch('/saveRules?'+q).then(function(r){
    document.getElementById('rms').textContent=r.ok?'Сохранено':'Ошибка '+r.status;
  }).catch(function(){
    document.getElementById('rms').textContent='Ошибка сети';
  });
}
function rlyCmd(i,st){
  var d=document.getElementById('rls'+i);
  fetch('/rlySet?i='+i+'&st='+st).then(function(r){
    if(d) d.textContent=r.ok?(st?'команда отправлена: ВКЛ':'команда отправлена: ВЫКЛ'):'ошибка отправки';
  }).catch(function(){ if(d) d.textContent='ошибка сети'; });
}
function rlyCmdG(i,st){
  var d=document.getElementById('rls'+i);
  fetch('/rlySet?i='+i+'&st='+st).then(function(r){
    if(d) d.textContent=r.ok?'команда отправлена':'ошибка отправки';
  }).catch(function(){ if(d) d.textContent='ошибка сети'; });
}
function gTxt(rv){
  if(rv.m)return rv.d?'ЗАКРЫВАЕТСЯ':'ОТКРЫВАЕТСЯ';
  return rv.p===0?'ЗАКРЫТО':rv.p===2?'ОТКРЫТО':rv.p===1?'ЧАСТИЧНО':'НЕТ ДАННЫХ';
}
var rebootWait=false,rebootAt=0;
function saveCard(el){
  var f=el.closest('form'),q='',els=f.querySelectorAll('[name]');
  for(var k=0;k<els.length;k++){var e=els[k];
    if(e.type==='checkbox') q+='&'+e.name+'='+(e.checked?'1':'0');
    else q+='&'+e.name+'='+encodeURIComponent(e.value);}
  var st=document.getElementById(el.dataset.st);
  if(st) st.textContent='Сохраняю...';
  fetch('/save?'+q).then(function(r){return r.text();}).then(function(t){
    if(st) st.textContent=t;
    rebootWait=(t.indexOf('НЕ СОХРАНИЛОСЬ')!==0);
    rebootAt=Date.now();
  }).catch(function(){ if(st) st.textContent='Ошибка сети'; });
}
setInterval(poll,5000);
window.addEventListener('load',poll);
</script></head><body>
<div id="wifibanner" style="display:none;max-width:1200px;margin:0 auto 12px;background:linear-gradient(135deg,#4a1818,#2a0d0d);border:1px solid #ff5252;border-radius:12px;padding:12px;text-align:center;font-size:14px">
Нет Wi-Fi. Точка доступа: <b>SunnyDisplay</b> (пароль 12345678) — панель на <a href="http://192.168.4.1" style="color:#8ecae6">http://192.168.4.1</a>
<button type="button" onclick="fetch('/wifiReconnect')" style="width:auto;padding:8px 16px;margin:8px auto 0;display:block">Переподключить</button>
</div>)rawliteral";

static void sendPageStart(int active) {
  server.sendHeader("Cache-Control", "no-store");
  server.setContentLength(CONTENT_LENGTH_UNKNOWN);
  server.send(200, "text/html; charset=utf-8", "");
  server.sendContent_P(PRO_HEAD);
  String nav = "<div class=\"nav\"><a href=\"/\" class=\"";
  nav += (active == 0) ? "on" : "off";
  nav += "\">Статус</a><a href=\"/scen\" class=\"";
  nav += (active == 1) ? "on" : "off";
  nav += "\">Сценарии</a><a href=\"/dev\" class=\"";
  nav += (active == 3) ? "on" : "off";
  nav += "\">Плитки</a><a href=\"/rules\" class=\"";
  nav += (active == 5) ? "on" : "off";
  nav += "\">Правила</a><a href=\"/sd\" class=\"";
  nav += (active == 6) ? "on" : "off";
  nav += "\">SD-карта</a><a href=\"/set\" class=\"";
  nav += (active == 2) ? "on" : "off";
  nav += "\">Настройки</a>";
  if (active == 2) {
    nav += "<a href=\"/upd\" class=\"off\">Обновление</a>";
  }
  nav += "<div class='noctbtn";
  if (nightOverride) nav += " on";
  nav += "' id='noct' data-on='";
  nav += nightOverride ? "1" : "0";
  nav += "' onclick='tglNoct(this)'>";
  nav += icoSvg(15);
  nav += "Ночной режим<span class='nst'>";
  nav += nightOverride ? "ДА" : "НЕТ";
  nav += "</span></div>";
  nav += "<div class='sideinfo'>";
  nav += "Версия: <b>" FW_FULL "</b> (" FW_BUILD ")<br>Аптайм: <b>";
  nav += upTimeStr();
  nav += "</b><br>Память: <b>";
  nav += String(ESP.getFreeHeap() / 1024);
  nav += " кБ</b><br>Wi-Fi: <b>";
  nav += String(WiFi.RSSI());
  nav += " дБм</b></div></div>";
  String hmS, dtS;
  timeStrs(hmS, dtS);
  nav += "<div class='brand'><div class='btxt'>Управление умным домом<small>АЛХИМИК</small></div>"
         "<div class='btime'><div class='bclock' id='bclock'>";
  nav += hmS;
  nav += "</div><div class='bdate' id='bdate'>";
  nav += dtS;
  nav += "</div></div></div>";
  server.sendContent(nav);
}

static void sendPageEnd() {
  server.sendContent("");
}

// ---------- компактное хранение настроек: один строковый ключ на слот (v29) ----------
// В 20-килобайтной памяти настроек сотни мелких ключей перестали помещаться: записи
// молча переставали сохраняться. Теперь каждый слот хранится одной строкой (разделитель char 31).
static String joinSep(const String *f, int n) {
  String s; s.reserve(160);
  for (int i = 0; i < n; i++) { if (i) s += (char)31; s += f[i]; }
  return s;
}
static int splitSep(const String &s, String *f, int maxN) {
  int n = 0, st = 0;
  unsigned L = s.length();
  for (unsigned i = 0; i < L; i++)
    if (s[i] == (char)31) { if (n < maxN) f[n++] = s.substring(st, i); st = i + 1; }
  if (n < maxN) f[n++] = s.substring(st);
  return n;
}
static int sepCount(const String &s) {
  int c = 0;
  for (unsigned i = 0; i < s.length(); i++) if (s[i] == (char)31) c++;
  return c;
}
static void devOldRemove(int i) {
  String p = "d" + String(i);
  prefs.remove((p + "l").c_str());
  prefs.remove((p + "t").c_str());
  prefs.remove((p + "c").c_str());
  prefs.remove((p + "p").c_str());
  prefs.remove((p + "sh").c_str());
  prefs.remove((p + "ix").c_str());
  prefs.remove((p + "r").c_str());
}
static bool devPackWrite(int i) {
  String f[9];
  f[0] = devLabel[i]; f[1] = devTopic[i]; f[2] = devCmd[i]; f[3] = devPay[i];
  f[4] = String(devShow[i] ? 1 : 0); f[5] = String(devIconIx[i]); f[6] = String(devRoom[i]);
  f[7] = String(devSrc[i]); f[8] = String(devLink[i]);
  String k = "D" + String(i), pk = joinSep(f, 9);
  prefs.putString(k.c_str(), pk);
  return (prefs.getString(k.c_str()) == pk);
}
static bool espPackWrite(int i) {
  String f[3];
  f[0] = espName[i]; f[1] = String(espNode[i]); f[2] = String(espMetric[i]);
  String k = "E" + String(i), pk = joinSep(f, 3);
  prefs.putString(k.c_str(), pk);
  return (prefs.getString(k.c_str()) == pk);
}
static bool rlyPackWrite(int i) {
  String f[8];
  f[0] = rlyName[i]; f[1] = String(rlyNode[i]); f[2] = String(rlyIdx[i]);
  f[3] = String(rlyThEn[i] ? 1 : 0); f[4] = String(rlyThInv[i] ? 1 : 0);
  f[5] = String(rlyThThr[i], 3); f[6] = String(rlyThHys[i], 3);
  f[7] = String(rlyGate[i] ? 1 : 0);
  String k = "Y" + String(i), pk = joinSep(f, 8);
  prefs.putString(k.c_str(), pk);
  return (prefs.getString(k.c_str()) == pk);
}
static bool scenPackWrite(int i) {
  String f[12];
  f[0] = scenName[i]; f[1] = scenCmds[i]; f[2] = scenOff[i]; f[3] = scenStart[i];
  f[4] = scenStop[i]; f[5] = String(scenDur[i]); f[6] = String(scenWday[i]);
  f[7] = scenCondT[i]; f[8] = scenCondV[i]; f[9] = String(scenCondCmp[i]);
  f[10] = String(scenIconIx[i]); f[11] = String(scenEnabled[i] ? 1 : 0);
  String k = "SC" + String(i), pk = joinSep(f, 12);
  prefs.putString(k.c_str(), pk);
  return (prefs.getString(k.c_str()) == pk);
}
static bool rulePackWrite(int i) {
  String f[7];
  f[0] = String(ruleEn[i] ? 1 : 0); f[1] = String(ruleSen[i]); f[2] = String(ruleDir[i]);
  f[3] = String(ruleThr[i], 3); f[4] = String(ruleHys[i], 3);
  f[5] = String(ruleAct[i]); f[6] = String(ruleActOn[i]);
  String k = "R" + String(i), pk = joinSep(f, 7);
  prefs.putString(k.c_str(), pk);
  return (prefs.getString(k.c_str()) == pk);
}
static bool tmrPackWrite(int i) {
  String k = "T" + String(i);
  if (tmrMin[i] <= 0 && !tmrOn[i]) { prefs.remove(k.c_str()); return true; }
  String f[7];
  f[0] = String(tmrAct[i]); f[1] = String(tmrMin[i]);
  f[2] = tmrCondT[i]; f[3] = tmrCondV[i]; f[4] = String(tmrCondCmp[i]);
  f[5] = String(tmrOn[i] ? 1 : 0); f[6] = String(tmrAt[i]);
  String pk = joinSep(f, 7);
  prefs.putString(k.c_str(), pk);
  return (prefs.getString(k.c_str()) == pk);
}
static bool condMatch(const String &pvStr, const String &cvStr, int cmp) {
  char *endp = nullptr;
  float pv = strtof(pvStr.c_str(), &endp);
  float cv = cvStr.toFloat();
  if (endp != pvStr.c_str() && endp && *endp == 0) {
    return (cmp == 1) ? (pv < cv) : (cmp == 2) ? (pv > cv) : (pv == cv);
  }
  return (cmp == 0) && (pvStr == cvStr);
}
static void handleSave() {
  Serial.printf("SAVE: args=%d espnow=%d rly=%d\n", server.args(),
                server.hasArg("espnowForm") ? 1 : 0, server.hasArg("rlyForm") ? 1 : 0);
  bool saveBad = false;
  String s = server.arg("ssid_manual");
  if (!s.length()) s = server.arg("ssid");
  prefs.begin(CFG_NS, false);
  if (s.length()) prefs.putString("ssid", s);
  if (server.arg("pass").length()) prefs.putString("pass", server.arg("pass"));
  if (server.hasArg("lat")) { latSaved = server.arg("lat"); prefs.putString("lat", latSaved); }
  if (server.hasArg("lon")) { lonSaved = server.arg("lon"); prefs.putString("lon", lonSaved); }
  if (server.hasArg("tz"))  { tzSaved = server.arg("tz").toInt(); prefs.putInt("tz", tzSaved); }
  if (server.hasArg("brt")) {
    int brt = server.arg("brt").toInt();
    if (brt < 5) brt = 5;
    if (brt > 100) brt = 100;
    brtSaved = brt;
    prefs.putInt("brt", brt);
  }
  if (server.hasArg("nbr")) {
    int nb = server.arg("nbr").toInt();
    if (nb < 1) nb = 1;
    if (nb > 50) nb = 50;
    nightBr = nb;
    prefs.putInt("nbr", nb);
  }
  if (server.hasArg("auto")) { autoMode = (server.arg("auto") == "1"); prefs.putInt("auto", autoMode ? 1 : 0); }
  if (server.hasArg("shift")) {
    int sh = server.arg("shift").toInt();
    if (sh < -120) sh = -120;
    if (sh > 180) sh = 180;
    sunShift = sh;
    prefs.putInt("shift", sh);
  }
  if (server.hasArg("mqsrv")) { mqttServer = server.arg("mqsrv"); prefs.putString("mqsrv", mqttServer); }
  if (server.hasArg("mqport")) { int p2 = server.arg("mqport").toInt(); if (p2 > 0) { mqttPort = p2; prefs.putInt("mqport", p2); } }
  if (server.hasArg("mquser")) { mqttUser = server.arg("mquser"); prefs.putString("mquser", mqttUser); }
  if (server.arg("mqpass").length()) { mqttPass = server.arg("mqpass"); prefs.putString("mqpass", mqttPass); }
  if (server.hasArg("espnowForm")) {
    espNowOn = (server.arg("en") == "1");
    prefs.putInt("enow", espNowOn ? 1 : 0);
    for (int i = 0; i < NESP; i++) {
      String p = "e" + String(i);
      if (server.hasArg(p + "n")) espName[i] = server.arg(p + "n");
      if (server.hasArg(p + "d")) {
        String ds = server.arg(p + "d");
        int d = ds.length() ? ds.toInt() : -1;
        espNode[i] = (d >= 0 && d <= 255) ? d : -1;
      }
      if (server.hasArg(p + "m")) {
        int m = server.arg(p + "m").toInt();
        espMetric[i] = (m == 2) ? 2 : 1;
      }
      if (!espPackWrite(i)) saveBad = true;
    }
  }
  if (server.hasArg("rlyForm")) {
    for (int i = 0; i < NRLY; i++) {
      String p = "y" + String(i);
      if (server.hasArg(p + "n")) rlyName[i] = server.arg(p + "n");
      if (server.hasArg(p + "d")) {
        String ds = server.arg(p + "d");
        int d = ds.length() ? ds.toInt() : -1;
        rlyNode[i] = (d >= 0 && d <= 255) ? d : -1;
      }
      if (server.hasArg(p + "x")) {
        int x = server.arg(p + "x").toInt();
        rlyIdx[i] = (x == 1) ? 1 : 0;
      }
      rlyGate[i] = (server.arg(p + "m") == "1");
      if (!rlyGate[i]) {                       // у ворот полей термостата нет — их значения не трогаем
        if (server.hasArg(p + "c")) rlyThEn[i]  = (server.arg(p + "c") == "1");
        if (server.hasArg(p + "i")) rlyThInv[i] = (server.arg(p + "i").toInt() == 1);
        if (server.hasArg(p + "t")) rlyThThr[i] = server.arg(p + "t").toFloat();
        if (server.hasArg(p + "g")) rlyThHys[i] = server.arg(p + "g").toFloat();
        if (rlyThHys[i] <= 0.0f) rlyThHys[i] = 0.5f;
      }
      if (!rlyPackWrite(i)) saveBad = true;
      if (rlyNode[i] >= 0 && espNowOn && !rlyGate[i])
        nowSendCfg(rlyNode[i], rlyIdx[i], rlyThEn[i], rlyThInv[i], rlyThThr[i], rlyThHys[i]);
    }
  }
  prefs.end();
  prefs.begin(CFG_NS, true);
  int freeN = prefs.freeEntries();
  prefs.end();
  if (!saveBad && sdOk && backupNvsToSD()) sdLog("Auto backup: settings saved");
  String resp = saveBad ? String("НЕ СОХРАНИЛОСЬ: память настроек переполнена или ошибка записи. Свободно в памяти настроек: ") : String("Сохранено. Свободно в памяти настроек: ");
  resp += String(freeN) + (saveBad ? "." : ". Перезагрузка...");
  applyBrightness();
  Serial.printf("SAVE: NVS free=%d, enow=%d, bad=%d\n", freeN, espNowOn ? 1 : 0, saveBad ? 1 : 0);
  server.send(200, "text/html", resp);
  if (saveBad) return;
  delay(1500);
  ESP.restart();
}

static void handleRlySet() {
  int i = server.arg("i").toInt();
  String stS = server.arg("st");
  if (i < 0 || i >= NRLY || rlyNode[i] < 0) { server.send(400, "text/plain", "bad"); return; }
  if (rlyGate[i]) {                          // ворота: o открыть, c закрыть, s стоп
    int act = (stS == "o") ? 0 : (stS == "c") ? 1 : (stS == "s") ? 2 : -1;
    if (act < 0) { server.send(400, "text/plain", "bad"); return; }
    if (!nowSendGate(rlyNode[i], rlyIdx[i], act)) { server.send(503, "text/plain", "ESP-NOW не готов"); return; }
    if (act == 0)      { rlyState[i] = 1; rlyPos[i] = 2; rlyMov[i] = 1; rlyDir[i] = 0; }
    else if (act == 1) { rlyState[i] = 0; rlyPos[i] = 0; rlyMov[i] = 1; rlyDir[i] = 1; }
    else               { rlyMov[i] = 0; }
    rlySeen[i] = true;
    rlyMs[i]   = millis();
    devSyncRly(i);
    server.send(200, "text/plain", "ok");
    return;
  }
  int st = stS.toInt();
  if (!nowSendCmd(rlyNode[i], rlyIdx[i], st)) { server.send(503, "text/plain", "ESP-NOW не готов"); return; }
  if (rlyThEn[i]) {                          // ручная команда отключает термостат слота
    rlyThEn[i] = false;
    prefs.begin(CFG_NS, false);
    if (!rlyPackWrite(i)) Serial.printf("SAVE: rly %d pack fail\n", i);
    prefs.end();
    requestAutoBackup();
    nowSendCfg(rlyNode[i], rlyIdx[i], false, rlyThInv[i], rlyThThr[i], rlyThHys[i]);
  }
  rlyState[i] = st ? 1 : 0;
  rlySeen[i] = true;
  rlyMs[i] = millis();
  devSyncRly(i);
  server.send(200, "text/plain", "ok");
}

static void handleBright() {
  int v = server.arg("val").toInt();
  if (v < 5) v = 5;
  if (v > 100) v = 100;
  brtSaved = v;
  prefs.begin(CFG_NS, false);
  prefs.putInt("brt", v);
  prefs.end();
  requestAutoBackup();
  applyBrightness();
  server.send(200, "text/plain", "ok");
}

static void handleNightBr() {
  int v = server.arg("val").toInt();
  if (v < 1) v = 1;
  if (v > 50) v = 50;
  nightBr = v;
  prefs.begin(CFG_NS, false);
  prefs.putInt("nbr", v);
  prefs.end();
  requestAutoBackup();
  applyBrightness();
  server.send(200, "text/plain", "ok");
}

static const char *rstName() {
  switch (esp_reset_reason()) {
    case ESP_RST_POWERON: return "включение питания";
    case ESP_RST_SW: return "программная перезагрузка";
    case ESP_RST_PANIC: return "сбой (panic)";
    case ESP_RST_INT_WDT: return "внутренний watchdog";
    case ESP_RST_TASK_WDT: return "watchdog задачи";
    case ESP_RST_WDT: return "watchdog";
    case ESP_RST_BROWNOUT: return "просадка питания";
    case ESP_RST_DEEPSLEEP: return "выход из глубокого сна";
    default: return "неизвестная причина";
  }
}

static void handleUpdateUpload() {
  HTTPUpload &up = server.upload();
  if (up.status == UPLOAD_FILE_START) {
    updErr = false;
    updMsg = "";
    uint32_t maxSketch = (ESP.getFreeSketchSpace() - 0x1000) & 0xFFFFF000;
    if (!Update.begin(maxSketch)) {
      updErr = true;
      updMsg = "Не хватило места под прошивку: нужна таблица разделов с OTA (две секции app)";
    }
  } else if (up.status == UPLOAD_FILE_WRITE && !updErr) {
    if (Update.write(up.buf, up.currentSize) != up.currentSize) {
      updErr = true;
      updMsg = "Ошибка записи прошивки";
    }
  } else if (up.status == UPLOAD_FILE_END) {
    if (!updErr && !Update.end(true)) {
      updErr = true;
      updMsg = "Файл не похож на прошивку (нужен firmware.bin)";
    }
  }
  yield();
}

static void handleUpdateDone() {
  server.sendHeader("Connection", "close");
  if (updErr) { server.send(500, "text/plain", updMsg.length() ? updMsg : "FAIL"); return; }
  server.send(200, "text/plain", "OK");
  delay(600);
  ESP.restart();
}

static void handleSdLog() {
  if (!sdOk) { server.send(500, "text/plain", "SD card not found"); return; }
  if (!SD.exists("/log.txt")) { server.send(404, "text/plain", "No log file"); return; }
  File f = SD.open("/log.txt", FILE_READ);
  if (!f) { server.send(500, "text/plain", "Cannot open log"); return; }
  server.streamFile(f, "text/plain");
  f.close();
}

static bool backupNvsToSD() {
  if (!sdOk) return false;
  nvs_handle_t h;
  if (nvs_open(CFG_NS, NVS_READONLY, &h) != ESP_OK) return false;
  nvs_iterator_t it = NULL;
  esp_err_t res = nvs_entry_find("nvs", CFG_NS, NVS_TYPE_ANY, &it);
  JsonDocument doc;
  JsonObject obj = doc.to<JsonObject>();
  while (res == ESP_OK && it != NULL) {
    nvs_entry_info_t info;
    nvs_entry_info(it, &info);
    JsonObject e = obj[info.key].to<JsonObject>();
    e["t"] = (int)info.type;
    if (info.type == NVS_TYPE_STR) {
      size_t len = 0;
      if (nvs_get_str(h, info.key, NULL, &len) == ESP_OK && len > 0) {
        char* buf = (char*)malloc(len);
        if (buf && nvs_get_str(h, info.key, buf, &len) == ESP_OK) {
          e["v"] = buf;
        }
        free(buf);
      }
    } else if (info.type == NVS_TYPE_I32) {
      int32_t v = 0; if (nvs_get_i32(h, info.key, &v) == ESP_OK) e["v"] = v;
    } else if (info.type == NVS_TYPE_U8) {
      uint8_t v = 0; if (nvs_get_u8(h, info.key, &v) == ESP_OK) e["v"] = (int)v;
    } else if (info.type == NVS_TYPE_I8) {
      int8_t v = 0; if (nvs_get_i8(h, info.key, &v) == ESP_OK) e["v"] = (int)v;
    } else if (info.type == NVS_TYPE_U16) {
      uint16_t v = 0; if (nvs_get_u16(h, info.key, &v) == ESP_OK) e["v"] = (int)v;
    } else if (info.type == NVS_TYPE_I16) {
      int16_t v = 0; if (nvs_get_i16(h, info.key, &v) == ESP_OK) e["v"] = (int)v;
    } else if (info.type == NVS_TYPE_U32) {
      uint32_t v = 0; if (nvs_get_u32(h, info.key, &v) == ESP_OK) e["v"] = (long)v;
    } else if (info.type == NVS_TYPE_I64) {
      int64_t v = 0; if (nvs_get_i64(h, info.key, &v) == ESP_OK) e["v"] = (double)v;
    } else if (info.type == NVS_TYPE_U64) {
      uint64_t v = 0; if (nvs_get_u64(h, info.key, &v) == ESP_OK) e["v"] = (double)v;
    }
    res = nvs_entry_next(&it);
  }
  nvs_release_iterator(it);
  nvs_close(h);
  // add type info? We'll store values as-is; restore will guess by JSON type.
  File f = SD.open("/nvs_backup.json", FILE_WRITE);
  if (!f) return false;
  serializeJson(doc, f);
  f.close();
  return true;
}

static void handleSdList() {
  String j = "{\"sd\":";
  j += sdOk ? "1" : "0";
  if (sdOk) {
    uint64_t total = SD.totalBytes();
    uint64_t used = SD.usedBytes();
    uint64_t freeB = total > used ? total - used : 0;
    j += ",\"total\":" + String((unsigned long)(total / 1048576ULL));
    j += ",\"used\":" + String((unsigned long)(used / 1048576ULL));
    j += ",\"free\":" + String((unsigned long)(freeB / 1048576ULL));
    j += ",\"files\":[";
    File root = SD.open("/");
    bool first = true;
    if (root) {
      File f = root.openNextFile();
      while (f) {
        if (!f.isDirectory()) {
          String n = f.name();
          if (n.startsWith("/")) n = n.substring(1);
          if (n.length()) {
            if (!first) j += ",";
            first = false;
            j += "{\"n\":\"" + jsonEsc(n) + "\",\"s\":" + String((unsigned long)f.size()) + "}";
          }
        }
        f = root.openNextFile();
      }
      root.close();
    }
    j += "]";
  } else {
    j += ",\"total\":0,\"used\":0,\"free\":0,\"files\":[]";
  }
  j += "}";
  server.sendHeader("Cache-Control", "no-store");
  server.send(200, "application/json", j);
}

static void handleSdDl() {
  if (!sdOk) { server.send(500, "text/plain", "SD card not found"); return; }
  String n = server.arg("n");
  if (!sdSafeName(n)) { server.send(400, "text/plain", "Bad file name"); return; }
  String path = "/" + n;
  if (!SD.exists(path.c_str())) { server.send(404, "text/plain", "No file"); return; }
  File f = SD.open(path.c_str(), FILE_READ);
  if (!f || f.isDirectory()) { if (f) f.close(); server.send(404, "text/plain", "No file"); return; }
  server.sendHeader("Content-Disposition", "attachment; filename=\"" + n + "\"");
  server.streamFile(f, "application/octet-stream");
  f.close();
}

static void handleSdRm() {
  if (!sdOk) { server.send(500, "text/plain", "SD card not found"); return; }
  String n = server.arg("n");
  if (!sdSafeName(n)) { server.send(400, "text/plain", "Bad file name"); return; }
  String path = "/" + n;
  if (!SD.exists(path.c_str())) { server.send(404, "text/plain", "No file"); return; }
  if (!SD.remove(path.c_str())) { server.send(500, "text/plain", "Delete failed"); return; }
  server.send(200, "text/plain", "OK");
}

static void handleSdRmAll() {
  if (!sdOk) { server.send(500, "text/plain", "SD card not found"); return; }
  std::vector<String> names;
  File root = SD.open("/");
  if (root) {
    File f = root.openNextFile();
    while (f) {
      if (!f.isDirectory()) {
        String n = f.name();
        if (n.startsWith("/")) n = n.substring(1);
        if (sdSafeName(n)) names.push_back(n);
      }
      f = root.openNextFile();
    }
    root.close();
  }
  int removed = 0, failed = 0;
  for (size_t i = 0; i < names.size(); i++) {
    String path = "/" + names[i];
    if (SD.remove(path.c_str())) removed++;
    else failed++;
  }
  if (failed) {
    server.send(500, "text/plain", "Не удалось удалить файлов: " + String(failed));
    return;
  }
  server.send(200, "text/plain", "OK: удалено файлов: " + String(removed));
}

static void handleSdFw() {
  if (!sdOk) { server.send(500, "text/plain", "SD card not found"); return; }
  if (!SD.exists("/firmware.bin")) { server.send(404, "text/plain", "На SD-карте нет файла firmware.bin (положите его в корень карты)"); return; }
  File f = SD.open("/firmware.bin", FILE_READ);
  if (!f) { server.send(500, "text/plain", "Не удалось открыть firmware.bin"); return; }
  size_t sz = f.size();
  uint32_t maxSketch = (ESP.getFreeSketchSpace() - 0x1000) & 0xFFFFF000;
  if (sz < 0x1000) { f.close(); server.send(400, "text/plain", "Файл firmware.bin слишком маленький"); return; }
  if (sz > maxSketch) { f.close(); server.send(400, "text/plain", "Прошивка больше свободного места под прошивку"); return; }
  if (!Update.begin(sz)) { f.close(); server.send(500, "text/plain", "Не удалось начать обновление прошивки"); return; }
  uint8_t buf[4096];
  size_t total = 0;
  bool fail = false;
  while (f.available()) {
    size_t n = f.read(buf, sizeof(buf));
    if (!n) break;
    if (Update.write(buf, n) != n) { fail = true; break; }
    total += n;
    yield();
  }
  f.close();
  bool ok = !fail && total == sz;
  if (ok) ok = Update.end(true);
  else Update.abort();
  if (!ok) {
    sdLog("SD firmware: FAIL");
    server.send(500, "text/plain", "Ошибка записи прошивки с SD-карты");
    return;
  }
  sdLog("SD firmware: OK, reboot");
  server.send(200, "text/plain", "OK: прошивка записана, плата перезагружается");
  delay(600);
  ESP.restart();
}

static bool restoreNvsFromSD() {
  if (!sdOk) return false;
  if (!SD.exists("/nvs_backup.json")) return false;
  File f = SD.open("/nvs_backup.json", FILE_READ);
  if (!f) return false;
  JsonDocument doc;
  DeserializationError err = deserializeJson(doc, f);
  f.close();
  if (err) return false;
  nvs_handle_t h;
  if (nvs_open(CFG_NS, NVS_READWRITE, &h) != ESP_OK) return false;
  nvs_erase_all(h);
  JsonObject obj = doc.as<JsonObject>();
  for (JsonPair kv : obj) {
    const char* key = kv.key().c_str();
    JsonObject e = kv.value().as<JsonObject>();
    int t = e["t"].as<int>();
    if (t == NVS_TYPE_STR) {
      nvs_set_str(h, key, e["v"].as<const char*>());
    } else if (t == NVS_TYPE_I8) {
      nvs_set_i8(h, key, (int8_t)e["v"].as<int>());
    } else if (t == NVS_TYPE_U8) {
      nvs_set_u8(h, key, (uint8_t)e["v"].as<int>());
    } else if (t == NVS_TYPE_I16) {
      nvs_set_i16(h, key, (int16_t)e["v"].as<int>());
    } else if (t == NVS_TYPE_U16) {
      nvs_set_u16(h, key, (uint16_t)e["v"].as<int>());
    } else if (t == NVS_TYPE_I32) {
      nvs_set_i32(h, key, (int32_t)e["v"].as<long>());
    } else if (t == NVS_TYPE_U32) {
      nvs_set_u32(h, key, (uint32_t)e["v"].as<long>());
    } else if (t == NVS_TYPE_I64) {
      nvs_set_i64(h, key, (int64_t)e["v"].as<double>());
    } else if (t == NVS_TYPE_U64) {
      nvs_set_u64(h, key, (uint64_t)e["v"].as<double>());
    }
  }
  nvs_commit(h);
  nvs_close(h);
  return true;
}

static void handleSdBak() {
  if (backupNvsToSD()) server.send(200, "text/plain", "Backup OK");
  else server.send(500, "text/plain", "Backup failed");
}
static void handleSdRest() {
  if (restoreNvsFromSD()) {
    server.send(200, "text/plain", "Restore OK - rebooting");
    delay(500);
    ESP.restart();
  } else {
    server.send(500, "text/plain", "Restore failed");
  }
}

static void handleSD() {
  sendPageStart(6);
  String part = "<h2 class='ttl'>SD-карта</h2>";
  part += "<div class='card'>";
  if (!sdOk) {
    part += "<p>SD-карта не найдена. Проверьте установку карты.</p>";
  } else {
    uint64_t total = SD.totalBytes();
    uint64_t used = SD.usedBytes();
    uint64_t freeB = total > used ? total - used : 0;
    part += "<p>SD-карта: OK<br>Всего: " + String((unsigned long)(total / 1024 / 1024)) + " МБ<br>Занято: " + String((unsigned long)(used / 1024 / 1024)) + " МБ<br>Свободно: " + String((unsigned long)(freeB / 1024 / 1024)) + " МБ</p>";
    part += "<p class='small'>Файлы на карте:</p><ul style='margin:4px 0 10px'>";
    File root = SD.open("/");
    if (root) {
      File f = root.openNextFile();
      bool any = false;
      while (f) {
        if (!f.isDirectory()) {
          String n = f.name();
          if (n.startsWith("/")) n = n.substring(1);
          if (sdSafeName(n)) {
            any = true;
            part += "<li><a href='/sddl?n=" + htmlEsc(n) + "'>" + htmlEsc(n) + "</a> <span class='small'>(" + String((unsigned long)(f.size() / 1024)) + " КБ)</span></li>";
          }
        }
        f = root.openNextFile();
      }
      root.close();
      if (!any) part += "<li class='small'>нет файлов</li>";
    }
    part += "</ul>";
    part += "<p><a href='/sdlog'>Скачать лог (log.txt)</a></p>";
    part += "<p><button onclick=\"fetch('/sdbak').then(r=>r.text()).then(t=>alert(t))\">Сохранить настройки на SD</button></p>";
    part += "<p><button onclick=\"if(confirm('Восстановить настройки с SD? Устройство перезагрузится.')) fetch('/sdrest').then(r=>r.text()).then(t=>alert(t))\">Восстановить настройки с SD</button></p>";
    part += "<p><button onclick=\"if(confirm('Прошить плату файлом firmware.bin с SD? Устройство перезагрузится.')) fetch('/sdfw').then(r=>r.text()).then(t=>alert(t))\">Обновить прошивку с SD (firmware.bin)</button></p>";
    part += "<p class='small'>Лог пишется автоматически. При размере больше 128 КБ старый лог сохраняется как log_old.txt. Настройки автоматически сохраняются на SD при каждом изменении. Для обновления без компьютера положите файл firmware.bin в корень карты.</p>";
  }
  part += "</div>";
  server.sendContent(part);
  sendPageEnd();
}

static void handleUpd() {
  sendPageStart(4);
  String part = "<h2 class='ttl'>&#11014;&#65039; Обновление прошивки</h2>";
  part += "<div class='card'>";
  part += "<p style='font-size:13px;line-height:1.7'>Текущая версия: <b>" FW_FULL "</b> (" FW_BUILD ")<br>Размер прошивки: <b>";
  part += String(ESP.getSketchSize() / 1024);
  part += " кБ</b><br>Свободно для прошивки: <b>";
  part += String((int)((ESP.getFreeSketchSpace() - 0x1000) / 1024));
  part += " кБ</b><br>Последняя перезагрузка: <b>";
  part += rstName();
  part += "</b></p>";
  part += "<input type='file' id='upf' accept='.bin' style='width:100%'>";
  part += "<div style='height:16px;background:var(--tile);border:1px solid var(--bord);border-radius:8px;margin-top:12px;overflow:hidden'>"
          "<div id='upb' style='height:100%;width:0%;background:#00b050;border-radius:8px;transition:width .3s'></div></div>";
  part += "<p id='upc' class='small' style='margin:8px 0 0'></p>";
  part += "<button onclick='updGo()' style='margin-top:10px'>Загрузить и прошить</button>";
  part += "<p class='small' style='margin-top:12px'>Файл прошивки: <b>.pio/build/esp32-8048S070N/firmware.bin</b> "
          "(сборка: platformio run -e esp32-8048S070N). После загрузки плата перезагрузится — "
          "не выключай питание и не закрывай страницу: панель откроется сама, версия в сайдбаре должна смениться.</p>";
  if (sdOk) part += "<p class='small'>Без компьютера: положите файл firmware.bin в корень SD-карты и нажмите «Обновить прошивку с SD» на странице <a href='/sd'>SD-карта</a>.</p>";
  part += "</div>";
  server.sendContent(part);
  sendPageEnd();
}

static void handleNoct() {
  nightOverride = !nightOverride;
  logEvent(nightOverride ? "Ночной режим: вкл" : "Ночной режим: выкл");
  applyBrightness();
  server.send(200, "text/plain", nightOverride ? "on" : "off");
}

static void handleWifiReconnect() {
  if (ssidCur.length()) {
    WiFi.disconnect(false);
    WiFi.begin(ssidCur.c_str(), passCur.c_str());
  }
  server.send(200, "text/plain", "ok");
}

static void handleScenEn() {
  int i = server.arg("i").toInt();
  if (i < 0 || i >= NSCEN) { server.send(400, "text/plain", "fail"); return; }
  scenEnabled[i] = server.arg("v") == "1";
  if (scenEnabled[i]) {
    scenOnDay[i] = -1;
    scenOffDay[i] = -1;
    scenCondActive[i] = false;
  }
  prefs.begin(CFG_NS, false);
  if (!scenPackWrite(i)) Serial.printf("SAVE: scen %d pack fail\n", i);
  prefs.end();
  requestAutoBackup();
  server.send(200, "text/plain", "ok");
}

static void handleSaveScen() {
  int i = server.arg("i").toInt();
  if (i < 0 || i >= NSCEN) { server.send(400, "text/plain", "fail"); return; }
  scenName[i]  = server.arg("n");
  scenCmds[i]  = server.arg("c"); scenCmds[i].replace("\r", "");
  scenOff[i]   = server.arg("o"); scenOff[i].replace("\r", "");
  scenStart[i] = server.arg("s");
  scenStop[i]  = server.arg("e");
  scenDur[i]   = server.arg("d").toInt(); if (scenDur[i] < 0) scenDur[i] = 0;
  scenWday[i]  = server.arg("w").toInt(); if (scenWday[i] < 0) scenWday[i] = 0;
  scenCondT[i] = server.arg("ct");
  scenCondV[i] = server.arg("cv");
  scenCondCmp[i] = server.arg("cc").toInt();
  if (scenCondCmp[i] < 0 || scenCondCmp[i] > 2) scenCondCmp[i] = 0;
  int ix = server.arg("ix").toInt();
  if (ix < 0 || ix >= NIC) ix = 0;
  scenIconIx[i] = ix;
  if (server.hasArg("en")) scenEnabled[i] = server.arg("en") == "1";
  scenOnDay[i] = -1;
  scenOffDay[i] = -1;
  scenCondActive[i] = false;
  prefs.begin(CFG_NS, false);
  bool scenSaveBad = !scenPackWrite(i);
  prefs.end();
  requestAutoBackup();
  server.send(scenSaveBad ? 500 : 200, "text/plain", scenSaveBad ? "память настроек переполнена или ошибка записи" : "ok");
}

static void handleRunScen() {
  int i = server.arg("i").toInt();
  if (i < 0 || i >= NSCEN) { server.send(400, "text/plain", "fail"); return; }
  int n = scenRun(i, true);
  server.send(200, "text/plain", n ? "ok" : (mqtt.connected() ? "empty" : "mqtt"));
}

static bool devExec(int i, int v, String &err) {
  if (i < 0 || i >= NDEV) { err = "fail"; return false; }
  if (devSrc[i] == 2) {                              // радиореле — команда по радио
    int l = devLink[i];
    if (l < 0 || l >= NRLY || rlyNode[l] < 0) { err = "узел радиореле не настроен"; return false; }
    if (rlyGate[l]) {
      if (!nowSendGate(rlyNode[l], rlyIdx[l], v ? 0 : 1)) { err = "ESP-NOW не готов"; return false; }   // v=1 -> открыть (act 0), v=0 -> закрыть (act 1)
      if (v) { rlyState[l] = 1; rlyPos[l] = 2; rlyMov[l] = 1; rlyDir[l] = 0; }
      else   { rlyState[l] = 0; rlyPos[l] = 0; rlyMov[l] = 1; rlyDir[l] = 1; }
      rlySeen[l] = true;
      rlyMs[l]   = millis();
      devSyncRly(l);
      return true;
    }
    if (!nowSendCmd(rlyNode[l], rlyIdx[l], v ? 1 : 0)) { err = "ESP-NOW не готов"; return false; }
    if (rlyThEn[l]) {                          // ручная команда отключает термостат слота
      rlyThEn[l] = false;
      prefs.begin(CFG_NS, false);
      if (!rlyPackWrite(l)) Serial.printf("SAVE: rly %d pack fail\n", l);
      prefs.end();
      requestAutoBackup();
      nowSendCfg(rlyNode[l], rlyIdx[l], false, rlyThInv[l], rlyThThr[l], rlyThHys[l]);
    }
    rlyState[l] = v ? 1 : 0;
    rlySeen[l] = true;
    rlyMs[l]   = millis();
    devSyncRly(l);
    Serial.printf("CMD (ESP-NOW): узел %d вых %d = %d\n", rlyNode[l], rlyIdx[l], v ? 1 : 0);
    return true;
  }
  if (devSrc[i] == 1) { err = "радиодатчик — не кнопка"; return false; }
  String t = cmdTopicFor(i), payload = payFor(i, v);
  if (!t.length() || mqttServer.length() == 0 || !mqtt.connected()) { err = "fail"; return false; }
  mqtt.publish(t.c_str(), payload.c_str());
  Serial.printf("CMD: %s = %s\n", t.c_str(), payload.c_str());
  return true;
}

// раз в секунду: таймеры плиток
static void tmrTick() {
  time_t now = time(nullptr);
  if (now < 1700000000) return;
  for (int i = 0; i < NDEV; i++) {
    if (!tmrOn[i] || tmrAt[i] <= 0 || (long)now < tmrAt[i]) continue;
    if (tmrCondT[i].length() && !tmrCondOk[i]) continue;   // ждём, пока условие станет выполнено
    String err;
    if (!devExec(i, tmrAct[i], err)) { tmrAt[i] = (long)now + 5; continue; }   // повторим попытку позже
    tmrOn[i] = false;
    tmrAt[i] = 0;
    String nm = devLabel[i].length() ? devLabel[i] : (String("плитка ") + String(i + 1));
    logEvent(String("Таймер: ") + nm + (tmrAct[i] ? ": вкл" : ": выкл"));
    Serial.printf("Timer %d: %s (%s)\n", i, tmrAct[i] ? "ON" : "OFF", nm.c_str());
    prefs.begin(CFG_NS, false);
    if (!tmrPackWrite(i)) Serial.printf("SAVE: tmr %d pack fail\n", i);
    prefs.end();
    requestAutoBackup();
  }
}

static void handleCmd() {
  String vs = server.arg("v");
  int v = vs.toInt();
  String is = server.arg("i");
  if (is.length()) {
    int i = is.toInt();
    String err;
    if (!devExec(i, v, err)) {
      int code = (err == "ESP-NOW не готов") ? 503 : 400;
      server.send(code, "text/plain", err);
      return;
    }
    server.send(200, "text/plain", "ok");
    return;
  }
  String t = server.arg("t"), payload = vs;
  if (!t.length() || mqttServer.length() == 0 || !mqtt.connected()) {
    server.send(400, "text/plain", "fail");
    return;
  }
  mqtt.publish(t.c_str(), payload.c_str());
  Serial.printf("CMD: %s = %s\n", t.c_str(), payload.c_str());
  server.send(200, "text/plain", "ok");
}

// ---------- плитки: создание / редактирование / показ на экране ----------
static void handleDevShow() {
  int i = server.arg("i").toInt();
  if (i < 0 || i >= NDEV) { server.send(400, "text/plain", "fail"); return; }
  devShow[i] = (server.arg("v") == "1");
  prefs.begin(CFG_NS, false);
  if (!devPackWrite(i)) Serial.printf("SAVE: dev %d pack fail\n", i);
  prefs.end();
  requestAutoBackup();
  buildDevTiles();
  server.send(200, "text/plain", "ok");
}

static bool devSlotEmpty(int i) {
  if (devSrc[i] != 0) return devLabel[i].length() == 0;   // радиослот занят, если есть имя
  return devLabel[i].length() == 0 && devTopic[i].length() == 0 && devCmd[i].length() == 0;
}

// ---------- таймер плитки: настройка, запуск, отмена ----------
static void handleTmrSet() {
  int i = server.arg("i").toInt();
  if (i < 0 || i >= NDEV || devSlotEmpty(i)) { server.send(400, "text/plain", "нет такой плитки"); return; }
  int go = server.arg("go").toInt();
  if (go != 2) {
    int m = server.arg("m").toInt();
    if (m < 0) m = 0;
    if (m > 1440) m = 1440;
    time_t now = time(nullptr);
    if (go == 1 && m <= 0) { server.send(400, "text/plain", "Укажите время в минутах"); return; }
    if (go == 1 && now < 1700000000) { server.send(400, "text/plain", "Время ещё не синхронизировано"); return; }
    tmrAct[i] = server.arg("a").toInt() ? 1 : 0;
    tmrMin[i] = m;
    tmrCondT[i] = server.arg("ct"); tmrCondT[i].trim();
    tmrCondV[i] = server.arg("cv"); tmrCondV[i].trim();
    tmrCondCmp[i] = server.arg("cc").toInt();
    if (tmrCondCmp[i] < 0 || tmrCondCmp[i] > 2) tmrCondCmp[i] = 0;
    if (!tmrCondT[i].length() || !tmrCondV[i].length()) { tmrCondT[i] = ""; tmrCondV[i] = ""; }
    tmrCondOk[i] = false;
    if (go == 1) {
      tmrOn[i] = true;
      tmrAt[i] = (long)now + (long)tmrMin[i] * 60;
      String nm = devLabel[i].length() ? devLabel[i] : (String("плитка ") + String(i + 1));
      logEvent(String("Таймер: ") + nm + " через " + String(tmrMin[i]) + " мин");
      Serial.printf("Timer %d: set %s in %d min\n", i, tmrAct[i] ? "ON" : "OFF", tmrMin[i]);
    }
  } else {
    tmrOn[i] = false; tmrAt[i] = 0;
  }
  prefs.begin(CFG_NS, false);
  bool bad = !tmrPackWrite(i);
  prefs.end();
  if (bad) { server.send(500, "text/plain", "память настроек переполнена или ошибка записи"); return; }
  requestAutoBackup();
  server.send(200, "text/plain", "ok");
}

static String ruleInputsHtml(const String &p, bool en, int sen, int dir, float thr, float hys, int act, int actOn) {
  String b;
  b.reserve(1800);
  b += "<div class='card' style='margin-top:10px'>";
  b += "<label style='display:flex;align-items:center;gap:8px;font-size:14px;cursor:pointer'>";
  b += "<input type='checkbox' id='" + p + "e'" + (en ? " checked" : "") + " style='width:auto'> Правило включено</label>";
  b += "<div style='display:flex;flex-wrap:wrap;gap:14px;margin-top:12px'>";
  b += "<label style='flex:1;min-width:170px'>Датчик<select id='" + p + "s'>";
  for (int s = 0; s < NSEN; s++) {
    String nm = senName[s].length() ? senName[s] : (String("Датчик ") + String(s + 1));
    b += "<option value='" + String(s) + "'" + (sen == s ? " selected" : "") + ">" + htmlEsc(nm) + "</option>";
  }
  for (int e = 0; e < NESP; e++) {
    if (espNode[e] < 0 && !espName[e].length()) continue;
    int ix = 100 + e;
    String nm = espName[e].length() ? espName[e] : (String("ESP-NOW ") + String(e + 1));
    b += "<option value='" + String(ix) + "'" + (sen == ix ? " selected" : "") + ">" + htmlEsc(nm) + "</option>";
  }
  b += "</select></label>";
  b += "<label style='flex:1;min-width:150px'>Условие<select id='" + p + "d'>";
  b += "<option value='0'" + String(dir == 0 ? " selected" : "") + ">ниже порога</option>";
  b += "<option value='1'" + String(dir == 1 ? " selected" : "") + ">выше порога</option></select></label>";
  b += "<label style='flex:1;min-width:120px'>Порог<input type='number' step='0.1' id='" + p + "t' value='" + String(thr, 1) + "'></label>";
  b += "<label style='flex:1;min-width:120px'>Гистерезис<input type='number' step='0.1' min='0' id='" + p + "h' value='" + String(hys, 1) + "'></label>";
  b += "<label style='flex:1;min-width:170px'>Устройство<select id='" + p + "a'>";
  b += "<option value='-1'" + String(act < 0 ? " selected" : "") + ">— не выбрано —</option>";
  for (int j = 0; j < NDEV; j++) {
    if (devSlotEmpty(j) || devSrc[j] != 0) continue;
    String nm = devLabel[j].length() ? devLabel[j] : (String("Плитка ") + String(j + 1));
    b += "<option value='" + String(j) + "'" + (act == j ? " selected" : "") + ">" + htmlEsc(nm) + "</option>";
  }
  for (int r = 0; r < NRLY; r++) {
    if (rlyNode[r] < 0 && !rlyName[r].length()) continue;
    int ix = 200 + r;
    String nm = rlyName[r].length() ? rlyName[r] : (String("Реле ") + String(r + 1));
    b += "<option value='" + String(ix) + "'" + (act == ix ? " selected" : "") + ">" + htmlEsc(nm) + "</option>";
  }
  b += "</select></label>";
  b += "<label style='flex:1;min-width:130px'>При срабатывании<select id='" + p + "o'>";
  b += "<option value='1'" + String(actOn != 0 ? " selected" : "") + ">включить</option>";
  b += "<option value='0'" + String(actOn == 0 ? " selected" : "") + ">выключить</option></select></label>";
  b += "</div>";
  b += "<p class='small' style='margin:8px 0 0'>«Порог» — значение датчика, при котором срабатывает правило. «Ниже порога» — когда значение меньше порога, «выше порога» — когда больше. «Гистерезис» — запас для обратного действия, чтобы правило не переключалось туда-сюда.</p>";
  b += "</div>";
  return b;
}

static void handleTmr() {
  int i = server.arg("i").toInt();
  if (i < 0 || i >= NDEV || devSlotEmpty(i)) { server.send(400, "text/plain", "нет такой плитки"); return; }
  sendPageStart(3);
  String nm = devLabel[i].length() ? devLabel[i] : (String("Плитка ") + String(i + 1));
  time_t now = time(nullptr);
  long left = tmrOn[i] ? (tmrAt[i] - (long)now) : 0;
  int lm = left > 0 ? (int)((left + 59) / 60) : 0;
  bool waitCond = tmrOn[i] && left <= 0 && tmrCondT[i].length() && !tmrCondOk[i];
  String part;
  part.reserve(3200);
  part += "<h2 class='ttl'>&#9881; Настройки плитки: " + htmlEsc(nm) + "</h2>";
  part += "<div class='card'><p class='small'>Настройки плитки в одном месте: таймер и правила. Всё хранится на плате и работает без ПК. "
          "<a href='/dev' style='color:var(--acc)'>Плитка и её свойства →</a></p></div>";
  if (devSrc[i] != 1) {
    part += "<div class='card'><p class='small'>Таймер хранится на плате и сработает, даже если программа на ПК закрыта. "
            "Если задано условие, плата подождёт, пока оно станет выполнено, и только тогда переключит плитку.</p>";
    if (tmrOn[i]) {
      part += "<p><b>Таймер запущен:</b> ";
      part += String(tmrAct[i] ? "включить" : "выключить");
      if (lm > 0) part += " через " + String(lm) + " мин";
      else if (waitCond) part += " — ждёт условие";
      else part += " — сейчас";
      part += "</p>";
    } else {
      part += "<p class='small'>Таймер не запущен.</p>";
    }
    part += "<h3 style='margin:12px 0 6px'>⏱ Таймер</h3>";
    part += "<label class='small'>Действие:</label><select id='tma" + String(i) + "'>";
    part += "<option value='0'" + String(tmrAct[i] == 0 ? " selected" : "") + ">Выключить</option>";
    part += "<option value='1'" + String(tmrAct[i] == 1 ? " selected" : "") + ">Включить</option></select>";
    part += "<label class='small'>Через сколько минут (1–1440):</label><input type='number' id='tmm" + String(i) +
            "' min='1' max='1440' value='" + String(tmrMin[i] > 0 ? tmrMin[i] : 30) + "'>";
    part += "<label class='small'>Условие: датчик (без условия — не выбирать):</label><select id='tmct" + String(i) + "'>";
    part += "<option value=''" + String(tmrCondT[i].length() ? "" : " selected") + ">— без условия —</option>";
    bool curFound = false;
    for (int s = 0; s < NSEN; s++) {
      if (!senTopic[s].length()) continue;
      String snm = senName[s].length() ? senName[s] : (String("Датчик ") + String(s + 1));
      bool sel = tmrCondT[i] == senTopic[s];
      if (sel) curFound = true;
      part += "<option value='" + htmlEsc(senTopic[s]) + "'" + String(sel ? " selected" : "") + ">" +
              htmlEsc(snm) + " (" + htmlEsc(senTopic[s]) + ")</option>";
    }
    if (tmrCondT[i].length() && !curFound)
      part += "<option value='" + htmlEsc(tmrCondT[i]) + "' selected>" + htmlEsc(tmrCondT[i]) + "</option>";
    part += "</select>";
    part += "<div class='drow'><select id='tmcc" + String(i) + "'>";
    part += "<option value='0'" + String(tmrCondCmp[i] == 0 ? " selected" : "") + ">= равно</option>";
    part += "<option value='1'" + String(tmrCondCmp[i] == 1 ? " selected" : "") + ">&lt; меньше</option>";
    part += "<option value='2'" + String(tmrCondCmp[i] == 2 ? " selected" : "") + ">&gt; больше</option></select>";
    part += "<input type='text' id='tmcv" + String(i) + "' value='" + htmlEsc(tmrCondV[i]) + "' placeholder='значение'></div>";
    part += "<div class='sbtns'>";
    part += "<button type='button' onclick='saveTmr(" + String(i) + ")'>Запустить таймер</button>";
    if (tmrOn[i]) part += "<button type='button' class='ghost' onclick='cancelTmr(" + String(i) + ")'>Отменить таймер</button>";
    part += "</div><p class='small' id='tmrs'></p></div>";
  } else {
    part += "<div class='card'><p class='small'>Таймер недоступен для радиодатчика — он только передаёт значение.</p></div>";
  }

  int devKey = -1, senKey = -1;
  if (devSrc[i] == 0) {
    devKey = i;
    for (int s = 0; s < NSEN; s++)
      if (senTopic[s].length() && senTopic[s] == devTopic[i]) { senKey = s; break; }
  } else if (devSrc[i] == 2 && devLink[i] >= 0) {
    devKey = 200 + devLink[i];
  } else if (devSrc[i] == 1 && devLink[i] >= 0) {
    senKey = 100 + devLink[i];
  }
  int matched[NRULE], nmatch = 0, freeSlot = -1;
  for (int j = 0; j < NRULE; j++) {
    if ((devKey >= 0 && ruleAct[j] == devKey) || (senKey >= 0 && ruleSen[j] == senKey)) matched[nmatch++] = j;
    if (freeSlot < 0 && !ruleEn[j] && ruleAct[j] < 0) freeSlot = j;
  }
  part += "<div class='card'><h3 style='margin:0 0 4px'>&#129300; Правила</h3>";
  part += "<p class='small'>Правило следит за датчиком: значение уходит за порог — плата включает или выключает устройство, "
          "возвращается за порог с запасом (гистерезис) — обратное действие. Проверка раз в 15 секунд.</p>";
  if (!nmatch) part += "<p class='small'>Для этой плитки правил пока нет.</p>";
  for (int k = 0; k < nmatch; k++) {
    int j = matched[k];
    part += "<div class='small' style='display:flex;justify-content:space-between;align-items:center;margin-top:10px'><b>Правило " + String(j + 1) + "</b>"
            "<button type='button' class='ghost' style='width:auto;padding:5px 10px' onclick='drDel(" + String(j) + ")'>Убрать</button></div>";
    part += ruleInputsHtml("x" + String(j), ruleEn[j], ruleSen[j], ruleDir[j], ruleThr[j], ruleHys[j], ruleAct[j], ruleActOn[j]);
  }
  if (nmatch) part += "<div class='sbtns'><button type='button' onclick='drSave(0)'>Сохранить правила</button></div>";
  if (freeSlot >= 0) {
    int ns = (devSrc[i] == 1 && devLink[i] >= 0) ? 100 + devLink[i] : 0;
    if (!(devSrc[i] == 1 && devLink[i] >= 0))
      for (int s = 0; s < NSEN; s++)
        if (senName[s].length() && senTopic[s].length()) { ns = s; break; }
    int na = devKey >= 0 ? devKey : -1;
    part += "<div class='small' style='margin-top:14px'><b>Добавить правило</b></div>";
    part += ruleInputsHtml("n", true, ns, 0, 0, 0.5, na, 1);
    part += "<div class='sbtns'><button type='button' onclick='drSave(1)'>Добавить правило</button></div>";
  } else {
    part += "<p class='small' style='margin-top:10px'>Все 8 правил уже заняты. Уберите ненужное на вкладке «Правила».</p>";
  }
  part += "<p class='small' id='drs'></p></div>";

  part += "<script>var DR=[";
  for (int j = 0; j < NRULE; j++) {
    if (j) part += ",";
    part += "[" + String(ruleEn[j] ? 1 : 0) + "," + String(ruleSen[j]) + "," + String(ruleDir[j]) + "," +
            String(ruleThr[j], 2) + "," + String(ruleHys[j], 2) + "," + String(ruleAct[j]) + "," + String(ruleActOn[j]) + "]";
  }
  part += "];var DM=[";
  for (int k = 0; k < nmatch; k++) {
    if (k) part += ",";
    part += String(matched[k]);
  }
  part += "];var DF=" + String(freeSlot) + ";";
  part += "function drRead(p){return [document.getElementById(p+'e').checked?1:0,document.getElementById(p+'s').value,document.getElementById(p+'d').value,document.getElementById(p+'t').value,document.getElementById(p+'h').value,document.getElementById(p+'a').value,document.getElementById(p+'o').value];}";
  part += "function drSend(R){var q='';for(var i=0;i<8;i++){q+='&r'+i+'e='+R[i][0]+'&r'+i+'s='+encodeURIComponent(R[i][1])+'&r'+i+'d='+encodeURIComponent(R[i][2])+'&r'+i+'t='+encodeURIComponent(R[i][3])+'&r'+i+'h='+encodeURIComponent(R[i][4])+'&r'+i+'a='+encodeURIComponent(R[i][5])+'&r'+i+'o='+encodeURIComponent(R[i][6]);}reqSend('/saveRules?'+q,'drs');}";
  part += "function drConflict(R,C){var o=[];function ad(s){if(o.indexOf(s)<0)o.push(s);}for(var a=0;a<C.length;a++){var i=C[a];if(!R[i]||!Number(R[i][0]))continue;for(var j=0;j<8;j++){if(j==i||!R[j]||!Number(R[j][0]))continue;if(Number(R[i][5])>=0&&R[i][5]==R[j][5])ad('правила '+(i+1)+' и '+(j+1)+' управляют одним устройством');if(R[i][1]==R[j][1])ad('правила '+(i+1)+' и '+(j+1)+' следят за одним датчиком');}}return o.length?'Внимание: '+o.join('; ')+'.':'';}";
  part += "function drSave(add){var R=DR.map(function(r){return r.slice();});for(var k=0;k<DM.length;k++){R[DM[k]]=drRead('x'+DM[k]);}if(add){if(DF<0){alert('Все 8 правил заняты');return;}R[DF]=drRead('n');}var C=DM.slice();if(add)C.push(DF);var m=drConflict(R,C);if(m&&!confirm(m+' Всё равно сохранить?'))return;drSend(R);}";
  part += "function drDel(j){if(!confirm('Убрать правило '+(j+1)+'?'))return;var R=DR.map(function(r){return r.slice();});R[j]=[0,0,0,0,0,-1,1];drSend(R);}</script>";
  part += "<p class='small'><a href='/' style='color:var(--acc)'>← Назад к статусу</a></p>";
  server.sendContent(part);
  sendPageEnd();
}

// ---------- ESP-NOW: приём пакетов от узлов ----------
// Датчик: узел -> плата
typedef struct __attribute__((packed)) {
  uint32_t magic;   // 0x53454E53 ("SENS")
  uint8_t  node;    // номер узла 0..255
  uint8_t  metric;  // 1 — температура C, 2 — влажность %
  int16_t  val10;   // значение *10
  uint8_t  batt;    // заряд % или 255 — нет данных
  uint8_t  rsv;
} NowPkt;          // 10 байт

// Статус реле: узел -> плата
typedef struct __attribute__((packed)) {
  uint32_t magic;   // 0x52454C41 ("RELA")
  uint8_t  node;
  uint8_t  ridx;    // индекс реле на узле 0..1
  uint8_t  state;   // 1 вкл, 0 выкл
  uint8_t  batt;
} NowRelPkt;       // 8 байт

// Команда вкл/выкл: плата -> узел
typedef struct __attribute__((packed)) {
  uint32_t magic;   // 0x434D4441 ("CMDA")
  uint8_t  node;    // адресат
  uint8_t  ridx;
  uint8_t  val;     // 0/1
  uint8_t  rsv;
} NowCmdPkt;       // 8 байт

// Конфиг термостата: плата -> узел
typedef struct __attribute__((packed)) {
  uint32_t magic;   // 0x43544C43 ("CTLC")
  uint8_t  node;
  uint8_t  ridx;
  uint8_t  en;      // 1 термостат вкл, 0 — ручной режим
  uint8_t  inv;     // 0 нагрев (вкл ниже порога), 1 охлаждение (вкл выше порога)
  int16_t  thr10;
  int16_t  hys10;
} NowCfgPkt;       // 12 байт

// Команда воротам: плата -> плата ворот
typedef struct __attribute__((packed)) {
  uint32_t magic;   // 0x47415443 ("GATC")
  uint8_t  node;    // адресат (node id платы ворот)
  uint8_t  gate;    // 0 = ворота 1, 1 = ворота 2
  uint8_t  act;     // 0 = открыть, 1 = закрыть, 2 = стоп
  uint8_t  rsv;
} NowGateCmdPkt;   // 8 байт

// Статус ворот: плата ворот -> плата
typedef struct __attribute__((packed)) {
  uint32_t magic;   // 0x47545354 ("GTST")
  uint8_t  node;
  uint8_t  pos1;    // ворота 1: 0 ЗАКРЫТО, 1 ЧАСТИЧНО, 2 ОТКРЫТО, 3 НЕТ ДАННЫХ
  uint8_t  mov1;    // 1 = движется
  uint8_t  dir1;    // 0 = открывается, 1 = закрывается
  uint8_t  pos2;    // ворота 2
  uint8_t  mov2;
  uint8_t  dir2;
  uint8_t  bat;     // батарея узла В2: десятые доли вольта (41 = 4.1В), 255 = нет данных
  uint8_t  rsv;
} NowGatePkt;      // 13 байт

static const uint8_t ESP_BC[6] = {0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF};

static bool nowSendCmd(int node, int ridx, int st) {
  if (!espNowReady || node < 0) return false;
  NowCmdPkt c;
  c.magic = 0x434D4441; c.node = node; c.ridx = ridx; c.val = st ? 1 : 0; c.rsv = 0;
  return esp_now_send(ESP_BC, (const uint8_t *)&c, sizeof(c)) == ESP_OK;
}

static bool nowSendGate(int node, int gate, int act) {
  if (!espNowReady || node < 0) return false;
  NowGateCmdPkt c;
  c.magic = 0x47415443; c.node = node; c.gate = gate; c.act = act; c.rsv = 0;
  return esp_now_send(ESP_BC, (const uint8_t *)&c, sizeof(c)) == ESP_OK;
}

static bool nowSendCfg(int node, int ridx, bool en, bool inv, float thr, float hys) {
  if (!espNowReady || node < 0) return false;
  NowCfgPkt c;
  c.magic = 0x43544C43; c.node = node; c.ridx = ridx;
  c.en = en ? 1 : 0; c.inv = inv ? 1 : 0;
  c.thr10 = (int16_t)(thr * 10.0f); c.hys10 = (int16_t)(hys * 10.0f);
  return esp_now_send(ESP_BC, (const uint8_t *)&c, sizeof(c)) == ESP_OK;
}

static void rlyPush(uint8_t node, uint8_t ridx, uint8_t st, uint8_t batt) {
  for (int i = 0; i < NRLY; i++) {
    if (rlyNode[i] != (int)node || rlyIdx[i] != (int)ridx) continue;
    rlyState[i] = st ? 1 : 0;
    rlyBatt[i]  = batt;
    rlySeen[i]  = true;
    rlyMs[i]    = millis();
    devSyncRly(i);
    return;
  }
}

// статус ворот (GTST): раскладываем по слотам-воротам
static void gatePush(uint8_t node, uint8_t pos1, uint8_t mov1, uint8_t dir1,
                     uint8_t pos2, uint8_t mov2, uint8_t dir2, uint8_t bat) {
  for (int i = 0; i < NRLY; i++) {
    if (!rlyGate[i] || rlyNode[i] != (int)node) continue;
    int g = rlyIdx[i];
    if (g != 0 && g != 1) continue;
    if (g == 0) { rlyPos[i] = pos1; rlyMov[i] = mov1; rlyDir[i] = dir1; }
    else        { rlyPos[i] = pos2; rlyMov[i] = mov2; rlyDir[i] = dir2; }
    if (rlyMov[i]) rlyState[i] = rlyDir[i] ? 0 : 1;                    // движется: цель = закрыто/открыто
    else if (rlyPos[i] == 2) rlyState[i] = 1;                          // открыто
    else if (rlyPos[i] == 0 || rlyPos[i] == 1) rlyState[i] = 0;        // закрыто или частично
    if (bat != 255) rlyBatt[i] = bat;
    rlySeen[i] = true;
    rlyMs[i]   = millis();
    devSyncRly(i);
  }
}

#if ESP_ARDUINO_VERSION_MAJOR >= 3
static void espNowRecv(const esp_now_recv_info_t *info, const uint8_t *data, int len) {
  const uint8_t *mac = info ? info->src_addr : nullptr;
#else
static void espNowRecv(const uint8_t *mac, const uint8_t *data, int len) {
#endif
  (void)mac;
  if (!espNowOn || len < 8) return;
  uint32_t mg;
  memcpy(&mg, data, 4);
  if (mg == 0x53454E53 && len >= (int)sizeof(NowPkt)) {           // показания датчика
    NowPkt p;
    memcpy(&p, data, sizeof(p));
    if (p.val10 <= -32000) return;
    for (int i = 0; i < NESP; i++) {
      if (espNode[i] != (int)p.node || espMetric[i] != (int)p.metric) continue;
      espVal[i]  = p.val10 / 10.0f;
      espBatt[i] = p.batt;
      espSeen[i] = true;
      espMs[i]   = millis();
      devSyncEsp(i);
      return;
    }
  } else if (mg == 0x52454C41 && len >= (int)sizeof(NowRelPkt)) { // статус реле
    NowRelPkt p;
    memcpy(&p, data, sizeof(p));
    rlyPush(p.node, p.ridx, p.state, p.batt);
  } else if (mg == 0x47545354 && len >= (int)sizeof(NowGatePkt)) { // статус ворот
    NowGatePkt p;
    memcpy(&p, data, sizeof(p));
    gatePush(p.node, p.pos1, p.mov1, p.dir1, p.pos2, p.mov2, p.dir2, p.bat);
  }
}

static void espNowInit() {
  if (!espNowOn) return;
  if (esp_now_init() != ESP_OK) { Serial.println("ESP-NOW init fail"); return; }
  esp_now_register_recv_cb(espNowRecv);
  esp_now_peer_info_t pr;
  memset(&pr, 0, sizeof(pr));
  memcpy(pr.peer_addr, ESP_BC, 6);   // широковещательный адрес
  pr.channel = 0;   // текущий канал Wi-Fi
  pr.ifidx = WIFI_IF_STA;
  esp_now_add_peer(&pr);
  espNowReady = true;
  Serial.println("ESP-NOW: приём включён");
}
// ---------- автоправила: проверка, сохранение, страница ----------
static void ruleApply(int i, int want) {
  if (i < 0 || i >= NRULE || want < 0 || want > 1) return;
  int a = ruleAct[i];
  // фактическое состояние исполнителя: ручное переключение плиткой не отменяет правило
  int act = -1;
  if (a >= 200 && a < 200 + NRLY) act = rlyState[a - 200];
  else if (a >= 0 && a < NDEV) act = devState[a];
  if (ruleState[i] == want && (act < 0 || act == want)) return;   // уже в нужном состоянии
  if (a >= 200 && a < 200 + NRLY) {              // ESP-NOW реле/ворота — работают без брокера
    int r = a - 200;
    if (rlyNode[r] < 0) return;
    bool sent = rlyGate[r] ? nowSendGate(rlyNode[r], rlyIdx[r], want ? 0 : 1)   // want=1 -> открыть (act 0), want=0 -> закрыть (act 1)
                           : nowSendCmd(rlyNode[r], rlyIdx[r], want);
    if (!sent) return;
  } else {
    if (a < 0 || a >= NDEV || devSrc[a] != 0 || devSlotEmpty(a) || !cmdTopicFor(a).length()) return;
    mqtt.publish(cmdTopicFor(a).c_str(), payFor(a, want).c_str());
  }
  ruleState[i] = want;
  String nm;
  if (a >= 200 && a < 200 + NRLY) {
    int r = a - 200;
    nm = rlyName[r].length() ? rlyName[r] : (String("Реле ") + String(r + 1));
  } else if (a >= 0 && a < NDEV)
    nm = devLabel[a].length() ? devLabel[a] : (String("Плитка ") + String(a + 1));
  else nm = "Устройство ?";
  int s = ruleSen[i];
  String sn;
  if (s >= 100 && s < 100 + NESP)
    sn = espName[s - 100].length() ? espName[s - 100] : (String("ESP-NOW ") + String(s - 99));
  else if (s >= 0 && s < NSEN)
    sn = senName[s].length() ? senName[s] : (String("Датчик ") + String(s + 1));
  else
    sn = "Датчик ?";
  logEvent("Правило " + String(i + 1) + " (" + sn + "): " + nm + (want ? " вкл" : " выкл"));
  Serial.printf("Rule %d: %s = %d\n", i + 1, nm.c_str(), want);
}

static bool ruleGetVal(int sIdx, float &out) {
  if (sIdx >= 100 && sIdx < 100 + NESP) {          // ESP-NOW слот
    int e = sIdx - 100;
    if (!espNowOn || espNode[e] < 0 || !espSeen[e]) return false;
    if (millis() - espMs[e] > 300000UL) return false;   // данных нет дольше 5 минут
    out = espVal[e];
    return true;
  }
  if (sIdx < 0 || sIdx >= NSEN) return false;
  if (!senTopic[sIdx].length() || !senVal[sIdx].length()) return false;
  char *endp = nullptr;
  float v = strtof(senVal[sIdx].c_str(), &endp);
  if (endp == senVal[sIdx].c_str()) return false;
  out = v;
  return true;
}

static void ruleTick(lv_timer_t *) {
  static bool wasMq = false;
  bool up = mqtt.connected();
  if (up && !wasMq)
    for (int i = 0; i < NRULE; i++) ruleState[i] = -1;   // после переподключения переприменить
  wasMq = up;
  for (int i = 0; i < NRULE; i++) {
    if (!ruleEn[i]) continue;
    int a = ruleAct[i];
    if (a >= 200 && a < 200 + NRLY) {                    // ESP-NOW реле — работает без брокера
      if (!espNowOn) continue;
      if (rlyNode[a - 200] < 0 || !rlySeen[a - 200]) continue;
    } else {
      if (a < 0 || a >= NDEV || devSrc[a] != 0 || devSlotEmpty(a)) continue;
      if (!up) continue;                                 // MQTT-устройству нужен брокер
    }
    float v;
    if (!ruleGetVal(ruleSen[i], v)) continue;
    float hys = ruleHys[i] > 0.0f ? ruleHys[i] : 0.0f;
    int want = -1;
    if (ruleDir[i] == 0) {
      if (v < ruleThr[i] - hys) want = ruleActOn[i];
      else if (v > ruleThr[i] + hys) want = 1 - ruleActOn[i];
    } else {
      if (v > ruleThr[i] + hys) want = ruleActOn[i];
      else if (v < ruleThr[i] - hys) want = 1 - ruleActOn[i];
    }
    if (want >= 0) ruleApply(i, want);
  }
}

static void handleSaveRules() {
  bool rulesSaveBad = false;
  prefs.begin(CFG_NS, false);
  for (int i = 0; i < NRULE; i++) {
    String p = "r" + String(i);
    ruleEn[i]    = server.arg(p + "e") == "1";
    ruleSen[i]   = server.arg(p + "s").toInt();
    ruleDir[i]   = server.arg(p + "d").toInt();
    ruleThr[i]   = server.arg(p + "t").toFloat();
    ruleHys[i]   = server.arg(p + "h").toFloat();
    ruleAct[i]   = server.arg(p + "a").toInt();
    ruleActOn[i] = server.arg(p + "o").toInt();
    bool okS = (ruleSen[i] >= 0 && ruleSen[i] < NSEN) || (ruleSen[i] >= 100 && ruleSen[i] < 100 + NESP);
    if (!okS) ruleSen[i] = 0;
    if (!(ruleAct[i] >= 0 && ruleAct[i] < NDEV) &&
        !(ruleAct[i] >= 200 && ruleAct[i] < 200 + NRLY)) ruleAct[i] = -1;
    if (!rulePackWrite(i)) rulesSaveBad = true;
  }
  prefs.end();
  requestAutoBackup();
  for (int i = 0; i < NRULE; i++) ruleState[i] = -1;
  server.send(rulesSaveBad ? 500 : 200, "text/plain", rulesSaveBad ? "память настроек переполнена или ошибка записи" : "ok");
}

static void handleRules() {
  sendPageStart(5);
  String part = "<h2 class='ttl'>&#129300; Автоправила</h2>";
  part += "<div class='card'><p class='small' style='line-height:1.7'>Правило следит за датчиком: значение уходит за порог — ";
  part += "устройство выполняет действие, значение возвращается — выполняется противоположное. Гистерезис — запас вокруг порога, ";
  part += "чтобы правило не щёлкало туда-сюда при колебаниях. Проверка раз в 15 секунд. ";
  part += "Внимание: датчики и устройства общаются через брокер MQTT, поэтому без интернета правила не сработают.";
  part += "</p></div>";
  for (int i = 0; i < NRULE; i++) {
    String p = String(i);
    part += "<div class='card'>";
    part += "<label style='display:flex;align-items:center;gap:8px;font-size:14px;cursor:pointer'>";
    part += "<input type='checkbox' id='re" + p + "'" + (ruleEn[i] ? " checked" : "") + "> Правило включено</label>";
    part += "<div style='display:flex;flex-wrap:wrap;gap:14px;margin-top:12px'>";
    part += "<label style='flex:1;min-width:170px'>Датчик<select id='rs" + p + "'>";
    for (int s = 0; s < NSEN; s++) {
      String nm = senName[s].length() ? senName[s] : (String("Датчик ") + String(s + 1));
      part += "<option value='" + String(s) + "'";
      if (ruleSen[i] == s) part += " selected";
      part += ">" + htmlEsc(nm) + "</option>";
    }
    for (int e = 0; e < NESP; e++) {
      if (espNode[e] < 0 && !espName[e].length()) continue;
      int ix = 100 + e;
      String nm = espName[e].length() ? espName[e] : (String("ESP-NOW ") + String(e + 1));
      part += "<option value='" + String(ix) + "'";
      if (ruleSen[i] == ix) part += " selected";
      part += ">" + htmlEsc(nm) + "</option>";
    }
    part += "</select></label>";
    part += "<label style='flex:1;min-width:150px'>Условие<select id='rd" + p + "'>";
    part += "<option value='0'";
    if (ruleDir[i] == 0) part += " selected";
    part += ">ниже порога</option><option value='1'";
    if (ruleDir[i] == 1) part += " selected";
    part += ">выше порога</option></select></label>";
    part += "<label style='flex:1;min-width:120px'>Порог<input type='number' step='0.1' id='rt" + p + "' value='";
    part += String(ruleThr[i], 1);
    part += "'></label>";
    part += "<label style='flex:1;min-width:120px'>Гистерезис<input type='number' step='0.1' min='0' id='rh" + p + "' value='";
    part += String(ruleHys[i], 1);
    part += "'></label>";
    part += "<label style='flex:1;min-width:170px'>Устройство<select id='ra" + p + "'>";
    part += "<option value='-1'";
    if (ruleAct[i] < 0) part += " selected";
    part += ">— не выбрано —</option>";
    for (int j = 0; j < NDEV; j++) {
      if (devSlotEmpty(j) || devSrc[j] != 0) continue;   // радиослоты — не MQTT-устройства
      String nm = devLabel[j].length() ? devLabel[j] : (String("Плитка ") + String(j + 1));
      part += "<option value='" + String(j) + "'";
      if (ruleAct[i] == j) part += " selected";
      part += ">" + htmlEsc(nm) + "</option>";
    }
    for (int r = 0; r < NRLY; r++) {
      if (rlyNode[r] < 0 && !rlyName[r].length()) continue;
      int ix = 200 + r;
      String nm = rlyName[r].length() ? rlyName[r] : (String("Реле ") + String(r + 1));
      part += "<option value='" + String(ix) + "'";
      if (ruleAct[i] == ix) part += " selected";
      part += ">" + htmlEsc(nm) + "</option>";
    }
    part += "</select></label>";
    part += "<label style='flex:1;min-width:130px'>При срабатывании<select id='ro" + p + "'>";
    part += "<option value='1'";
    if (ruleActOn[i] != 0) part += " selected";
    part += ">включить</option><option value='0'";
    if (ruleActOn[i] == 0) part += " selected";
    part += ">выключить</option></select></label>";
    part += "</div></div>";
  }
  part += "<button onclick='saveRules()'>Сохранить правила</button>";
  part += "<p class='small' id='rms' style='margin-top:8px'></p>";
  server.sendContent(part);
  sendPageEnd();
}

static void handleSaveDev() {
  int i;
  if (server.hasArg("i")) {
    i = server.arg("i").toInt();
    if (i < 0 || i >= NDEV) { server.send(400, "text/plain", "fail"); return; }
  } else {
    i = -1;
    for (int k = 0; k < NDEV; k++)
      if (devSlotEmpty(k)) { i = k; break; }
    if (i < 0) { server.send(400, "text/plain", "nofree"); return; }
  }
  bool wasEmpty = devSlotEmpty(i);
  devLabel[i] = server.arg("l");
  devTopic[i] = server.arg("t");
  devCmd[i]   = server.arg("c");
  devPay[i]   = server.arg("p");
  if (!devPay[i].length()) devPay[i] = "1|0";
  int ix = server.arg("ix").toInt();
  if (ix < 0 || ix >= NIC) ix = 0;
  devIconIx[i] = ix;
  int r = server.hasArg("r") ? server.arg("r").toInt() : devRoom[i];
  if (r < -1 || r >= NROOM) r = -1;
  devRoom[i] = r;
  if (server.hasArg("sh")) devShow[i] = (server.arg("sh") == "1");
  int src = server.hasArg("s") ? server.arg("s").toInt() : devSrc[i];
  if (src < 0 || src > 2) src = 0;
  int lk = server.hasArg("sl") ? server.arg("sl").toInt() : devLink[i];
  if (src == 0) lk = -1;
  else if (lk < 0 || lk >= (src == 1 ? NESP : NRLY)) lk = -1;
  if (src != devSrc[i] || lk != devLink[i]) { devState[i] = -1; devVal[i] = ""; }
  devSrc[i] = src;
  devLink[i] = lk;
  if (src == 1 && lk >= 0) devSyncEsp(lk);
  if (src == 2 && lk >= 0) devSyncRly(lk);
  if (wasEmpty && (devLabel[i].length() || devTopic[i].length())) devAuto[i] = false;
  prefs.begin(CFG_NS, false);
  bool devSaveBad = !devPackWrite(i);
  prefs.end();
  requestAutoBackup();
  buildDevTiles();
  devRedraw(i);
  Serial.printf("Dev %d saved: %s -> %s show=%d src=%d link=%d\n", i, devLabel[i].c_str(), devTopic[i].c_str(), devShow[i], devSrc[i], devLink[i]);
  server.send(devSaveBad ? 500 : 200, "text/plain", devSaveBad ? "память настроек переполнена или ошибка записи" : "ok");
}

static void handleClearDev() {
  int i = server.arg("i").toInt();
  if (i < 0 || i >= NDEV) { server.send(400, "text/plain", "fail"); return; }
  devLabel[i] = "";
  devTopic[i] = "";
  devCmd[i]   = "";
  devPay[i]   = "1|0";
  devVal[i]   = "";
  devState[i] = -1;
  devAuto[i]  = false;
  devRoom[i]  = -1;
  devShow[i] = true;
  devSrc[i] = 0;
  devLink[i] = -1;
  tmrAct[i] = 0; tmrMin[i] = 0; tmrCondT[i] = ""; tmrCondV[i] = ""; tmrCondCmp[i] = 0;
  tmrCondOk[i] = false; tmrOn[i] = false; tmrAt[i] = 0;
  prefs.begin(CFG_NS, false);
  prefs.remove(("D" + String(i)).c_str());
  prefs.remove(("T" + String(i)).c_str());
  devOldRemove(i);
  prefs.end();
  requestAutoBackup();
  buildDevTiles();
  server.send(200, "text/plain", "ok");
}

static void devCard(int i, bool isNew) {
  String b;
  b.reserve(2600);
  String idS = isNew ? String("N") : String(i);
  if (isNew) {
    b = "<div class='scard'><div class='srow'>";
    b += "<div class='sic'>" + icoSvg(0) + "</div>";
    b += "<div class='smid'><div class='snm' style='color:var(--acc)'>+ Новая плитка</div>"
         "<div class='ssub'>займёт первый свободный слот</div></div></div>";
    b += "<div class='sbtns'><button type='button' class='ghost' onclick='newDev()'>Добавить плитку</button></div>";
    b += "<div class='sedit' id='devNew' style='display:none'>";
    b += "<label class='small' style='white-space:nowrap'><input type='checkbox' id='dshN' checked style='width:auto'> Показывать на экране</label>";
  } else {
    b = "<div class='scard'><div class='srow'>";
    b += "<div class='sic'>" + icoSvg(devIconIx[i]) + "</div>";
    String autoMark = devAuto[i] ? String(" *") : String("");
    String subTxt = (devSrc[i] == 0) ? devTopic[i]
                  : devKey(i) + (devSrc[i] == 1 ? String(" · радиодатчик") : String(" · радиореле"));
    b += "<div class='smid'><div class='snm'>" + htmlEsc(devLabel[i]) + autoMark +
         "</div><div class='ssub'>" + htmlEsc(subTxt) + "</div></div>";
    b += "<label class='small' style='white-space:nowrap;flex:none'>на экране"
         "<input type='checkbox' id='dsh" + String(i) + "'" + (devShow[i] ? " checked" : "") +
         " style='width:auto;margin-left:5px' onchange='devShowChk(this," + String(i) + ")'></label>";
    b += "</div>";
    b += "<div class='sbtns'><button type='button' class='ghost' onclick='edDev(" + String(i) + ")'>Изменить</button>";
    if (devSrc[i] != 1) b += "<button type='button' class='ghost' onclick='location.href=\"/tmr?i=" + String(i) + "\"'>⚙ Настройки</button>";
    b += "</div>";
    b += "<div class='sedit' id='ded" + String(i) + "' style='display:none'>";
  }

  int curIx = isNew ? 0 : devIconIx[i];
  b += "<label class='small'>Иконка:</label><div class='icpick'>";
  for (int k = 0; k < NIC; k++) {
    bool sel = (curIx == k);
    b += "<span data-ix='" + String(k) + "' title='" + IC_NAMES[k] +
         "' onclick='pickDevIc(" + "\\" + "'" + idS + "\\" + "',this)'" + (sel ? " class='sel'" : "") + ">" +
         icoSvg(k) + "</span>";
  }
  b += "</div><input type='hidden' id='dicv" + idS + "' value='" + String(curIx) + "'>";

  b += "<label class='small'>Имя (надпись на плитке):</label>"
       "<input type='text' id='dl" + idS + "' value='" + htmlEsc(isNew ? String("") : devLabel[i]) + "' placeholder='например, Лампа'>";
  b += "<label class='small'>Топик состояния (откуда приходит значение):</label>"
       "<input type='text' id='dt" + idS + "' value='" + htmlEsc(isNew ? String("") : devTopic[i]) + "' placeholder='например, esp/relay/status'>";
  b += "<label class='small'>Топик команды (пусто = авт. подтопик /Set):</label>"
       "<input type='text' id='dc" + idS + "' value='" + htmlEsc(isNew ? String("") : devCmd[i]) + "'>";
  b += "<label class='small'>Payload ВКЛ|ВЫКЛ, например 1|0:</label>"
       "<input type='text' id='dp" + idS + "' value='" + htmlEsc(isNew ? String("1|0") : devPay[i]) + "'>";

  int curSrc = isNew ? 0 : devSrc[i];
  int curLink = isNew ? -1 : devLink[i];
  String vs0 = (curSrc == 0) ? " selected" : "", vs1 = (curSrc == 1) ? " selected" : "", vs2 = (curSrc == 2) ? " selected" : "";
  b += "<label class='small'>Источник плитки:</label><select id='dsrc" + idS + "' onchange='srcTgl(this)'>";
  b += "<option value='0'" + vs0 + ">MQTT</option>";
  b += "<option value='1'" + vs1 + ">Радиодатчик ESP-NOW</option>";
  b += "<option value='2'" + vs2 + ">Радиореле ESP-NOW</option></select>";
  b += "<span id='dsw" + idS + "' style='display:" + String(curSrc == 0 ? "none" : "inline") + "'>";
  b += "<label class='small'>Слот радиодатчика:</label><select id='dsen" + idS + "' style='display:" + String(curSrc == 1 ? "inline" : "none") + "'>";
  for (int k = 0; k < NESP; k++) {
    String nm = espName[k].length() ? espName[k] : (String("датчик ") + String(k));
    if (espNode[k] >= 0) nm += " (узел " + String(espNode[k]) + ")";
    b += "<option value='" + String(k) + "'" + String(curSrc == 1 && curLink == k ? " selected" : "") + ">" + htmlEsc(nm) + "</option>";
  }
  b += "</select>";
  b += "<label class='small'>Слот радиореле:</label><select id='dsrl" + idS + "' style='display:" + String(curSrc == 2 ? "inline" : "none") + "'>";
  for (int k = 0; k < NRLY; k++) {
    String nm = rlyName[k].length() ? rlyName[k] : (String("реле ") + String(k));
    if (rlyNode[k] >= 0) nm += " (узел " + String(rlyNode[k]) + ", вых. " + String(rlyIdx[k] + 1) + ")";
    b += "<option value='" + String(k) + "'" + String(curSrc == 2 && curLink == k ? " selected" : "") + ">" + htmlEsc(nm) + "</option>";
  }
  b += "</select>";
  b += "<div class='small'>Плитка покажет значение радиодатчика или состояние радиореле; поля MQTT выше при этом не используются.</div></span>";

  int curRoom = isNew ? -1 : devRoom[i];
  b += "<label class='small'>Плитка-комната (кнопка на «Статусе» попадёт в эту плитку):</label><select id='dr" + idS + "'>";
  b += "<option value='-1'" + String(curRoom < 0 ? " selected" : "") + ">— без комнаты —</option>";
  for (int r = 0; r < NROOM; r++) {
    if (!roomName[r].length()) continue;
    b += "<option value='" + String(r) + "'" + String(curRoom == r ? " selected" : "") + ">" + htmlEsc(roomName[r]) + "</option>";
  }
  b += "</select>";

  if (isNew) {
    b += "<button type='button' onclick='saveNew()'>Создать</button>";
  } else {
    b += "<div class='sbtns'>";
    b += "<button type='button' onclick='saveDev(" + String(i) + ")'>Сохранить</button>";
    b += "<button type='button' class='ghost' onclick='clearDev(" + String(i) + ")'>Убрать</button>";
    b += "</div>";
  }
  b += "</div></div>";
  server.sendContent(b);
}

static void handleSaveSen() {
  int i = server.arg("i").toInt();
  if (i < 0 || i >= NSEN) { server.send(400, "text/plain", "fail"); return; }
  senName[i]  = server.arg("n");
  senTopic[i] = server.arg("t");
  senUnit[i]  = server.arg("u");
  prefs.begin(CFG_NS, false);
  prefs.putString(("s" + String(i) + "n").c_str(), senName[i]);
  prefs.putString(("s" + String(i) + "t").c_str(), senTopic[i]);
  prefs.putString(("s" + String(i) + "u").c_str(), senUnit[i]);
  prefs.end();
  requestAutoBackup();
  if (!senName[i].length()) senVal[i] = "";
  applySenConfig();
  Serial.printf("Sen %d: %s <- %s\n", i, senName[i].c_str(), senTopic[i].c_str());
  server.send(200, "text/plain", "ok");
}

static void handleSaveRooms() {
  prefs.begin(CFG_NS, false);
  for (int r = 0; r < NROOM; r++) {
    String n = server.hasArg("n" + String(r)) ? server.arg("n" + String(r)) : roomName[r];
    n.trim();
    if (n == roomName[r]) continue;
    if (n.length()) {
      roomName[r] = n;
      prefs.putString(("room" + String(r) + "n").c_str(), n);
    } else {
      roomName[r] = "";
      prefs.remove(("room" + String(r) + "n").c_str());
      for (int i = 0; i < NDEV; i++)
        if (devRoom[i] == r) {
          devRoom[i] = -1;
          if (!devPackWrite(i)) Serial.printf("SAVE: dev %d pack fail\n", i);
        }
    }
  }
  prefs.end();
  requestAutoBackup();
  server.send(200, "text/plain", "ok");
}

static void handleDev() {
  sendPageStart(3);
  server.sendContent("<div class='card'><h2>&#128241; Плитки</h2>"
    "<p class='small'>Плитка — устройство по MQTT или радиослот ESP-NOW (датчик/реле). Чекбокс «на экране» выводит плитку на дисплей: максимум 9 отмеченных (сетка 3x3). Автоподхваченные устройства ESP Easy и Home Assistant помечены *, их тоже можно редактировать.</p></div>");
  server.sendContent("<div class='card'><h2>&#127968; Плитки-комнаты</h2>"
    "<p class='small'>На вкладке «Статус» кнопки группируются в плитки-комнаты в стиле экранных. Напишите названия комнат (пустое поле — плитки не будет) и сохраните. Затем в карточке каждого устройства выберите нужную комнату.</p>");
  for (int r = 0; r < NROOM; r += 2) {
    String b;
    b.reserve(400);
    b = "<div class='drow'>";
    b += "<input type='text' id='rn" + String(r) + "' value='" + htmlEsc(roomName[r]) + "' placeholder='комната " + String(r + 1) + "'>";
    if (r + 1 < NROOM)
      b += "<input type='text' id='rn" + String(r + 1) + "' value='" + htmlEsc(roomName[r + 1]) + "' placeholder='комната " + String(r + 2) + "'>";
    b += "</div>";
    server.sendContent(b);
  }
  server.sendContent("<button type='button' onclick='saveRooms()'>Сохранить комнаты</button></div>");
  for (int i = 0; i < NDEV; i++) {
    if (devSlotEmpty(i)) continue;
    devCard(i, false);
  }
  server.sendContent("<div class='card'><h2>&#127793; Датчики (крупные плитки)</h2>"
    "<p class='small'>Большие плитки на экране — как «Теплица»: имя, топик MQTT и единица измерения. Значение приходит по топику состояния. Оставьте имя пустым — плитка не показывается.</p></div>");
  for (int i = 0; i < NSEN; i++) {
    String b;
    b.reserve(1200);
    b = "<div class='scard'><div class='srow'>";
    b += "<div class='sic'>" + icoSvg(1) + "</div>";
    String nmShow = senName[i].length() ? htmlEsc(senName[i]) : (String("Датчик ") + String(i + 1));
    String subShow = (senTopic[i].length() ? htmlEsc(senTopic[i]) : String("не настроен"));
    if (senUnit[i].length()) subShow += ", " + htmlEsc(senUnit[i]);
    b += "<div class='smid'><div class='snm'>" + nmShow + "</div><div class='ssub'>" + subShow + "</div></div></div>";
    b += "<div class='sedit' style='display:block'>";
    b += "<div class='drow'>";
    b += "<input type='text' id='sn" + String(i) + "' value='" + htmlEsc(senName[i]) + "' placeholder='имя, например Влажность'>";
    b += "<input type='text' id='su" + String(i) + "' value='" + htmlEsc(senUnit[i]) + "' placeholder='ед., например %' style='flex:0 0 110px'>";
    b += "</div>";
    b += "<input type='text' id='st" + String(i) + "' value='" + htmlEsc(senTopic[i]) + "' placeholder='топик состояния, например esp/soil/hum'>";
    b += "<button type='button' onclick='saveSen(" + String(i) + ")'>Сохранить</button>";
    b += "</div></div>";
    server.sendContent(b);
  }
  devCard(-1, true);
  sendPageEnd();
}

static void handleJstatus() {
  String j;
  j.reserve(2048);
  j = "{\"dev\":[";
  bool first = true;
  for (int i = 0; i < NDEV; i++) {
    if (!devLabel[i].length()) continue;
    if (!first) j += ",";
    first = false;
    bool devG = (devSrc[i] == 2 && devLink[i] >= 0 && devLink[i] < NRLY && rlyGate[devLink[i]]);
    j += "{\"i\":" + String(i) + ",\"t\":\"" + jsonEsc(devKey(i)) + "\",\"s\":" + String(devState[i]) +
         (devG ? ",\"g\":1" : "") +
         ",\"v\":\"" + jsonEsc(devVal[i]) + "\"";
    if (tmrMin[i] > 0 || tmrOn[i]) {
      long nowT = (long)time(nullptr);
      long left = tmrOn[i] ? (tmrAt[i] - nowT) : 0;
      int lm = left > 0 ? (int)((left + 59) / 60) : 0;
      int waitCond = (tmrOn[i] && left <= 0 && tmrCondT[i].length() && !tmrCondOk[i]) ? 1 : 0;
      j += ",\"tm\":{\"a\":" + String(tmrAct[i]) + ",\"m\":" + String(tmrMin[i]) +
           ",\"ct\":\"" + jsonEsc(tmrCondT[i]) + "\",\"cv\":\"" + jsonEsc(tmrCondV[i]) +
           "\",\"cc\":" + String(tmrCondCmp[i]) + ",\"on\":" + String(tmrOn[i] ? 1 : 0) +
           ",\"w\":" + String(waitCond) + ",\"l\":" + String(lm) + "}";
    }
    j += "}";
  }
  String hmJ, dtJ;
  timeStrs(hmJ, dtJ);
  String espArr, rlyArr;
  for (int i = 0; i < NESP; i++) {
    if (!espName[i].length()) continue;
    if (espArr.length()) espArr += ",";
    unsigned long age = espSeen[i] ? (millis() - espMs[i]) / 1000 : 0;
    bool fresh = espSeen[i] && age <= 300;
    espArr += "{\"i\":" + String(i) + ",\"n\":\"" + jsonEsc(espName[i]) +
              "\",\"m\":" + String(espMetric[i]) +
              ",\"v\":\"" + (fresh ? String(espVal[i], 1) + (espMetric[i] == 1 ? " C" : " %") : String("--")) +
              "\",\"c\":" + (espSeen[i] ? String(age) : String("-1")) +
              ",\"b\":" + String(espBatt[i]) + "}";
  }
  for (int i = 0; i < NRLY; i++) {
    if (!rlyName[i].length()) continue;
    if (rlyArr.length()) rlyArr += ",";
    unsigned long age = rlySeen[i] ? (millis() - rlyMs[i]) / 1000 : 0;
    rlyArr += "{\"i\":" + String(i) + ",\"n\":\"" + jsonEsc(rlyName[i]) +
              "\",\"g\":" + String(rlyGate[i] ? 1 : 0) +
              ",\"x\":" + String(rlyIdx[i]) +
              ",\"s\":" + String(rlyState[i]) +
              ",\"p\":" + String(rlyPos[i]) +
              ",\"m\":" + String(rlyMov[i]) +
              ",\"d\":" + String(rlyDir[i]) +
              ",\"e\":" + String(rlyThEn[i] ? 1 : 0) +
              ",\"t\":" + String(rlyThThr[i], 1) +
              ",\"c\":" + (rlySeen[i] ? String(age) : String("-1")) +
              ",\"b\":" + String(rlyBatt[i]) + "}";
  }
  String senArr;
  for (int i = 0; i < NSEN; i++) {
    if (i) senArr += ",";
    senArr += "{\"i\":" + String(i) + ",\"n\":\"" + jsonEsc(senName[i]) + "\",\"v\":\"" + jsonEsc(senVal[i]) +
              "\",\"u\":\"" + jsonEsc(senUnit[i]) + "\"}";
  }
  WxData c = wxGet();
  j += "],\"temp\":\"" + String(c.temp, 1) +
       "\",\"hum\":\"" + String(c.hum) +
       "\",\"wind\":\"" + String(c.wind, 1) +
       "\",\"gh\":\"" + (isnan(ghTemp) ? String("--") : String(ghTemp, 1)) +
       "\",\"br\":" + String(targetBrightness()) +
       ",\"gal\":" + String(ghAlarm) +
       ",\"sen\":[" + senArr + "]" +
       ",\"noct\":" + String(nightOverride ? 1 : 0) +
        ",\"hm\":\"" + hmJ + "\",\"dt\":\"" + dtJ + "\"" +
       ",\"wifi\":" + String(WiFi.status() == WL_CONNECTED ? 1 : 0) +
       ",\"ssid\":\"" + jsonEsc(WiFi.status() == WL_CONNECTED ? WiFi.SSID() : String("")) + "\"" +
       ",\"fw\":\"" + FW_FULL + "\"" +
       ",\"sd\":" + String(sdOk ? 1 : 0) +
       ",\"sdFree\":" + String(sdFreeMB()) +
       ",\"sdTotal\":" + String(sdTotalMB()) +
       ",\"lost\":" + String((wifiWasConnected && WiFi.status() != WL_CONNECTED) ? 1 : 0) +
       ",\"esp\":[" + espArr + "],\"rly\":[" + rlyArr + "]}";
  server.sendHeader("Cache-Control", "no-store");
  server.send(200, "application/json", j);
}

static String scenInfo(int i) {
  String inf;
  int s = parseClock(scenStart[i]);
  if (s >= 0) {
    int stop = -1;
    if (scenStop[i].length()) stop = parseClock(scenStop[i]);
    else if (scenDur[i] > 0) stop = (s + scenDur[i]) % 1440;
    char b[24];
    if (stop >= 0)
      snprintf(b, sizeof(b), "%02d:%02d-%02d:%02d", s / 60, s % 60, stop / 60, stop % 60);
    else
      snprintf(b, sizeof(b), "%02d:%02d", s / 60, s % 60);
    inf = b;
  }
  if (scenCondT[i].length())
    inf += inf.length() ? " + условие" : "по условию";
  return inf;
}

static String devTileHtml(int i) {
  String s;
  bool gateT = (devSrc[i] == 2 && devLink[i] >= 0 && devLink[i] < NRLY && rlyGate[devLink[i]]);
  String offCls = devShow[i] ? String("") : String(" off");
  String offTag = devShow[i] ? String("") : String("<div class='un'>не на экране</div>");
  String tmTxt = "⏱ таймер";
  if (tmrOn[i]) {
    time_t nw = time(nullptr);
    long left = tmrAt[i] - (long)nw;
    if (left < 0) left = 0;
    int lm = (int)((left + 59) / 60);
    tmTxt = "⏱ " + String(tmrAct[i] ? "вкл" : "выкл");
    if (lm > 0) tmTxt += " через " + String(lm) + " мин";
    else if (tmrCondT[i].length() && !tmrCondOk[i]) tmTxt += " ждёт условие";
    else tmTxt += " сейчас";
  }
  if (devState[i] == 0 || devState[i] == 1) {
    bool on = (devState[i] == 1);
    String tmTag = "<a href='/tmr?i=" + String(i) + "' class='un tmr' style='color:var(--acc);text-decoration:none;display:block' onclick='event.stopPropagation()'>" + tmTxt + "</a>";
    s = "<div class='tile act dev" + String(on ? " on" : "") + offCls +
        "' data-t='" + htmlEsc(devKey(i)) + "' data-i='" + String(i) +
        "' data-on='" + (on ? "1" : "0") + "' onclick='tg(this)'>"
        "<div class='ic'>" + icoSvg(devIconIx[i]) + "</div>"
        "<div class='nm'>" + htmlEsc(devLabel[i]) + "</div>" +
        "<div class='vl'>" + (gateT ? (devVal[i].length() ? htmlEsc(devVal[i]) : String("--")) : (on ? "ВКЛ" : "ВЫКЛ")) + "</div>" +
        "<span class='sw'></span>" + offTag + tmTag + "</div>";
  } else {
    s = "<div class='tile dev" + offCls + "' data-t='" + htmlEsc(devKey(i)) + "'>" +
        "<div class='ic'>" + icoSvg(devIconIx[i]) + "</div><div class='nm'>" + htmlEsc(devLabel[i]) + "</div>" +
        "<div class='vl'>" + (devVal[i].length() ? htmlEsc(devVal[i]) : String("--")) + "</div>" + offTag + "</div>";
  }
  return s;
}

static void handleStatus() {
  WxData c = wxGet();

  sendPageStart(0);

  String part;
  part.reserve(512);
  part = "<details class=\"card\"><summary>&#128200; Сводка</summary><p style=\"font-size:13px;line-height:1.6\">";
  if (setupMode) {
    part += "<b>Режим настройки.</b> Точка доступа " AP_NAME ", http://192.168.4.1";
  } else {
    String suns = "ожидание погоды...";
    if (c.sunOk && c.rise >= 0 && c.set >= 0) {
      char sb[64];
      snprintf(sb, sizeof(sb), "Восход: %02d:%02d &nbsp; Закат: %02d:%02d",
               c.rise / 60, c.rise % 60, c.set / 60, c.set % 60);
      suns = sb;
    }
    part += "<b>Wi-Fi:</b> " + WiFi.localIP().toString() +
            " | MQTT: " + (mqtt.connected() ? String("подключен") : String("нет")) +
            "<br>Погода: " + (c.ready ? String(c.temp, 1) + " C, влажн. " + String(c.hum) + "%, ветер " + String(c.wind, 1) + " м/с" : String("загрузка...")) +
            "<br>Солнце: " + suns +
            "<br>SD-карта: " + (sdOk ? String("OK, свободно ") + String(sdFreeMB()) + " из " + String(sdTotalMB()) + " МБ" : String("не найдена")) +
            "<br>Яркость сейчас: <span id='brnow'>" + String(targetBrightness()) + "%</span>";
  }
  part += "</p></details>";
  server.sendContent(part);

  part = R"rawliteral(<h2 class="ttl">&#9728;&#65039; Погода и датчики</h2><div class="grid">)rawliteral";
  if (c.ready) {
    String wxUrl = "https://open-meteo.com?latitude=" + htmlEsc(latSaved) + "&longitude=" + htmlEsc(lonSaved);
    part += "<a class='tile' href='" + wxUrl + "' target='_blank' style='text-decoration:none;color:inherit'>" +
            "<div class='vl' id='wx_t' style='font-size:30px;margin-top:8px'>" +
            String(c.temp, 1) + "&#176;</div><div class='nm'>На улице</div></a>";
    part += "<a class='tile' href='" + wxUrl + "' target='_blank' style='text-decoration:none;color:inherit'>" +
            "<div class='vl' id='wx_h' style='font-size:30px;margin-top:8px'>" +
            String(c.hum) + "%</div><div class='nm'>Влажность</div></a>";
    part += "<a class='tile' href='" + wxUrl + "' target='_blank' style='text-decoration:none;color:inherit'>" +
            "<div class='vl' id='wx_w' style='font-size:30px;margin-top:8px'>" +
            String(c.wind, 1) + "</div><div class='nm'>Ветер, м/с</div></a>";
  }
  if (!isnan(ghTemp))
    part += "<div class='tile' id='gh_tile'><div class='vl' id='wx_g' style='font-size:30px;margin-top:8px'>" +
            String(ghTemp, 1) + "&#176;</div><div class='nm'>Теплица</div></div>";
  for (int i = 0; i < NSEN; i++) {
    if (!senName[i].length()) continue;
    part += "<div class='tile'><div class='vl' id='senV" + String(i) + "' style='font-size:30px;margin-top:8px'>" +
            (senVal[i].length() ? htmlEsc(senVal[i]) : String("--")) + htmlEsc(senUnit[i]) + "</div><div class='nm'>" +
            htmlEsc(senName[i]) + "</div></div>";
  }
  part += "</div>";
  server.sendContent(part);

  part = R"rawliteral(<h2 class="ttl">&#128379; Устройства</h2>)rawliteral";

  int rcnt[NROOM] = {0};
  bool unass[NDEV];
  int nUn = 0;
  for (int i = 0; i < NDEV; i++) {
    unass[i] = false;
    if (!devLabel[i].length()) continue;
    int r = devRoom[i];
    if (r >= 0 && r < NROOM && roomName[r].length()) rcnt[r]++;
    else { unass[i] = true; nUn++; }
  }
  part += "<div class='rwrap'>";
  for (int r = 0; r < NROOM; r++) {
    if (!rcnt[r]) continue;
    part += "<div class='rtile'><div class='rname'>" + htmlEsc(roomName[r]) + "</div><div class='rgrid'>";
    for (int i = 0; i < NDEV; i++)
      if (devLabel[i].length() && !unass[i] && devRoom[i] == r) part += devTileHtml(i);
    part += "</div></div>";
  }
  if (nUn) {
    part += "<div class='rtile' style='grid-column:1/-1'><div class='rname'>Прочее</div><div class='rgrid'>";
    for (int i = 0; i < NDEV; i++)
      if (unass[i]) part += devTileHtml(i);
    part += "</div></div>";
  }
  part += "</div>";
  server.sendContent(part);

  // --- ESP-NOW: радиодатчики и реле ---
  {
    int espCnt = 0, rlyCnt = 0;
    for (int i = 0; i < NESP; i++) if (espName[i].length()) espCnt++;
    for (int i = 0; i < NRLY; i++) if (rlyName[i].length()) rlyCnt++;
    if (espCnt || rlyCnt) {
      String en;
      en.reserve(2048);
      en = R"rawliteral(<div class="card"><h2 style="margin:4px 0 10px">&#128225; Радиодатчики и реле (ESP-NOW)</h2>)rawliteral";
      if (!espNowOn) {
        en += "<p class='small'>Приём выключен — включи галочку «Приём ESP-NOW» на вкладке «Настройки».</p></div>";
      } else {
        if (espCnt) {
          en += "<p class='small' style='margin:6px 0 2px'><b>Датчики</b></p>";
          for (int i = 0; i < NESP; i++) {
            if (!espName[i].length()) continue;
            unsigned long age = espSeen[i] ? (millis() - espMs[i]) / 1000 : 0;
            String val = (espSeen[i] && age <= 300) ? (String(espVal[i], 1) + (espMetric[i] == 1 ? " C" : " %")) : String("--");
            en += "<div style='display:flex;justify-content:space-between;gap:10px;padding:7px 0;border-bottom:1px solid var(--bord)'>"
                  "<span>" + htmlEsc(espName[i]) + "<span class='small'> &nbsp;узел " + String(espNode[i]) + (espMetric[i] == 1 ? ", C" : ", %") + "</span></span>"
                  "<span><span id='espv" + String(i) + "'>" + htmlEsc(val) + "</span><span class='small' id='espc" + String(i) + "'></span></span></div>";
          }
        }
        if (rlyCnt) {
          en += "<p class='small' style='margin:10px 0 2px'><b>Реле</b></p>";
          for (int i = 0; i < NRLY; i++) {
            if (!rlyName[i].length()) continue;
            en += "<div style='display:flex;justify-content:space-between;gap:10px;padding:7px 0;border-bottom:1px solid var(--bord)'>"
                  "<span>" + htmlEsc(rlyName[i]) + "<span class='small'> &nbsp;узел " + String(rlyNode[i]) + ", вых. " + String(rlyIdx[i] + 1) +
                  (rlyThEn[i] ? String(" · термостат: вкл ") + (rlyThInv[i] ? "выше " : "ниже ") + String(rlyThThr[i], 1) + " C" : String("")) + "</span></span>"
                  "<span><span id='rlyv" + String(i) + "'>" + (rlyState[i] == 0 ? "ВЫКЛ" : rlyState[i] == 1 ? "ВКЛ" : "--") + "</span><span class='small' id='rlyc" + String(i) + "'></span></span></div>";
          }
        }
        en += "</div>";
      }
      server.sendContent(en);
    }
  }

  bool anyScen = false;
  part = "";
  for (int i = 0; i < NSCEN; i++) {
    if (!scenName[i].length()) continue;
    if (!anyScen) {
      part = R"rawliteral(<h2 class="ttl">&#9889; Сценарии</h2><div class="grid">)rawliteral";
      anyScen = true;
    }
    part += "<div class='tile act" + String(scenEnabled[i] ? "" : " off") + "' onclick='runScen(" + String(i) + ")'>"
            "<div class='ic'>" + icoSvg(scenIconIx[i]) + "</div><div class='nm'>" + htmlEsc(scenName[i]) + "</div>"
            "<div class='vl' style='color:var(--acc)'>Запустить</div>" +
            (scenInfo(i).length() ? "<div class='un'>" + htmlEsc(scenInfo(i)) + "</div>" : "") +
            "</div>";
  }
  if (anyScen) {
    part += "</div><p style=\"text-align:center;margin-top:6px\"><span class=\"small\">Редактирование — на вкладке «Сценарии»</span></p>";
    server.sendContent(part);
  }

  part = R"rawliteral(<p style="text-align:center;margin-top:14px"><span class="small">Значения обновляются автоматически каждые 5 секунд</span></p></body></html>)rawliteral";
  server.sendContent(part);

  sendPageEnd();
}

static void handleScen() {
  sendPageStart(1);
  String part;
  part.reserve(1024);
  part = R"rawliteral(<div class="card"><h2>&#128161; Автоматизации</h2>
<p class="small">Переключатель справа включает или выключает автоматизацию: выключенная не реагирует на расписание и условия, но её можно запустить вручную. «Изменить» раскрывает настройки. Команды — по одной в строке: <b>топик=payload</b>.</p></div>)rawliteral";
  server.sendContent(part);

  static const char *WD[7] = {"Пн", "Вт", "Ср", "Чт", "Пт", "Сб", "Вс"};
  for (int i = 0; i < NSCEN; i++) {
    String b;
    b.reserve(2600);

    b += "<div class='scard" + String(scenEnabled[i] ? "" : " off") + "'><div class='srow'>";
    b += "<div class='sic'>" + icoSvg(scenIconIx[i]) + "</div>";
    String nmShow = scenName[i].length() ? scenName[i] : ("Сценарий " + String(i + 1));
    String subShow = scenInfo(i).length() ? scenInfo(i) : String("без триггера");
    b += "<div class='smid'><div class='snm'>" + htmlEsc(nmShow) +
         "</div><div class='ssub'>" + htmlEsc(subShow) + "</div></div>";
    b += "<label class='tgl' id='tgl" + String(i) + "'>"
         "<input type='checkbox'" + (scenEnabled[i] ? " checked" : "") +
         " onchange='tglScen(" + String(i) + ",this)'><span class='tr'></span></label>";
    b += "</div>";

    b += "<div class='sbtns'>";
    b += "<button type='button' class='ghost' onclick='runScen(" + String(i) + ")'>Запустить</button>";
    b += "<button type='button' class='ghost' onclick='edScen(" + String(i) + ")'>Изменить</button>";
    b += "</div>";

    b += "<div class='sedit' id='ed" + String(i) + "' style='display:none'>";
    b += "<div class='drow'><input type='text' id='sn" + String(i) + "' value='" +
         htmlEsc(scenName[i]) + "' placeholder='название сценария'></div>";

    b += "<label class='small'>Иконка:</label><div class='icpick'>";
    for (int k = 0; k < NIC; k++) {
      bool sel = (scenIconIx[i] == k);
      b += "<span data-ix='" + String(k) + "' title='" + IC_NAMES[k] +
           "' onclick='pickIc(" + String(i) + ",this)'" + (sel ? " class='sel'" : "") + ">" +
           icoSvg(k) + "</span>";
    }
    b += "</div><input type='hidden' id='icv" + String(i) + "' value='" + String(scenIconIx[i]) + "'>";

    b += "<label class='small'>Включение (команды):</label><textarea id='sc" + String(i) +
         "' rows='3' style='width:100%;padding:10px;border:1px solid var(--bord);border-radius:9px;background:var(--tile);color:var(--txt);font-family:monospace;font-size:13px;box-sizing:border-box'>" +
         htmlEsc(scenCmds[i]) + "</textarea>";
    b += "<label class='small'>Отключение (команды, можно пусто):</label><textarea id='so" + String(i) +
         "' rows='3' style='width:100%;padding:10px;border:1px solid var(--bord);border-radius:9px;background:var(--tile);color:var(--txt);font-family:monospace;font-size:13px;box-sizing:border-box'>" +
         htmlEsc(scenOff[i]) + "</textarea>";

    b += "<label class='small'>Расписание (дни, старт, остановка или длительность):</label><div class='drow' style='flex-wrap:wrap;gap:6px'>";
    for (int k = 0; k < 7; k++) {
      bool on = (scenWday[i] == 0) || (scenWday[i] & (1 << k));
      b += "<label class='small' style='white-space:nowrap'><input type='checkbox' id='sw" +
           String(i) + "_" + String(k) + "'" + (on ? " checked" : "") +
           " style='width:auto'>" + String(WD[k]) + "</label>";
    }
    b += "</div><div class='drow'>";
    b += "<input type='time' id='ss" + String(i) + "' value='" + htmlEsc(scenStart[i]) + "' title='старт'>";
    b += "<input type='time' id='se" + String(i) + "' value='" + htmlEsc(scenStop[i]) + "' title='остановка'>";
    b += "<input type='number' id='sd" + String(i) + "' value='" + String(scenDur[i]) +
         "' min='0' max='1439' placeholder='длит., мин' title='если остановка пуста'>";
    b += "</div>";

    b += "<label class='small'>Условие: топик, сравнение и значение (пусто = без условия):</label><div class='drow'>";
    b += "<input type='text' id='sct" + String(i) + "' value='" + htmlEsc(scenCondT[i]) + "' placeholder='топик условия'>";
    b += "<select id='scc" + String(i) + "'>";
    b += "<option value='0'" + String(scenCondCmp[i] == 0 ? " selected" : "") + ">= равно</option>";
    b += "<option value='1'" + String(scenCondCmp[i] == 1 ? " selected" : "") + ">&lt; меньше</option>";
    b += "<option value='2'" + String(scenCondCmp[i] == 2 ? " selected" : "") + ">&gt; больше</option>";
    b += "</select>";
    b += "<input type='text' id='scv" + String(i) + "' value='" + htmlEsc(scenCondV[i]) + "' placeholder='значение'>";
    b += "</div>";

    b += "<button type='button' onclick='saveScen(" + String(i) + ")'>Сохранить</button></div>";
    b += "</div>";
    server.sendContent(b);
  }
  sendPageEnd();
}

static void handleSet() {
  if (!wifiOpts.length() && !scanBusy) {
    int n = WiFi.scanNetworks();
    String o;
    for (int i = 0; i < n; i++)
      o += "<option value='" + htmlEsc(WiFi.SSID(i)) + "'>" + htmlEsc(WiFi.SSID(i)) +
           " (" + String(WiFi.RSSI(i)) + " dBm)</option>";
    wifiOpts = o;
    WiFi.scanDelete();
  }
  String opts = wifiOpts.length() ? wifiOpts
              : "<option value=''>сканирование сетей... введите SSID вручную</option>";

  String tzopts;
  for (int z = -11; z <= 12; z++) {
    char b[24];
    snprintf(b, sizeof(b), "UTC%+d", z);
    tzopts += "<option value='" + String(z) + "'" +
              (z == tzSaved ? " selected" : "") + ">" + b + "</option>";
  }

  sendPageStart(2);

  String part;
  part.reserve(2048);
  part = R"rawliteral(<div class="card"><h2>&#9881; Сеть и экран</h2><form action="/save" method="POST">
<select name="ssid">)rawliteral" + opts + R"rawliteral(</select>
<input type="text" name="ssid_manual" placeholder="или SSID вручную">
<input type="password" name="pass" placeholder="пароль WiFi (пусто = не менять)">
<div class="drow">
<input type="text" name="lat" value=")rawliteral" + htmlEsc(latSaved) + R"rawliteral(" placeholder="широта">
<input type="text" name="lon" value=")rawliteral" + htmlEsc(lonSaved) + R"rawliteral(" placeholder="долгота">
</div>
<select name="tz">)rawliteral" + tzopts + R"rawliteral(</select>
<input type="number" name="shift" value=")rawliteral" + String(sunShift) + R"rawliteral(" placeholder="Сдвиг заката, мин (+позже, -раньше)">
<div class="row">
  <input type="checkbox" id="auto" name="auto" style="width:auto" value="1")rawliteral" +
         (autoMode ? " checked" : "") + R"rawliteral(>
  <label for="auto"><b>Автояркость:</b> день — полная, закат..+2ч — плавно к 30%, после — 30% до полуночи; в выходные ночь до 11:00</label>
</div>
<label>Яркость (день): <b id="brtv">)rawliteral" + String(brtSaved) + R"rawliteral(</b></label>
<input type="range" name="brt" min="5" max="100" value=")rawliteral" + String(brtSaved) + R"rawliteral("
  oninput="document.getElementById('brtv').innerText=this.value"
  onchange="fetch('/bright?val='+this.value)">
<label>Яркость ночных часов: <b id="nbrv">)rawliteral" + String(nightBr) + R"rawliteral(</b>%</label>
<input type="range" name="nbr" min="1" max="50" value=")rawliteral" + String(nightBr) + R"rawliteral("
  oninput="document.getElementById('nbrv').innerText=this.value"
  onchange="fetch('/nightbr?val='+this.value)">
<small>Так светят ночные часы, ночной режим и ночная пауза автояркости (с 23:00 до 7:00, в выходные до 11:00). Применяется сразу, без перезагрузки.</small>
<button type="button" onclick="saveCard(this)" data-st="sss">Сохранить</button><span class="small" id="sss"></span></form></div>)rawliteral";
  server.sendContent(part);

  part = R"rawliteral(<div class="card"><h2>&#128267; MQTT-брокер</h2><form action="/save" method="POST">
<div class="drow">
<input type="text" name="mqsrv" value=")rawliteral" + htmlEsc(mqttServer) + R"rawliteral(" placeholder="IP брокера">
<input type="text" name="mqport" value=")rawliteral" + String(mqttPort) + R"rawliteral(" placeholder="порт">
</div>
<div class="drow">
<input type="text" name="mquser" value=")rawliteral" + htmlEsc(mqttUser) + R"rawliteral(" placeholder="логин (можно пусто)">
<input type="password" name="mqpass" placeholder="пароль (пусто = не менять)">
</div>
<small>Устройства ESP Easy и анонсы Home Assistant подхватятся автоматически в пустые слоты (помечены *). Для устройств HA топик команды и payload придут из анонса сами; для ESP Easy подставится топик &lt;hostname&gt;/cmd.</small>
<small style="display:block;margin-top:8px">Создание и редактирование плиток — на вкладке <a href="/dev" style="color:var(--acc)">«Плитки»</a>.</small>
<button type="button" onclick="saveCard(this)" data-st="sms">Сохранить</button><span class="small" id="sms"></span></form></div>)rawliteral";
  server.sendContent(part);
  String pn = "<div class='card'><h2>&#128225; ESP-NOW — датчики без брокера</h2>";
  pn += "<p class='small' style='line-height:1.6'>Плата принимает показания с других ESP32 напрямую по радио (ESP-NOW) — роутер, брокер и интернет не нужны. ";
  pn += "Впиши номер узла из прошивки узла в один из слотов; канал узла должен совпадать с каналом роутера. ";
  pn += "Свежими данные считаются 5 минут, после этого правило не сработает, пока узел не передаст снова. ";
  pn += "Слоты ESP-NOW появляются и в списке «Датчик» на вкладке «Правила». Сохранение перезагружает плату.</p>";
  pn += "<form action='/save' method='POST'><input type='hidden' name='espnowForm' value='1'>";
  pn += "<label><input type='checkbox' name='en' value='1' style='width:auto'";
  if (espNowOn) pn += " checked";
  pn += "> Приём ESP-NOW включён</label>";
  for (int i = 0; i < NESP; i++) {
    String p = String(i);
    pn += "<div class='drow'>";
    pn += "<input type='text' name='e" + p + "n' value='" + htmlEsc(espName[i]) + "' placeholder='имя слота " + String(i + 1) + "'>";
    pn += "<input type='number' name='e" + p + "d' min='0' max='255' value='";
    pn += (espNode[i] >= 0) ? String(espNode[i]) : String("");
    pn += "' placeholder='узел 0-255'>";
    pn += "<select name='e" + p + "m'>";
    pn += "<option value='1'";
    if (espMetric[i] == 1) pn += " selected";
    pn += ">температура C</option><option value='2'";
    if (espMetric[i] == 2) pn += " selected";
    pn += ">влажность %</option></select></div>";
    pn += "<div class='small' style='margin:-4px 0 8px'>";
    if (espNowOn && espNode[i] >= 0 && espSeen[i] && (millis() - espMs[i]) <= 300000UL) {
      pn += "сейчас: <b>" + String(espVal[i], 1) + (espMetric[i] == 1 ? " C" : " %") + "</b>, ";
      pn += String((int)((millis() - espMs[i]) / 1000)) + " с назад";
      if (espBatt[i] != 255) pn += ", батарея " + String(espBatt[i]) + "%";
    } else pn += "нет данных";
    pn += "</div>";
  }
  pn += "<button type='button' onclick='saveCard(this)' data-st='ses'>Сохранить</button><span class='small' id='ses'></span></form></div>";
  server.sendContent(pn);
  String pq = "<div class='card'><h2>&#128269; Реле-узлы ESP-NOW (автономные)</h2>";
  pq += "<p class='small' style='line-height:1.6'>Узел с реле питается постоянно и слушает команды платы по радио. ";
  pq += "Если включить термостат — узел решает сам: меряет температуру своим датчиком и включает/выключает реле, ";
  pq += "даже когда роутер, брокер и интернет недоступны. Ручное «Вкл/Выкл» с этой страницы отключает термостат слота до следующего сохранения. ";
  pq += "Слот «ворота» — для платы ворот (прошивка v2): кнопки Открыть/Закрыть/Стоп, вместо «выход» выбираются ворота 1/2, термостат не используется. ";
  pq += "Реле также доступно в «Правилах» как устройство (переменная 200+). Сохранение перезагружает плату.</p>";
  pq += "<form action='/save' method='POST'><input type='hidden' name='rlyForm' value='1'>";
  for (int i = 0; i < NRLY; i++) {
    String p = String(i);
    pq += "<div class='drow'>";
    pq += "<input type='text' name='y" + p + "n' value='" + htmlEsc(rlyName[i]) + "' placeholder='имя реле " + String(i + 1) + "'>";
    pq += "<input type='number' name='y" + p + "d' min='0' max='255' value='";
    pq += (rlyNode[i] >= 0) ? String(rlyNode[i]) : String("");
    pq += "' placeholder='узел 0-255'>";
    pq += "<select name='y" + p + "x'>";
    pq += "<option value='0'";
    if (rlyIdx[i] == 0) pq += " selected";
    pq += ">";
    pq += rlyGate[i] ? String("ворота 1") : String("выход 1");
    pq += "</option><option value='1'";
    if (rlyIdx[i] == 1) pq += " selected";
    pq += ">";
    pq += rlyGate[i] ? String("ворота 2") : String("выход 2");
    pq += "</option></select></div>";
    pq += "<div class='drow'>";
    pq += "<label><input type='checkbox' name='y" + p + "m' value='1' style='width:auto'";
    if (rlyGate[i]) pq += " checked";
    pq += "> слот — ворота (Открыть/Закрыть/Стоп)</label></div>";
    if (!rlyGate[i]) {
    pq += "<div class='drow'>";
    pq += "<label><input type='checkbox' name='y" + p + "c' value='1' style='width:auto'";
    if (rlyThEn[i]) pq += " checked";
    pq += "> термостат на узле</label>";
    pq += "<select name='y" + p + "i'>";
    pq += "<option value='0'";
    if (!rlyThInv[i]) pq += " selected";
    pq += ">нагрев (вкл ниже порога)</option><option value='1'";
    if (rlyThInv[i]) pq += " selected";
    pq += ">охлаждение (вкл выше порога)</option></select>";
    pq += "<input type='number' name='y" + p + "t' step='0.1' value='";
    pq += String(rlyThThr[i], 1);
    pq += "' placeholder='порог C'>";
    pq += "<input type='number' name='y" + p + "g' step='0.1' value='";
    pq += String(rlyThHys[i], 1);
    pq += "' placeholder='гистерезис'></div>";
    }
    pq += "<div class='small' id='rls" + p + "' style='margin:-4px 0 10px'>";
    if (rlyNode[i] >= 0 && rlySeen[i] && (millis() - rlyMs[i]) <= 300000UL) {
      pq += "сейчас: <b>";
      if (rlyGate[i]) pq += gatePosName(i);
      else pq += (rlyState[i] == 1) ? "ВКЛ" : "ВЫКЛ";
      pq += "</b>, " + String((int)((millis() - rlyMs[i]) / 1000)) + " с назад";
      if (rlyBatt[i] != 255) {
        pq += rlyGate[i] ? String(", батарея ") + String(rlyBatt[i] / 10.0f, 1) + " В"
                         : String(", батарея ") + String(rlyBatt[i]) + "%";
      }
    } else pq += (rlyNode[i] >= 0) ? "нет связи" : "не настроено";
    pq += "</div>";
    if (rlyNode[i] >= 0) {
      pq += "<div style='margin:-8px 0 10px'>";
      if (rlyGate[i]) {
        pq += "<button type='button' style='padding:8px 18px' onclick=\"rlyCmdG(" + String(i) + ",'o')\">Открыть</button> ";
        pq += "<button type='button' style='padding:8px 18px' onclick=\"rlyCmdG(" + String(i) + ",'c')\">Закрыть</button> ";
        pq += "<button type='button' style='padding:8px 18px' onclick=\"rlyCmdG(" + String(i) + ",'s')\">Стоп</button></div>";
      } else {
        pq += "<button type='button' style='padding:8px 18px' onclick='rlyCmd(" + String(i) + ",1)'>Вкл</button> ";
        pq += "<button type='button' style='padding:8px 18px' onclick='rlyCmd(" + String(i) + ",0)'>Выкл</button></div>";
      }
    }
  }
  pq += "<button type='button' onclick='saveCard(this)' data-st='srs'>Сохранить</button><span class='small' id='srs'></span></form></div>";
  server.sendContent(pq);


  part = R"rawliteral(</body></html>)rawliteral";

  server.sendContent(part);

  sendPageEnd();
}

static void sdLogRotateIfNeeded() {
  if (!sdOk) return;
  File f = SD.open("/log.txt", FILE_READ);
  if (!f) return;
  size_t sz = f.size();
  f.close();
  if (sz < LOG_MAX_BYTES) return;
  SD.remove("/log_old.txt");
  SD.rename("/log.txt", "/log_old.txt");
}

static void sdLog(const String &msg) {
  if (!sdOk) return;
  sdLogRotateIfNeeded();
  File f = SD.open("/log.txt", FILE_APPEND);
  if (!f) return;
  f.println(String(millis()) + " " + msg);
  f.close();
}

void setup() {
  Serial.begin(115200);

  wxMux = xSemaphoreCreateMutex();

  pinMode(0, INPUT_PULLUP);
  bool wipe = (digitalRead(0) == LOW);

  prefs.begin(CFG_NS, false);
  if (wipe) {
    prefs.clear();
    Serial.println("BOOT нажат: настройки очищены");
  }
  // microSD (TF) on SPI: CS=10, MOSI=11, SCK=12, MISO=13
  sdSPI.begin(12, 13, 11, 10);
  sdOk = SD.begin(10, sdSPI);
  Serial.println(sdOk ? "SD card: OK" : "SD card: not found");
  sdLog(sdOk ? "Boot: SD OK" : "Boot: SD not found");
  String ssidSaved = prefs.getString("ssid", "");
  String passSaved = prefs.getString("pass", "");
  latSaved = prefs.getString("lat", DEF_LAT);
  lonSaved = prefs.getString("lon", DEF_LON);
  tzSaved  = prefs.getInt("tz", DEF_TZ);
  brtSaved = prefs.getInt("brt", DEF_BRT);
  nightBr = prefs.getInt("nbr", NIGHT_BR);
  if (nightBr < 1) nightBr = 1;
  if (nightBr > 50) nightBr = 50;
  autoMode = prefs.getInt("auto", 0) != 0;
  sunShift = prefs.getInt("shift", 0);
  mqttServer = prefs.getString("mqsrv", "");
  mqttPort   = prefs.getInt("mqport", 1883);
  mqttUser   = prefs.getString("mquser", "");
  mqttPass   = prefs.getString("mqpass", "");
  for (int i = 0; i < NDEV; i++) {
    String kl = "d" + String(i) + "l", kt = "d" + String(i) + "t";
    String kc = "d" + String(i) + "c", kp = "d" + String(i) + "p";
    devLabel[i] = prefs.getString(kl.c_str(), "");
    devTopic[i] = prefs.getString(kt.c_str(), "");
    devCmd[i]   = prefs.getString(kc.c_str(), "");
    devPay[i]   = prefs.getString(kp.c_str(), "1|0");
    devShow[i]  = prefs.getInt(("d" + String(i) + "sh").c_str(), 1) != 0;
    devIconIx[i] = prefs.getInt(("d" + String(i) + "ix").c_str(), 0);
    devRoom[i]   = prefs.getInt(("d" + String(i) + "r").c_str(), -1);
    devState[i] = -1;
    devVal[i]   = "";
  }
  for (int i = 0; i < NDEV; i++) {
    devLink[i] = -1;
    String pk = prefs.getString(("D" + String(i)).c_str());
    if (!pk.length()) continue;
    int n = sepCount(pk);
    if (n != 6 && n != 8) continue;
    String f[9];
    splitSep(pk, f, 9);
    devLabel[i] = f[0]; devTopic[i] = f[1]; devCmd[i] = f[2]; devPay[i] = f[3];
    if (!devPay[i].length()) devPay[i] = "1|0";
    devShow[i] = (f[4].toInt() != 0);
    devIconIx[i] = f[5].toInt();
    devRoom[i] = f[6].toInt();
    if (devRoom[i] < -1 || devRoom[i] >= NROOM) devRoom[i] = -1;
    if (devIconIx[i] < 0 || devIconIx[i] >= NIC) devIconIx[i] = 0;
    if (n == 8) {                                   // новый формат: |src|link
      devSrc[i] = f[7].toInt();
      devLink[i] = f[8].toInt();
      if (devSrc[i] < 0 || devSrc[i] > 2 || (devSrc[i] == 1 && (devLink[i] < 0 || devLink[i] >= NESP)) || (devSrc[i] == 2 && (devLink[i] < 0 || devLink[i] >= NRLY))) { devSrc[i] = 0; devLink[i] = -1; }
    }
  }
  for (int i = 0; i < NROOM; i++)
    roomName[i] = prefs.getString(("room" + String(i) + "n").c_str(), "");
  for (int i = 0; i < NSEN; i++) {
    senName[i]  = prefs.getString(("s" + String(i) + "n").c_str(), "");
    senTopic[i] = prefs.getString(("s" + String(i) + "t").c_str(), "");
    senUnit[i]  = prefs.getString(("s" + String(i) + "u").c_str(), "");
    senVal[i]   = "";
  }
  for (int i = 0; i < NSCEN; i++) {
    scenName[i]  = prefs.getString(("sc" + String(i) + "n").c_str(), "");
    scenCmds[i]  = prefs.getString(("sc" + String(i) + "c").c_str(), "");
    scenOff[i]   = prefs.getString(("sc" + String(i) + "o").c_str(), "");
    scenStart[i] = prefs.getString(("sc" + String(i) + "s").c_str(), "");
    scenStop[i]  = prefs.getString(("sc" + String(i) + "e").c_str(), "");
    scenDur[i]   = prefs.getInt(("sc" + String(i) + "d").c_str(), 0);
    scenWday[i]  = prefs.getInt(("sc" + String(i) + "w").c_str(), 0);
    scenCondT[i] = prefs.getString(("sc" + String(i) + "ct").c_str(), "");
    scenCondV[i] = prefs.getString(("sc" + String(i) + "cv").c_str(), "");
    scenCondCmp[i] = prefs.getInt(("sc" + String(i) + "cc").c_str(), 0);
    scenIconIx[i]  = prefs.getInt(("sc" + String(i) + "ix").c_str(), 0);
    scenEnabled[i] = prefs.getInt(("sc" + String(i) + "en").c_str(), 1) != 0;
    scenOnDay[i] = -1;
    scenOffDay[i] = -1;
    scenCondActive[i] = false;
  }
  for (int i = 0; i < NSCEN; i++) {
    String pk = prefs.getString(("SC" + String(i)).c_str());
    if (pk.length() && sepCount(pk) == 11) {
      String f[12];
      splitSep(pk, f, 12);
      scenName[i] = f[0]; scenCmds[i] = f[1]; scenOff[i] = f[2];
      scenStart[i] = f[3]; scenStop[i] = f[4];
      scenDur[i] = f[5].toInt(); if (scenDur[i] < 0) scenDur[i] = 0;
      scenWday[i] = f[6].toInt(); if (scenWday[i] < 0) scenWday[i] = 0;
      scenCondT[i] = f[7]; scenCondV[i] = f[8];
      scenCondCmp[i] = f[9].toInt(); if (scenCondCmp[i] < 0 || scenCondCmp[i] > 2) scenCondCmp[i] = 0;
      scenIconIx[i] = f[10].toInt(); if (scenIconIx[i] < 0 || scenIconIx[i] >= NIC) scenIconIx[i] = 0;
      scenEnabled[i] = (f[11].toInt() != 0);
    }
  }
  for (int i = 0; i < NDEV; i++) {
    tmrAct[i] = 0; tmrMin[i] = 0; tmrCondT[i] = ""; tmrCondV[i] = ""; tmrCondCmp[i] = 0;
    tmrCondOk[i] = false; tmrOn[i] = false; tmrAt[i] = 0;
    String pk = prefs.getString(("T" + String(i)).c_str());
    if (!pk.length() || sepCount(pk) != 6) continue;
    String f[7];
    splitSep(pk, f, 7);
    tmrAct[i] = f[0].toInt() ? 1 : 0;
    tmrMin[i] = f[1].toInt(); if (tmrMin[i] < 0 || tmrMin[i] > 1440) tmrMin[i] = 0;
    tmrCondT[i] = f[2]; tmrCondV[i] = f[3];
    tmrCondCmp[i] = f[4].toInt(); if (tmrCondCmp[i] < 0 || tmrCondCmp[i] > 2) tmrCondCmp[i] = 0;
    if (!tmrCondT[i].length() || !tmrCondV[i].length()) { tmrCondT[i] = ""; tmrCondV[i] = ""; }
    tmrOn[i] = (f[5].toInt() != 0);
    tmrAt[i] = f[6].toInt();
    if (tmrOn[i] && tmrAt[i] <= 0) tmrOn[i] = false;
  }
  for (int i = 0; i < NRULE; i++) {
    String p = "r" + String(i);
    ruleEn[i]    = prefs.getInt((p + "en").c_str(), 0) != 0;
    ruleSen[i]   = prefs.getInt((p + "s").c_str(), 0);
    ruleDir[i]   = prefs.getInt((p + "d").c_str(), 0);
    ruleThr[i]   = prefs.getFloat((p + "t").c_str(), 0.0f);
    ruleHys[i]   = prefs.getFloat((p + "h").c_str(), 0.5f);
    ruleAct[i]   = prefs.getInt((p + "a").c_str(), -1);
    ruleActOn[i] = prefs.getInt((p + "o").c_str(), 1);
    ruleState[i] = -1;
  }
  for (int i = 0; i < NRULE; i++) {
    String pk = prefs.getString(("R" + String(i)).c_str());
    if (pk.length() && sepCount(pk) == 6) {
      String f[7];
      splitSep(pk, f, 7);
      ruleEn[i] = (f[0].toInt() != 0);
      ruleSen[i] = f[1].toInt();
      ruleDir[i] = f[2].toInt();
      ruleThr[i] = f[3].toFloat();
      ruleHys[i] = f[4].toFloat();
      ruleAct[i] = f[5].toInt();
      ruleActOn[i] = f[6].toInt();
    }
  }
  for (int i = 0; i < NESP; i++) {
    String p = "e" + String(i);
    espName[i]   = prefs.getString((p + "n").c_str(), "");
    espNode[i]   = prefs.getInt((p + "d").c_str(), -1);
    espMetric[i] = prefs.getInt((p + "m").c_str(), 1);
    if (espNode[i] < -1 || espNode[i] > 255) espNode[i] = -1;
    if (espMetric[i] != 2) espMetric[i] = 1;
    espVal[i] = 0.0f;
    espSeen[i] = false;
    espBatt[i] = 255;
    espMs[i] = 0;
  }
  for (int i = 0; i < NESP; i++) {
    String pk = prefs.getString(("E" + String(i)).c_str());
    if (pk.length() && sepCount(pk) == 2) {
      String f[3];
      splitSep(pk, f, 3);
      espName[i] = f[0];
      espNode[i] = f[1].toInt();
      espMetric[i] = f[2].toInt();
      if (espNode[i] < -1 || espNode[i] > 255) espNode[i] = -1;
      if (espMetric[i] != 2) espMetric[i] = 1;
    }
  }
  espNowOn = prefs.getInt("enow", 0) != 0;
  for (int i = 0; i < NRLY; i++) {
    String p = "y" + String(i);
    rlyName[i]  = prefs.getString((p + "n").c_str(), "");
    rlyNode[i]  = prefs.getInt((p + "d").c_str(), -1);
    rlyIdx[i]   = prefs.getInt((p + "x").c_str(), 0);
    rlyThEn[i]  = prefs.getInt((p + "c").c_str(), 0) != 0;
    rlyThInv[i] = prefs.getInt((p + "i").c_str(), 0) != 0;
    rlyThThr[i] = prefs.getFloat((p + "t").c_str(), 10.0f);
    rlyThHys[i] = prefs.getFloat((p + "g").c_str(), 0.5f);
    if (rlyNode[i] < -1 || rlyNode[i] > 255) rlyNode[i] = -1;
    if (rlyIdx[i] != 1) rlyIdx[i] = 0;
    rlyState[i] = -1;
    rlyBatt[i] = 255;
    rlySeen[i] = false;
    rlyMs[i] = 0;
    rlyPos[i] = 3;
    rlyMov[i] = 0;
    rlyDir[i] = 0;
    rlyGate[i] = false;
  }
  for (int i = 0; i < NRLY; i++) {
    String pk = prefs.getString(("Y" + String(i)).c_str());
    if (pk.length() && (sepCount(pk) == 6 || sepCount(pk) == 7)) {
      String f[8];
      splitSep(pk, f, 8);
      rlyName[i] = f[0];
      rlyNode[i] = f[1].toInt();
      rlyIdx[i] = f[2].toInt();
      rlyThEn[i] = (f[3].toInt() != 0);
      rlyThInv[i] = (f[4].toInt() == 1);
      rlyThThr[i] = f[5].toFloat();
      rlyThHys[i] = f[6].toFloat();
      rlyGate[i] = (sepCount(pk) == 7) && (f[7].toInt() == 1);
      if (rlyThHys[i] <= 0.0f) rlyThHys[i] = 0.5f;
      if (rlyNode[i] < -1 || rlyNode[i] > 255) rlyNode[i] = -1;
      if (rlyIdx[i] != 1) rlyIdx[i] = 0;
    }
  }
  // миграция на компактный формат (v29): данные уже в RAM; старые ключи удаляем
  // только после успешной записи; если места не хватило — освобождаем и повторяем
  {
    int migOk = 0, migTotal = NDEV + NESP + NRLY + NSCEN + NRULE;
    for (int i = 0; i < NDEV; i++) {
      String k = "D" + String(i), p = "d" + String(i);
      if (prefs.getString(k.c_str()).length()) {
        prefs.remove((p + "l").c_str());
        prefs.remove((p + "t").c_str());
        prefs.remove((p + "c").c_str());
        prefs.remove((p + "p").c_str());
        prefs.remove((p + "sh").c_str());
        prefs.remove((p + "ix").c_str());
        prefs.remove((p + "r").c_str());
        migOk++; continue;
      }
      if (devPackWrite(i)) {
        prefs.remove((p + "l").c_str());
        prefs.remove((p + "t").c_str());
        prefs.remove((p + "c").c_str());
        prefs.remove((p + "p").c_str());
        prefs.remove((p + "sh").c_str());
        prefs.remove((p + "ix").c_str());
        prefs.remove((p + "r").c_str());
        migOk++; continue;
      }
      prefs.remove((p + "l").c_str());
        prefs.remove((p + "t").c_str());
        prefs.remove((p + "c").c_str());
        prefs.remove((p + "p").c_str());
        prefs.remove((p + "sh").c_str());
        prefs.remove((p + "ix").c_str());
        prefs.remove((p + "r").c_str());
      if (devPackWrite(i)) migOk++;
      else Serial.printf("MIG: dev %d pack fail\n", i);
    }
    for (int i = 0; i < NESP; i++) {
      String k = "E" + String(i), p = "e" + String(i);
      if (prefs.getString(k.c_str()).length()) {
        prefs.remove((p + "n").c_str());
        prefs.remove((p + "d").c_str());
        prefs.remove((p + "m").c_str());
        migOk++; continue;
      }
      if (espPackWrite(i)) {
        prefs.remove((p + "n").c_str());
        prefs.remove((p + "d").c_str());
        prefs.remove((p + "m").c_str());
        migOk++; continue;
      }
      prefs.remove((p + "n").c_str());
        prefs.remove((p + "d").c_str());
        prefs.remove((p + "m").c_str());
      if (espPackWrite(i)) migOk++;
      else Serial.printf("MIG: esp %d pack fail\n", i);
    }
    for (int i = 0; i < NRLY; i++) {
      String k = "Y" + String(i), p = "y" + String(i);
      if (prefs.getString(k.c_str()).length()) {
        prefs.remove((p + "n").c_str());
        prefs.remove((p + "d").c_str());
        prefs.remove((p + "x").c_str());
        prefs.remove((p + "c").c_str());
        prefs.remove((p + "i").c_str());
        prefs.remove((p + "t").c_str());
        prefs.remove((p + "g").c_str());
        migOk++; continue;
      }
      if (rlyPackWrite(i)) {
        prefs.remove((p + "n").c_str());
        prefs.remove((p + "d").c_str());
        prefs.remove((p + "x").c_str());
        prefs.remove((p + "c").c_str());
        prefs.remove((p + "i").c_str());
        prefs.remove((p + "t").c_str());
        prefs.remove((p + "g").c_str());
        migOk++; continue;
      }
      prefs.remove((p + "n").c_str());
        prefs.remove((p + "d").c_str());
        prefs.remove((p + "x").c_str());
        prefs.remove((p + "c").c_str());
        prefs.remove((p + "i").c_str());
        prefs.remove((p + "t").c_str());
        prefs.remove((p + "g").c_str());
      if (rlyPackWrite(i)) migOk++;
      else Serial.printf("MIG: rly %d pack fail\n", i);
    }
    for (int i = 0; i < NSCEN; i++) {
      String k = "SC" + String(i), p = "sc" + String(i);
      if (prefs.getString(k.c_str()).length()) {
        prefs.remove((p + "n").c_str());
        prefs.remove((p + "c").c_str());
        prefs.remove((p + "o").c_str());
        prefs.remove((p + "s").c_str());
        prefs.remove((p + "e").c_str());
        prefs.remove((p + "d").c_str());
        prefs.remove((p + "w").c_str());
        prefs.remove((p + "ct").c_str());
        prefs.remove((p + "cv").c_str());
        prefs.remove((p + "cc").c_str());
        prefs.remove((p + "ix").c_str());
        prefs.remove((p + "en").c_str());
        migOk++; continue;
      }
      if (scenPackWrite(i)) {
        prefs.remove((p + "n").c_str());
        prefs.remove((p + "c").c_str());
        prefs.remove((p + "o").c_str());
        prefs.remove((p + "s").c_str());
        prefs.remove((p + "e").c_str());
        prefs.remove((p + "d").c_str());
        prefs.remove((p + "w").c_str());
        prefs.remove((p + "ct").c_str());
        prefs.remove((p + "cv").c_str());
        prefs.remove((p + "cc").c_str());
        prefs.remove((p + "ix").c_str());
        prefs.remove((p + "en").c_str());
        migOk++; continue;
      }
      prefs.remove((p + "n").c_str());
        prefs.remove((p + "c").c_str());
        prefs.remove((p + "o").c_str());
        prefs.remove((p + "s").c_str());
        prefs.remove((p + "e").c_str());
        prefs.remove((p + "d").c_str());
        prefs.remove((p + "w").c_str());
        prefs.remove((p + "ct").c_str());
        prefs.remove((p + "cv").c_str());
        prefs.remove((p + "cc").c_str());
        prefs.remove((p + "ix").c_str());
        prefs.remove((p + "en").c_str());
      if (scenPackWrite(i)) migOk++;
      else Serial.printf("MIG: scen %d pack fail\n", i);
    }
    for (int i = 0; i < NRULE; i++) {
      String k = "R" + String(i), p = "r" + String(i);
      if (prefs.getString(k.c_str()).length()) {
        prefs.remove((p + "en").c_str());
        prefs.remove((p + "s").c_str());
        prefs.remove((p + "d").c_str());
        prefs.remove((p + "t").c_str());
        prefs.remove((p + "h").c_str());
        prefs.remove((p + "a").c_str());
        prefs.remove((p + "o").c_str());
        migOk++; continue;
      }
      if (rulePackWrite(i)) {
        prefs.remove((p + "en").c_str());
        prefs.remove((p + "s").c_str());
        prefs.remove((p + "d").c_str());
        prefs.remove((p + "t").c_str());
        prefs.remove((p + "h").c_str());
        prefs.remove((p + "a").c_str());
        prefs.remove((p + "o").c_str());
        migOk++; continue;
      }
      prefs.remove((p + "en").c_str());
        prefs.remove((p + "s").c_str());
        prefs.remove((p + "d").c_str());
        prefs.remove((p + "t").c_str());
        prefs.remove((p + "h").c_str());
        prefs.remove((p + "a").c_str());
        prefs.remove((p + "o").c_str());
      if (rulePackWrite(i)) migOk++;
      else Serial.printf("MIG: rule %d pack fail\n", i);
    }
    Serial.printf("MIG: packed %d/%d slots\n", migOk, migTotal);
  }
  // одноразовая починка (v30): старый баг сохранения (hasArg вместо arg=="1")
  // включил «термостат» во всех слотах реле. Снимаем и разом рассылаем узлам при старте.
  if (prefs.getInt("rfix", 0) == 0) {
    for (int i = 0; i < NRLY; i++) {
      rlyThEn[i] = false;
      if (!rlyPackWrite(i)) Serial.printf("REPAIR: rly %d pack fail\n", i);
    }
    prefs.putInt("rfix", 1);
    Serial.printf("REPAIR: thermostat flags cleared\n");
  }
  prefs.end();
  apply_tz();

  smartdisplay_init();
  lv_tick_set_cb(lv_tick_cb);
  applyBrightness();
  build_ui();

  ssidCur = ssidSaved;
  passCur = passSaved;
  WiFi.mode(WIFI_AP_STA);
  WiFi.softAP(AP_NAME, AP_PASS, 6);   // канал закреплён = каналу узлов: ESP-NOW и панель живут без роутера
  bool connected = false;
  if (ssidSaved.length()) {
    WiFi.begin(ssidSaved.c_str(), passSaved.c_str());
    Serial.print("Connecting to ");
    Serial.println(ssidSaved);
    for (int i = 0; i < 40 && !connected; i++) {
      delay(500);
      connected = (WiFi.status() == WL_CONNECTED);
      Serial.print('.');
    }
    Serial.println();
  }
  if (connected) {
    setupMode = false;
    String ip = WiFi.localIP().toString();
    Serial.print("IP: "); Serial.println(ip);
    char tzbuf[16];
    build_tz_string(tzbuf, sizeof(tzbuf));
    configTzTime(tzbuf, "pool.ntp.org", "time.nist.gov");
  } else {
    setupMode = true;
    Serial.println("SETUP MODE: AP " AP_NAME ", pass " AP_PASS ", http://192.168.4.1");
  }

  if (mqttServer.length()) {
    mqtt.setServer(mqttServer.c_str(), mqttPort);
    mqtt.setCallback(mqttCallback);
    mqtt.setBufferSize(2048);
  }

  espNowInit();
  if (espNowReady)                            // синхронизировать конфиг термостатов с узлами
    for (int i = 0; i < NRLY; i++)
      if (rlyNode[i] >= 0)
        nowSendCfg(rlyNode[i], rlyIdx[i], rlyThEn[i], rlyThInv[i], rlyThThr[i], rlyThHys[i]);
  xTaskCreatePinnedToCore(weatherTask, "wx", 16384, nullptr, 1, nullptr, 0);

  server.on("/", handleStatus);
  server.on("/set", handleSet);
  server.on("/save", handleSave);
  server.on("/bright", handleBright);
  server.on("/nightbr", handleNightBr);
  server.on("/noct", handleNoct);
  server.on("/cmd", handleCmd);
  server.on("/jstatus", handleJstatus);
  server.on("/scen", handleScen);
  server.on("/saveScen", handleSaveScen);
  server.on("/runScen", handleRunScen);
  server.on("/scenEn", handleScenEn);
  server.on("/dev", handleDev);
  server.on("/saveDev", handleSaveDev);
  server.on("/devShow", handleDevShow);
  server.on("/clearDev", handleClearDev);
  server.on("/tmr", handleTmr);
  server.on("/tmrSet", handleTmrSet);
  server.on("/saveSen", handleSaveSen);
server.on("/saveRooms", handleSaveRooms);
  server.on("/wifiReconnect", handleWifiReconnect);
  server.on("/upd", handleUpd);
  server.on("/rules", handleRules);
  server.on("/saveRules", handleSaveRules);
  server.on("/rlySet", handleRlySet);
  server.on("/update", HTTP_POST, handleUpdateDone, handleUpdateUpload);
  server.on("/sd", handleSD);
  server.on("/sdlog", handleSdLog);
  server.on("/sdbak", handleSdBak);
  server.on("/sdrest", handleSdRest);
  server.on("/sdlist", handleSdList);
  server.on("/sddl", handleSdDl);
  server.on("/sdrm", handleSdRm);
  server.on("/sdrmall", handleSdRmAll);
  server.on("/sdfw", handleSdFw);
  server.begin();
  lv_timer_create(ui_cb, 1000, nullptr);
  lv_timer_create(icon_cb, 300, nullptr);
  lv_timer_create(net_cb, 250, nullptr);
  lv_timer_create(ruleTick, 15000, nullptr);
}

void loop() {
  static unsigned long bootWas = 0;
  if (autoBakPending && millis() - autoBakAt >= AUTO_BAK_DELAY_MS) {
    autoBakPending = false;
    if (sdOk && backupNvsToSD()) sdLog("Auto backup: settings saved");
  }
  if (digitalRead(0) == LOW) {
    if (millis() - bootWas > 500) {
      bootWas = millis();
      nightShowUntil = millis() + 60000UL;
      Serial.println("BOOT btn: normal UI for 60s");
    }
  }

  lv_timer_handler();
  devSyncTick();
  server.handleClient();

  if (WiFi.status() == WL_CONNECTED) {
    static bool ntpStarted = false;
    if (setupMode) {
      setupMode = false;
      Serial.println("SETUP MODE off: Wi-Fi connected");
    }
    if (!ntpStarted) {
      ntpStarted = true;
      char tzbuf[16];
      build_tz_string(tzbuf, sizeof(tzbuf));
      configTzTime(tzbuf, "pool.ntp.org", "time.nist.gov");
    }
    wifiWasConnected = true;
    lastWifiRetryMs = 0;
    if (!scanBusy && millis() - lastScanMs > 60000UL) {
      lastScanMs = millis();
      scanBusy = true;
      WiFi.scanNetworks(true);
    }
    int n = WiFi.scanComplete();
    if (scanBusy && n >= 0) {
      String o;
      o.reserve(n * 80);
      for (int i = 0; i < n; i++)
        o += "<option value='" + htmlEsc(WiFi.SSID(i)) + "'>" + htmlEsc(WiFi.SSID(i)) +
             " (" + String(WiFi.RSSI(i)) + " dBm)</option>";
      wifiOpts = o;
      WiFi.scanDelete();
      scanBusy = false;
    }
    if (mqttServer.length()) {
      mqttConnect();
      mqtt.loop();
    }
  } else if (wifiWasConnected && !setupMode) {
    if (lastWifiRetryMs == 0) lastWifiRetryMs = millis();
    if (millis() - lastWifiRetryMs > 30000UL) {
      lastWifiRetryMs = millis();
      Serial.println("WiFi lost, reconnecting...");
      WiFi.disconnect(false);
      WiFi.begin(ssidCur.c_str(), passCur.c_str());
    }
  }

  static unsigned long lastScenMs = 0;
  if (millis() - lastScenMs > 15000UL) {
    lastScenMs = millis();
    scenTick();
  }

  static unsigned long lastTmrMs = 0;
  if (millis() - lastTmrMs > 1000UL) {
    lastTmrMs = millis();
    tmrTick();
  }

  if (millis() - lastBrightMs > 30000UL) {
    lastBrightMs = millis();
    static int curB = -1;
    int tb = targetBrightness();
    if (tb != curB) {
      curB = tb;
      smartdisplay_lcd_set_backlight(tb / 100.0f);
      Serial.printf("Brightness -> %d%%\n", tb);
    }
  }
  delay(5);
}