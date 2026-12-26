Import("env")
import os, shutil, re

def copy_firmware(source, target, env):
    main_cpp = os.path.join("src", "main.cpp")
    with open(main_cpp, "r", encoding="utf-8") as f:
        text = f.read()
    m = re.search(r'#define\s+FW_VER\s+"([^"]+)"', text)
    ver = m.group(1) if m else "unknown"

    # firmware.bin path
    build_dir = env.subst("$BUILD_DIR")
    src = os.path.join(build_dir, "firmware.bin")
    if not os.path.exists(src):
        print("firmware.bin not found:", src)
        return

    dst_dir = os.path.join("..", "firmware", "display", "v" + ver)
    os.makedirs(dst_dir, exist_ok=True)
    dst = os.path.join(dst_dir, "firmware_v" + ver + ".bin")
    shutil.copy2(src, dst)

    if os.path.exists("CHANGELOG.md"):
        shutil.copy2("CHANGELOG.md", os.path.join(dst_dir, "CHANGELOG.md"))

    print("Copied firmware to", os.path.abspath(dst))

env.AddPostAction("buildprog", copy_firmware)
