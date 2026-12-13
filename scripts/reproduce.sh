#!/usr/bin/env bash
set -euo pipefail

PATCH="${1:-patches/S5_ans_local_tight.patch}"
IMG="${2:-}"
COMMIT="00f73b0d59f82622dfe21cc8937e132bc0165cba"
WORKDIR="$(pwd)/repro_work"

if [ -z "$IMG" ] || [ ! -f "$IMG" ]; then
  echo "Usage: $0 <patch_file> <input_image.png>"
  exit 1
fi

PATCH_ABS="$(cd "$(dirname "$PATCH")" && pwd)/$(basename "$PATCH")"
IMG_ABS="$(cd "$(dirname "$IMG")" && pwd)/$(basename "$IMG")"
mkdir -p "$WORKDIR"

if [ ! -d "$WORKDIR/libjxl-base/.git" ]; then
  git clone --filter=blob:none https://github.com/libjxl/libjxl.git "$WORKDIR/libjxl-base"
  git -C "$WORKDIR/libjxl-base" checkout "$COMMIT"
  git -C "$WORKDIR/libjxl-base" submodule update --init --recursive --depth 1 \
    third_party/highway third_party/brotli third_party/lcms third_party/skcms third_party/libpng third_party/zlib
fi

rm -rf "$WORKDIR/libjxl-patch"
cp -a "$WORKDIR/libjxl-base" "$WORKDIR/libjxl-patch"
git -C "$WORKDIR/libjxl-patch" apply "$PATCH_ABS"

CMAKE_FLAGS=(
  -G Ninja
  -DCMAKE_BUILD_TYPE=Release
  -DBUILD_TESTING=OFF
  -DJPEGXL_ENABLE_BENCHMARK=OFF
  -DJPEGXL_ENABLE_EXAMPLES=OFF
  -DJPEGXL_ENABLE_MANPAGES=OFF
  -DJPEGXL_ENABLE_JNI=OFF
  -DJPEGXL_ENABLE_SJPEG=OFF
  -DJPEGXL_ENABLE_OPENEXR=OFF
  -DJPEGXL_ENABLE_TOOLS=ON
)

NPROC="$(nproc 2>/dev/null || sysctl -n hw.ncpu)"
cmake -S "$WORKDIR/libjxl-base" -B "$WORKDIR/build-base" "${CMAKE_FLAGS[@]}" >/dev/null
cmake --build "$WORKDIR/build-base" --target djxl cjxl -j"$NPROC"
cmake -S "$WORKDIR/libjxl-patch" -B "$WORKDIR/build-patch" "${CMAKE_FLAGS[@]}" >/dev/null
cmake --build "$WORKDIR/build-patch" --target djxl cjxl -j"$NPROC"

"$WORKDIR/build-base/tools/cjxl" -e 7 -d 0 "$IMG_ABS" "$WORKDIR/lossless.jxl" --quiet
"$WORKDIR/build-base/tools/cjxl" -e 7 -d 1.0 "$IMG_ABS" "$WORKDIR/lossy.jxl" --quiet

python3 - "$WORKDIR" << 'PY'
import hashlib, statistics, subprocess, sys, time
from pathlib import Path

w = Path(sys.argv[1])
base = w / "build-base/tools/djxl"
patch = w / "build-patch/tools/djxl"

def sha(p):
    h = hashlib.sha256()
    with open(p, "rb") as f:
        for c in iter(lambda: f.read(1 << 20), b""): h.update(c)
    return h.hexdigest()

def run(binp, jxl, out, threads):
    t = time.perf_counter()
    subprocess.run([str(binp), str(jxl), str(out), f"--num_threads={threads}", "--quiet"], check=True)
    return time.perf_counter() - t

for name in ("lossless", "lossy"):
    jxl = w / f"{name}.jxl"
    run(base, jxl, w / "b.ppm", 0)
    run(patch, jxl, w / "p.ppm", 0)
    assert sha(w / "b.ppm") == sha(w / "p.ppm"), f"SHA mismatch on {name}!"
    for threads in (0, 8):
        bt, pt = [], []
        for i in range(9):
            order = [(base, bt), (patch, pt)] if i % 2 == 0 else [(patch, pt), (base, bt)]
            for b, acc in order: acc.append(run(b, jxl, w / "b.ppm", threads))
        mb, mp = statistics.median(bt), statistics.median(pt)
        print(f"{name:8s} threads={threads}: base={mb:.4f}s patch={mp:.4f}s gain={(mb-mp)/mb:+.2%} (SHA256 OK)")
PY
