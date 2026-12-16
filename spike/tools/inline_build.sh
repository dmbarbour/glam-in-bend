#!/bin/sh
# Builds a Bend program natively as `bend` builds it (OUT), and from its
# emitted C with every compiled Bend function forced inline (OUT_ai).
# Given training runs, each one argument string, also profile-guided
# builds of both (OUT_pgo, OUT_ai_pgo), clang choosing what to inline
# from the profile. With GCC_BUILDS=1, where GCC 16 is installed
# (scripts/gcc-setup.sh, or $GCC), also both C files by GCC (OUT_gcc,
# OUT_ai_gcc), a second compiler for reference; Bend's C is written for
# clang, so GCC's code is slower. Bend leaves inlining to clang's
# heuristics, which a small change elsewhere can flip
# (docs/BendIssues.md, "Inlining left to the C compiler"); the other
# builds measure the work itself.
#
# With NEXT_FILL=1, the emitted C takes Bend #1928's change, the one line
# of it (docs/BendIssues.md, "Array creation fills word by word"): the
# runtime's fill of a new array bounded by `i != w`, w its length worked
# out first, which clang vectorizes. The release after 2.0.39 carries it,
# so these builds are a look at that release for what depends on making
# arrays; the change is checked to apply.
#
# The C is emitted once and compiled as `bend` compiles it, its flags
# captured from the installed Bend (scripts/bend-cc.sh; for 2.0.39,
# clang -std=c11 -O3 ... -lpthread -lm, which `bend -o` runs on its C in a
# temporary directory whose name the binary keeps, so that two of its
# builds of one program differ by a few hundred instructions); the builds
# that do not depend on each other compile side by side
# (heap-strategies.measure.builds).
#
#   [GCC_BUILDS=1] spike/tools/inline_build.sh PROGRAM.bend OUT ["TRAIN ARGS" ...]
#   e.g. spike/tools/inline_build.sh spike/kernel_main.bend /tmp/k/kernel "14" "14 fma" "14 lvl"
set -eu
# no update check: Bend's notice of a newer release would print beside
# what this reads, as scripts/check.sh has it
export BEND_NO_TELEMETRY=1
[ $# -ge 2 ] || { echo "usage: $0 PROGRAM.bend OUT [\"TRAIN ARGS\" ...]" >&2; exit 2; }
SRC=$1
mkdir -p "$(dirname "$2")"
OUT=$(cd "$(dirname "$2")" && pwd)/$(basename "$2")
shift 2
DIR=$(cd "$(dirname "$SRC")" && pwd); NAME=$(basename "$SRC")
ROOT=$(cd "$(dirname "$0")/../.." && pwd)
FLAGS=$("$ROOT/scripts/bend-cc.sh" "$OUT.cc")
PRE=$(echo "$FLAGS" | sed -n 1p)
POST=$(echo "$FLAGS" | sed -n 2p)
(cd "$DIR" && bend "$NAME" -o "$OUT.c" >/dev/null)
if [ "${NEXT_FILL:-0}" = 1 ]; then
  python3 -I -c '
import sys
p = sys.argv[1]
s = open(p).read()
old = "  for (u64 i = 0; i < (1ull << c); i += 1) {\n    blk_write(H, arr, l, (u32)i,"
new = "  for (u64 i = 0, w = 1ull << c; i != w; i += 1) {\n    blk_write(H, arr, l, (u32)i,"
if s.count(old) != 1:
    sys.exit("NEXT_FILL: the fill loop is not as 2.0.39 emits it")
open(p, "w").write(s.replace(old, new))
' "$OUT.c" || exit 1
fi
python3 -I -c '
import re, sys
s = open(sys.argv[1]).read()
open(sys.argv[2], "w").write(re.sub(r"^INLINE Term (spin_\w+)\(", r"static inline __attribute__((always_inline)) Term \1(", s, flags=re.M))
' "$OUT.c" "${OUT}_ai.c"
CC="clang $PRE"
# compile the jobs given as "SOURCE TARGET [FLAGS]" side by side, failing
# if any fails
together() {
  pids=""
  for job in "$@"; do
    # shellcheck disable=SC2086
    set -- $job
    src=$1; dst=$2; shift 2
    # shellcheck disable=SC2086
    $CC "$@" "$src" -o "$dst" $POST 2>/dev/null &
    pids="$pids $!"
  done
  ok=0
  for p in $pids; do wait "$p" || ok=1; done
  return $ok
}
GEN=""
[ $# -gt 0 ] && GEN="$OUT.c ${OUT}_gen -fprofile-instr-generate"
# the forced-inline build, by far the longest (about 17 min at 2.0.41),
# started first and left to run beside the rest, so that the training and
# the profile-guided builds overlap it rather than wait for it
# (iter-speed.counts)
# shellcheck disable=SC2086
$CC "${OUT}_ai.c" -o "${OUT}_ai" $POST 2>/dev/null &
ai_pid=$!
# shellcheck disable=SC2086
together "$OUT.c $OUT" ${GEN:+"$GEN"}
GCC=${GCC:-/opt/gcc-16.2.0/bin/gcc}
if [ "${GCC_BUILDS:-0}" = 1 ] && [ ! -x "$GCC" ]; then
  echo "inline_build: GCC_BUILDS=1 but no $GCC: scripts/gcc-setup.sh builds it, or set GCC" >&2
fi
if [ "${GCC_BUILDS:-0}" = 1 ] && [ -x "$GCC" ]; then
  "$GCC" -std=c11 -O3 "$OUT.c" -o "${OUT}_gcc" -lpthread -lm 2>/dev/null &
  g1=$!
  "$GCC" -std=c11 -O3 "${OUT}_ai.c" -o "${OUT}_ai_gcc" -lpthread -lm 2>/dev/null &
  g2=$!
  wait "$g1"; wait "$g2"
fi
if [ $# -eq 0 ]; then
  wait "$ai_pid"
  exit $?
fi
V=$(clang --version | sed -n 's/.*clang version \([0-9]*\).*/\1/p' | head -n 1)
for train in "$@"; do
  # shellcheck disable=SC2086
  LLVM_PROFILE_FILE="${OUT}_%p.profraw" "${OUT}_gen" $train >/dev/null
done
"llvm-profdata-$V" merge -o "$OUT.profdata" "${OUT}"_*.profraw
pgo_ok=0
together "$OUT.c ${OUT}_pgo -fprofile-instr-use=$OUT.profdata" "${OUT}_ai.c ${OUT}_ai_pgo -fprofile-instr-use=$OUT.profdata" || pgo_ok=1
wait "$ai_pid" || pgo_ok=1
exit $pgo_ok
