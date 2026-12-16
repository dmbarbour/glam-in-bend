#!/bin/sh
# The kernel's instructions on its standard workloads (succ, fma and lvl,
# lvl and succ on demand too) at k, in the four builds of
# spike/tools/inline_build.sh: as bend builds it, every function forced
# inline, and both profile-guided, trained at k 14. Each run is counted
# by scripts/count.sh under scripts/capped.sh and recorded in the analysis
# store (scripts/results.py) under one run; with BASE, an earlier run of
# this tool, each count is printed beside that run's. With EV=1, the
# erasure modes too (spike/kernel_main.bend's ev and evlazy: succ, fma and lvl
# eagerly, succ and lvl on demand), recorded as workloads `succ.ev` and
# so on, demand's lazy; the profile-guided builds are trained without
# them. BUILDS names the builds to count, all four by default; without a
# profile-guided one, nothing is trained (spike/tools/spot.sh, the default
# and forced-inline builds alone, for development).
#
#   [BASE=RUN] [EV=1] [BUILDS="default ai"] spike/tools/count_builds.sh OUT [K [NOTE]]
#
# OUT holds the builds.
set -eu
# no update check: Bend's notice of a newer release would print beside
# what this reads, as scripts/check.sh has it
export BEND_NO_TELEMETRY=1
[ $# -ge 1 ] || { echo "usage: $0 OUT [K [NOTE]]" >&2; exit 2; }
ROOT=$(cd "$(dirname "$0")/../.." && pwd)
mkdir -p "$1"
OUT=$(cd "$1" && pwd)
K=${2:-18}
NOTE=${3:-}
R="python3 -I $ROOT/scripts/results.py"
BUILDS=${BUILDS:-default ai pgo ai_pgo}
# A run kept by its inputs (iter-speed.counts), as the gate keeps a pass
# (scripts/kept.py): the kernel's sources, spike/kernel_main.bend and
# every file it imports, by their contents; Bend; clang; the scripts that
# build and count; the CPU; and the run's parameters. Where a run of the
# same key is in the store, whole, its counts are reused, nothing built,
# so that a merge leaving the kernel alone costs nothing here and main's
# side is counted once; FRESH=1 counts anew. A count includes a term from
# the binary's path (a few hundred instructions), well under a part in a
# million of a workload.
BLIST=$(echo "$BUILDS" | sed 's/\([a-z_]*\)/"\1"/g; s/ /, /g')
INKEY=$(cd "$ROOT" && python3 -I -c '
import hashlib, subprocess, sys
sys.path.insert(0, "scripts")
import kept
h = hashlib.sha256(kept.key("spike/kernel_main.bend", kept.tool_key(kept.bend_exe()), "count_builds").encode())
h.update(subprocess.run(["clang", "--version"], capture_output=True).stdout)
for p in ("spike/tools/inline_build.sh", "spike/tools/count_builds.sh", "scripts/count.sh", "scripts/bend-cc.sh"):
    h.update(p.encode() + b"\0" + open(p, "rb").read())
cpu = [l for l in open("/proc/cpuinfo") if l.startswith("model name")][:1]
h.update("".join(cpu).encode())
h.update(" ".join(sys.argv[1:]).encode())
print(h.hexdigest())
' "$K" "$BUILDS" "${EV:-0}" "${NEXT_FILL:-0}")
NW=5
[ "${EV:-0}" = 1 ] && NW=10
WANT=$(( NW * $(echo "$BUILDS" | wc -w) ))
KEPT=""
if [ "${FRESH:-0}" != 1 ]; then
  KEPT=$($R sql "select r.id from runs r where r.tool = 'count_builds' and r.params like '%\"key\": \"$INKEY\"%' and (select count(*) from counts c where c.run_id = r.id) = $WANT order by r.id desc limit 1" | sed -n 2p)
fi
if [ -n "$KEPT" ]; then
  RUN=$KEPT
  echo "run $RUN (kept: its inputs unchanged)"
else
case " $BUILDS " in
  *pgo*)
    "$ROOT/spike/tools/inline_build.sh" "$ROOT/spike/kernel_main.bend" "$OUT/kernel" \
      "14 succ" "14 succ lazy" "14 fma" "14 lvl" "14 lvl lazy" >/dev/null
    TRAIN='["14 succ", "14 succ lazy", "14 fma", "14 lvl", "14 lvl lazy"]' ;;
  *)
    "$ROOT/spike/tools/inline_build.sh" "$ROOT/spike/kernel_main.bend" "$OUT/kernel" >/dev/null
    TRAIN='[]' ;;
esac
RUN=$($R run count_builds "{\"k\": $K, \"builds\": [$BLIST], \"train\": $TRAIN, \"ev\": ${EV:-0}, \"tool\": \"spike/tools/count_builds.sh\", \"key\": \"$INKEY\"}" "$NOTE")
echo "run $RUN"
for b in $BUILDS; do
  bin=$OUT/kernel
  [ "$b" = default ] || bin=$OUT/kernel_$b
  set -- "succ" "succ lazy" "fma" "lvl" "lvl lazy"
  [ "${EV:-0}" = 1 ] && set -- "$@" "succ ev" "succ evlazy" "fma ev" "lvl ev" "lvl evlazy"
  for w in "$@"; do
    # shellcheck disable=SC2086
    out=$("$ROOT/scripts/capped.sh" 4000 600 "$ROOT/scripts/count.sh" "$bin" "$K" $w 2>&1)
    itrs=$(echo "$out" | sed -n 's/.* \([0-9]*\) interactions.*/\1/p' | head -n 1)
    ins=$(echo "$out" | sed -n 's/^count.sh: \([0-9?]*\) instructions.*/\1/p')
    cyc=$(echo "$out" | sed -n 's/^count.sh: .* instructions, \([0-9?]*\) cycles.*/\1/p')
    lazy=0
    case "$w" in *lazy) lazy=1 ;; esac
    $R count "$RUN" "$b" "$(echo "${w% lazy}" | tr ' ' '.')" "$K" "$lazy" "$itrs" "$ins" "$cyc"
  done
done
fi
if [ -n "${BASE:-}" ]; then
  $R sql "select b.build, b.workload, b.lazy, b.interactions - a.interactions as d_itrs, a.instructions, b.instructions, round(100.0 * (b.instructions - a.instructions) / a.instructions, 2) as pct from counts a join counts b on a.build = b.build and a.workload = b.workload and a.lazy = b.lazy and a.k = b.k where a.run_id = $BASE and b.run_id = $RUN order by b.workload, b.lazy, b.build"
else
  $R sql "select build, workload, lazy, interactions, instructions from counts where run_id = $RUN order by workload, lazy, build"
fi
