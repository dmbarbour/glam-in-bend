#!/bin/sh
# The kernel's differential test on random terms (terms.py --kernel): each
# ending, `succ 0`, `(plus 1) 0` and `(fma 1 1) 0`, lowered with levels and
# with static labels, three seeds of COUNT terms. Every term runs through
# the spike, the kernel's interpreted table, its generated rewrites and on
# demand, against the Python evaluator's value; each set is run under
# scripts/capped.sh, and every term's values and counts recorded in the
# analysis store (scripts/results.py) under one run, whose summary is
# printed at the end.
#
#   [JOBS=n] spike/tools/differential.sh OUT [COUNT [NOTE]]
#
# OUT holds the nets written and the outputs. TERMS names another
# terms.py (a variant's copy of the spike); its spike is what is tested.
#
# The test program, spike/runterms.bend, is built once and reads each
# set's nets from a file (heap-strategies.measure.loader), where a
# program with its nets compiled in took a minute to build per set. The
# sets are then written and run side by side, JOBS at once (by default
# all the cores, or as many 4000 MB caps as the free memory holds where
# fewer: eight at once once could ask for 32 GB in a 12 GiB container),
# and recorded in order once all are done.
set -u
# no update check: Bend's notice of a newer release would print beside
# what this reads, as scripts/check.sh has it
export BEND_NO_TELEMETRY=1
ROOT=$(cd "$(dirname "$0")/../.." && pwd)

# one set, as the pool runs it: its nets written, then run; its state in
# D/status, which recording reads
if [ "${1:-}" = --one ]; then
  T=$2; OUT=$3; COUNT=$4; tail=$5; mode=$6; seed=$7
  flags=""
  [ "$mode" = labels ] && flags="$flags --labels"
  [ "$tail" = plus ] && flags="$flags --plus"
  [ "$tail" = fma ] && flags="$flags --fma"
  D=$OUT/$tail/$mode/s$seed
  mkdir -p "$D"
  echo started > "$D/status"
  python3 -I "$T" --kernel $flags gen "$D" "$COUNT" "$seed" >/dev/null
  if "$ROOT/scripts/capped.sh" 4000 1200 "$OUT/runterms" "$D/nets.txt" > "$D/out.txt"; then
    echo ran > "$D/status"
  else
    echo "run failed" > "$D/status"
  fi
  exit 0
fi

[ $# -ge 1 ] || { echo "usage: $0 OUT [COUNT [NOTE]]" >&2; exit 2; }
mkdir -p "$1"
OUT=$(cd "$1" && pwd)
COUNT=${2:-200}
NOTE=${3:-}
T=${TERMS:-$ROOT/spike/tools/terms.py}
SPIKE=$(cd "$(dirname "$T")/.." && pwd)
R="python3 -I $ROOT/scripts/results.py"
(cd "$SPIKE" && "$ROOT/scripts/capped.sh" 8000 1800 bend runterms.bend -o "$OUT/runterms" >/dev/null) ||
  { echo "differential.sh: runterms.bend failed to build" >&2; exit 1; }
RUN=$($R run differential "{\"count\": $COUNT, \"seeds\": [7, 11, 23], \"terms\": \"$T\", \"fuel\": {\"spike\": 5000, \"kernel\": 320000, \"demand\": 1280000}}" "$NOTE") || exit 1
echo "run $RUN"
sets() {
  for tail in succ plus fma; do
    for mode in levels labels; do
      for seed in 7 11 23; do
        echo "$tail $mode $seed"
      done
    done
  done
}
fit=$(( $(python3 -I "$ROOT/scripts/mem_avail.py") / 4000 ))
[ "$fit" -ge 1 ] || fit=1
[ "$fit" -le "$(nproc)" ] || fit=$(nproc)
sets | xargs -P "${JOBS:-$fit}" -L 1 sh "$0" --one "$T" "$OUT" "$COUNT"
sets | while read -r tail mode seed; do
  D=$OUT/$tail/$mode/s$seed
  if [ "$(cat "$D/status" 2>/dev/null)" = ran ]; then
    $R terms "$RUN" "$tail" "$mode" "$seed" "$D/out.txt" >/dev/null
  else
    echo "$tail $mode $seed: run failed"
  fi
done
$R summary "$RUN"
