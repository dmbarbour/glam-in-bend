#!/bin/sh
# The gate: run before every commit, from anywhere in the repository.
# Checks the docs, the law history, the proofs (each `PROOF.bend`, by bend
# and by BendTT's proven kernel), the mutations each law must fail, that
# generated code matches its generator, Blend (its own gate, blend/check.sh:
# Blend is a repository of its own, a submodule here, `blend-own-repository`,
# whose files git leaves out of the sections here), the library of nets
# (spike/library.txt), then that every other Bend file still typechecks.
# Exits nonzero on any
# failure, and names the tree it checked so a stale pass can't pass for new.
# Each section's time follows it, each proof file's too, and a summary of
# them ends the run: a gate slow to run is a cost on every commit.
#
# Two gates (gate-submission-full): the full gate, every check, on main,
# where a merge or a commit lands (and on a detached HEAD); the submission
# gate on a side branch, the same but that a proof file whose own text
# and its laws file's are the merge base's, rechecked only because an
# import changed, is checked by Bend (`--check-only`) rather than
# verdicted, and a mutants file whose own text and its proof and laws
# files' are the merge base's is left to the full gate.
# `--full` or `--submit` chooses the gate instead.
#   scripts/check.sh [--full|--submit]
set -u
cd "$(dirname "$0")/.." || exit 1

branch=$(git symbolic-ref --short -q HEAD || true)
case "${1:-}" in
  --full) gate=full ;;
  --submit) gate=submission ;;
  "") if [ -n "$branch" ] && [ "$branch" != main ] && git rev-parse --verify -q main >/dev/null; then
        gate=submission; else gate=full; fi ;;
  *) echo "usage: scripts/check.sh [--full|--submit]" >&2; exit 2 ;;
esac
base=""
[ "$gate" = submission ] && base=$(git merge-base main HEAD)

BEND=${BEND:-$(command -v bend || echo "$HOME/.bend/bin/bend")}
# no update check: Bend prints a newer release's notice beside its output
# (2.0.40's, 2026-11-06), and a gate that asks the network is no repeatable
# check; Blend's gate, run below, sets it too
export BEND_NO_TELEMETRY=1
status=0

# the seconds since a mark, to a tenth
since() { awk -v a="$1" -v b="$(date +%s.%N)" 'BEGIN { printf "%.1f", b - a }'; }
start=$(date +%s.%N)
times=""
section=""
mark=$start
# a section begun, the one before it timed
section() {
  if [ -n "$section" ]; then
    t=$(since "$mark")
    echo "   ($section: $t s)"
    times="$times $section $t s,"
  fi
  section=$1
  mark=$(date +%s.%N)
  [ -z "$1" ] || echo "== $1"
}

section docs
python3 -I scripts/check_docs.py || status=1

section laws
python3 -I scripts/check_laws.py || status=1

section proofs
# each PROOF.bend checked by bend, then rechecked by BendTT's kernel, which
# has a proof in Lean (`bend --verdict`), a pass kept for inputs unchanged
# (scripts/kept.py: the file, its imports, Bend and Lean); Lean as scripts/dev-setup.sh
# installs it, last on the path: its toolchain carries a clang of its own,
# without the system's headers, which native builds must not find first
PATH="$PATH:$HOME/.lean/bin"
command -v lean >/dev/null 2>&1 || { echo "no lean for --verdict: run scripts/dev-setup.sh"; status=1; }
# every PROOF.bend outside bench/, and one beside every LAWS.bend (X_LAWS.bend
# beside X_PROOF.bend too); a Blend module's laws and proofs are in its own
# file, which Blend's gate rechecks (blend-laws-in-module)
proofs=$(git ls-files --cached --others --exclude-standard -- '*PROOF.bend' ':!bench/')
for laws in $(git ls-files --cached --others --exclude-standard -- '*LAWS.bend' ':!bench/'); do
  [ -f "${laws%LAWS.bend}PROOF.bend" ] || { echo "$laws has no ${laws%LAWS.bend}PROOF.bend beside it"; status=1; }
done
# the submission gate: a proof file verdicted where it or its laws file
# differs from the merge base with main (or is new), checked where only
# its imports may
own_changed() {
  for g in "$@"; do
    [ -e "$g" ] || continue
    git cat-file -e "$base:$g" 2>/dev/null || return 0
    git diff --quiet "$base" -- "$g" || return 0
  done
  return 1
}
runs=""
for f in $proofs; do
  if [ "$gate" = full ] || own_changed "$f" "${f%PROOF.bend}LAWS.bend"; then
    runs="$runs $f"
  else
    runs="$runs check:$f"
  fi
done
if [ -n "$proofs" ]; then
  # the files' verdicts run at once as far as memory holds them, longest
  # first, each by the peak it last reached (scripts/verdicts.py: up to
  # 3.7 GB, the serve's, 2026-11-25; five at once once overran the
  # container's 10 GiB), their outputs printed in order after. Serially
  # where BendTT is not yet built (a new container), so that its build
  # runs once.
  vdir=results/gate-verdicts
  mkdir -p "$vdir"
  if ls "$HOME"/.bend/bendtt/*/bendtt >/dev/null 2>&1; then par=1; else par=0; fi
  # shellcheck disable=SC2086
  BEND=$BEND python3 -I scripts/verdicts.py "$vdir" "$par" $runs || status=1
  for f in $proofs; do
    n=$(echo "$f" | tr / _)
    case " $runs " in *" check:$f "*) echo "-- $f (Bend's check: it and its laws file as at the merge base with main)" ;; *) echo "-- $f" ;; esac
    cat "$vdir/$n.log"
    [ "$(cat "$vdir/$n.status")" = 0 ] || status=1
    echo "   ($f: $(cat "$vdir/$n.time") s)"
  done
elif git ls-files --cached --others --exclude-standard -- '*.bend' ':!bench/' | grep -q .; then
  echo "Bend sources exist but no PROOF.bend does"
  status=1
else
  echo "no Bend sources yet"
fi

section mutants
# each MUTANTS.txt beside a proof file (X_MUTANTS.txt beside X_PROOF.bend),
# its mutations tried against the laws they name, each expected to fail
# them (scripts/one_law.py), a pass kept for inputs unchanged
# (scripts/kept.py)
# The submission gate tries a mutants file only where it, its proof file
# or its laws file differs from the merge base with main (or is new): one
# whose code alone changed is tried at the full gate, where work lands on
# main (gate-submission-full; iter-speed.mutants: the mutants, bound by
# the CPU, three quarters of a gate that touches the kernel).
for m in $(git ls-files --cached --others --exclude-standard -- '*MUTANTS.txt' ':!bench/'); do
  p="$(dirname "$m")/$(basename "$m" | sed 's/MUTANTS\.txt$//')"
  if [ "$gate" = full ] || own_changed "$m" "${p}PROOF.bend" "${p}LAWS.bend"; then
    BEND=$BEND python3 -I scripts/kept.py mutants "$m" || status=1
  else
    echo "$m: left to the full gate (it, its proof and laws files as at the merge base with main)"
  fi
done

section "generated code"
# every generated file matches its generator (generated-sources)
BEND=$BEND scripts/check_generated.sh || status=1

section blend
# Blend's own gate: its docs, laws, proofs, mutants, generated samples,
# samples and Bend files (blend/check.sh), at the commit the submodule
# has checked out, a pass kept for that commit clean and the tools
# unchanged (scripts/kept.py blend)
BEND=$BEND python3 -I scripts/kept.py blend || status=1

section library
# every net of spike/library.txt through every strategy, its checks
# (pairing-library); the program and its output go to results/library, a
# whole run's pass kept for its inputs unchanged (library.py says which)
if [ -f spike/library.txt ]; then
  BEND=$BEND python3 -I spike/tools/library.py results/library > results/library.log 2>&1 || {
    grep -v '^ok ' results/library.log; status=1; }
  tail -n 1 results/library.log
fi

section ladder
# the hello ladder's samples through the assembler (HelloLadder,
# glam/ladder.txt), then its sharing families (glam/sharing.txt) and
# growth families (glam/growth.txt), the build kept for inputs unchanged
# (scripts/ladder.py)
BEND=$BEND python3 -I scripts/ladder.py > results/ladder.log 2>&1 || {
  grep -v '^ok ' results/ladder.log; status=1; }
tail -n 1 results/ladder.log

section "bend files"
# every other Bend file typechecks, a pass kept for inputs unchanged
# (scripts/kept.py)
# shellcheck disable=SC2046 # one argument a file
BEND=$BEND python3 -I scripts/kept.py check $(git ls-files --cached --others --exclude-standard -- '*.bend' ':!*LAWS.bend' ':!*PROOF.bend') ||
  status=1

section ""
echo "times:${times%,}; total $(since "$start") s"

changes=$(git status --porcelain | wc -l)
tree="$(git rev-parse --short HEAD) with $changes changed path(s)"
# Blend's commit too: a change within it counts as one path here
[ -e blend/.git ] && tree="$tree, blend at $(git -C blend rev-parse --short HEAD)"
[ "$gate" = submission ] && tree="$tree; the submission gate"
if [ "$status" -eq 0 ]; then echo "PASS: $tree"; else echo "FAIL: $tree"; fi
exit "$status"
