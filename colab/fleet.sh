#!/bin/bash
# colab/fleet.sh: the five Colab Lean workers for oldestopen, driven from the Mac. All Lean builds run there,
# never on the Mac (Mathlib's cache alone is ~7.5 GB).
#
# First bring the Colabs up: double-click "Colab Up" on the Desktop (or run ~/misc/colab/colab-up). That wires the
# slot scripts ssh.sh, ssh2.sh, ... ssh5.sh, which this script uses. Workers are numbered 1..5 in that order.
#
#   colab/fleet.sh status             each worker: cores / RAM / load, Lean READY?, job running?, last log line
#   colab/fleet.sh setup [n ...]      push lean/ + setup.sh and start setup in the background (elan, toolchain,
#                                     Mathlib cache, lake build). Default: every live worker. Safe to repeat.
#   colab/fleet.sh sync [n ...]       push the current lean/ sources (keeps each worker's .lake build cache)
#   colab/fleet.sh build [n]          sync, then `lake build` on worker n (default: least-loaded READY worker)
#   colab/fleet.sh lean <file> [n]    sync, then `lake env lean <file>` (path relative to lean/), output streamed
#   colab/fleet.sh sh <n> <command>   run a shell command in /content/oldestopen/lean on worker n (env loaded)
#   colab/fleet.sh log [n]            last lines of worker n's setup log (default: all)
set -u
SLOT_DIR=${COLAB_SLOT_DIR:-$HOME/misc/fft/verify/checks/wht43/colab-run}
REPO="$(cd "$(dirname "$0")/.." && pwd)"
W=/content/oldestopen
ALL="1 2 3 4 5"

slot() { if [ "$1" = 1 ]; then echo "$SLOT_DIR/ssh.sh"; else echo "$SLOT_DIR/ssh$1.sh"; fi; }
with_timeout() { local s=$1; shift; perl -e 'alarm shift; exec @ARGV' "$s" "$@"; }
live() {   # live <n>: slot script exists, is not marked dead by colab-up, and answers within 20 s
  local R; R=$(slot "$1")
  [ -x "$R" ] && ! grep -q '^# OLD' "$R" && with_timeout 20 "$R" true 2>/dev/null
}
remote() { local n=$1; shift; "$(slot "$n")" "$@"; }

push_lean() {   # push_lean <n>: replace the worker's lean/ sources with ours, keeping its .lake
  COPYFILE_DISABLE=1 tar --no-xattrs --exclude .lake -czf - -C "$REPO" lean colab/setup.sh | remote "$1" \
    "set -e; rm -rf $W/incoming; mkdir -p $W/incoming $W/lean; tar xzf - -C $W/incoming;
     find $W/lean -mindepth 1 -maxdepth 1 ! -name .lake -exec rm -rf {} +;
     cp -a $W/incoming/lean/. $W/lean/; cp $W/incoming/colab/setup.sh $W/setup.sh"
}

pick() {   # least-loaded READY worker (load per core)
  local best="" bestload=999 n info
  for n in $ALL; do
    info=$(with_timeout 20 "$(slot "$n")" "[ -f $W/READY ] && awk -v c=\$(nproc) '{print \$1/c}' /proc/loadavg" 2>/dev/null | tail -1)
    [ -z "$info" ] && continue
    if awk "BEGIN{exit !($info < $bestload)}"; then best=$n; bestload=$info; fi
  done
  [ -n "$best" ] || { echo "fleet: no READY worker (run: colab/fleet.sh status / setup)" >&2; return 1; }
  echo "$best"
}

targets() { if [ $# -gt 0 ]; then echo "$@"; else echo $ALL; fi; }

ACT=${1:-status}; shift 2>/dev/null
case "$ACT" in
  status)
    for n in $ALL; do
      R=$(slot "$n")
      if [ ! -x "$R" ]; then echo "#$n  no slot script"; continue; fi
      if grep -q '^# OLD' "$R"; then echo "#$n  down (slot marked OLD by colab-up)"; continue; fi
      out=$(with_timeout 20 "$R" "echo \$(nproc)c \$(free -g | awk '/Mem/{print \$2}')G load=\$(cut -d' ' -f1 /proc/loadavg) \
        \$([ -f $W/READY ] && echo READY || echo not-ready) \
        \$([ -f $W/job.pid ] && kill -0 \$(cat $W/job.pid) 2>/dev/null && echo job-running || echo idle) \
        '|' \$(grep '=== ' $W/logs/setup.out 2>/dev/null | tail -1)" 2>/dev/null | tail -1)
      echo "#$n  ${out:-down (no answer in 20 s; run Colab Up)}"
    done ;;
  setup)
    for n in $(targets "$@"); do
      if ! live "$n"; then echo "#$n  down: skipped"; continue; fi
      push_lean "$n" || { echo "#$n  push failed"; continue; }
      remote "$n" "cd $W && if [ -f job.pid ] && kill -0 \$(cat job.pid) 2>/dev/null; then echo '#$n  a job is already running'; exit 0; fi;
        setsid nohup bash $W/setup.sh > $W/last-job.out 2>&1 < /dev/null & echo \$! > $W/job.pid; echo '#$n  setup started'"
    done
    echo "watch: colab/fleet.sh status   (setup takes a few minutes: toolchain + Mathlib cache)" ;;
  sync)
    for n in $(targets "$@"); do
      if live "$n"; then push_lean "$n" && echo "#$n  synced"; else echo "#$n  down: skipped"; fi
    done ;;
  build)
    n=${1:-$(pick)} || exit 1
    push_lean "$n" || exit 4
    echo "fleet: lake build on #$n"
    remote "$n" ". $W/env.sh && cd $W/lean && lake build" ;;
  lean)
    f=${1:?usage: fleet.sh lean <file relative to lean/> [n]}
    n=${2:-$(pick)} || exit 1
    push_lean "$n" || exit 4
    echo "fleet: lake env lean $f on #$n" >&2
    remote "$n" ". $W/env.sh && cd $W/lean && lake env lean '$f'" ;;
  sh)
    n=${1:?usage: fleet.sh sh <n> <command>}; shift
    remote "$n" ". $W/env.sh 2>/dev/null; cd $W/lean && $*" ;;
  log)
    for n in $(targets "$@"); do
      echo "== #$n"; with_timeout 20 "$(slot "$n")" "tail -15 $W/logs/setup.out 2>/dev/null; tail -3 $W/last-job.out 2>/dev/null" 2>/dev/null || echo "(no answer)"
    done ;;
  *) sed -n '2,20p' "$0"; exit 2 ;;
esac
