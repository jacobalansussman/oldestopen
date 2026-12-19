#!/bin/bash
# colab/setup.sh: make one Colab (Ubuntu, root) a Lean worker for oldestopen. Started by `colab/fleet.sh setup`,
# which first pushes the repo's lean/ to /content/oldestopen/lean. Never run this on the Mac.
#
# Idempotent: finished steps leave /content/oldestopen/state/<step>.done and are skipped next time. The toolchain and
# Mathlib-cache steps are keyed by the pins in lean/lean-toolchain and lean/lake-manifest.json, so changing a pin
# re-runs them. `lake build` runs every time.
#
#   /content/oldestopen/elan        elan + the toolchain named in lean/lean-toolchain
#   /content/oldestopen/env.sh      `. /content/oldestopen/env.sh` before using lake
#   /content/oldestopen/lean        the repo's lean/ (its .lake holds Mathlib's cache and our build)
#   /content/oldestopen/logs/setup.out   "=== STEP" lines, read by `fleet.sh status`
#   /content/oldestopen/READY       written when toolchain + Mathlib cache + `lake build` all succeeded
set -u -o pipefail
W=/content/oldestopen
mkdir -p "$W/state" "$W/logs"
exec > >(tee -a "$W/logs/setup.out") 2>&1
export ELAN_HOME=$W/elan
export PATH=$W/elan/bin:$PATH
stamp() { date -u '+%Y-%m-%d %H:%M:%S UTC'; }

step() {   # step <name> <function>: run once; stop the script on failure
  local name=$1; shift
  if [ -f "$W/state/$name.done" ]; then echo "=== STEP $name SKIP (done $(cat "$W/state/$name.done"))"; return 0; fi
  echo "=== STEP $name start $(stamp)"
  local t0 rc; t0=$(date +%s)
  "$@"; rc=$?
  echo "=== STEP $name end rc=$rc wall=$(( $(date +%s) - t0 ))s"
  if [ $rc -ne 0 ]; then echo "=== STOPPED at $name"; exit $rc; fi
  stamp > "$W/state/$name.done"
}

s_system() {
  echo "host $(hostname); cores $(nproc); $(free -g | awk '/Mem/{print "RAM " $2 " GB"}')"; df -h /content | tail -1
  local need=""
  for t in git curl zstd; do command -v $t >/dev/null || need="$need $t"; done
  if [ -n "$need" ]; then
    # colab-up's post_setup may be running apt right now: wait (up to 15 min) for the dpkg lock to be free
    for i in $(seq 180); do pgrep -x apt-get >/dev/null || pgrep -x dpkg >/dev/null || break; sleep 5; done
    DEBIAN_FRONTEND=noninteractive apt-get -qq update && DEBIAN_FRONTEND=noninteractive apt-get -qq install -y $need || return 1
  fi
  local mm; mm=$(cat /proc/sys/vm/max_map_count 2>/dev/null || echo 0)
  if [ "$mm" -lt 1048576 ]; then   # large Lean builds can fail when this is low
    sysctl -w vm.max_map_count=1048576 >/dev/null 2>&1 && echo "vm.max_map_count raised from $mm" || echo "vm.max_map_count stays $mm"
  fi
  return 0
}

s_elan() {
  curl -sSfL https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh -o "$W/elan-init.sh" || return 1
  sh "$W/elan-init.sh" -y --no-modify-path --default-toolchain none || return 1
  printf 'export ELAN_HOME=%s/elan\nexport PATH=%s/elan/bin:$PATH\n' "$W" "$W" > "$W/env.sh"
}

s_toolchain() { elan toolchain install "$TOOLCHAIN" && (cd "$W/lean" && lean --version); }

s_cache() { (cd "$W/lean" && lake exe cache get); }

[ -f "$W/lean/lean-toolchain" ] || { echo "no $W/lean/lean-toolchain: push lean/ first (colab/fleet.sh setup)"; exit 2; }
TOOLCHAIN=$(tr -d '[:space:]' < "$W/lean/lean-toolchain")
MATHLIB_REV=$(python3 -I -c "import json,sys; print([p['rev'] for p in json.load(open(sys.argv[1]))['packages'] if p['name'] == 'mathlib'][0])" "$W/lean/lake-manifest.json")
KEY=$(printf '%s-%s' "${TOOLCHAIN##*:}" "${MATHLIB_REV:0:12}")

echo "=== setup.sh start $(stamp)  toolchain $TOOLCHAIN  mathlib $MATHLIB_REV"
rm -f "$W/READY"
step system s_system
step elan s_elan
step "toolchain-$KEY" s_toolchain
step "mathlib-cache-$KEY" s_cache
echo "=== STEP build start $(stamp)"
t0=$(date +%s)
(cd "$W/lean" && lake build > "$W/logs/build.out" 2>&1); rc=$?
tail -40 "$W/logs/build.out"
echo "=== STEP build end rc=$rc wall=$(( $(date +%s) - t0 ))s"
[ $rc -eq 0 ] || { echo "=== STOPPED at build"; exit $rc; }
printf 'ready %s\ntoolchain %s\nmathlib %s\n' "$(stamp)" "$TOOLCHAIN" "$MATHLIB_REV" > "$W/READY"
echo "=== setup.sh READY $(stamp)"
