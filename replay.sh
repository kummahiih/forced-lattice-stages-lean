#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export LC_ALL=C
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"

out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
printf '%s\n' ForcedLatticeStages.lean > "$out/sources"
find ForcedLatticeStages -name '*.lean' -type f >> "$out/sources"
sed -e 's/\.lean$//' -e 's|/|.|g' "$out/sources" | sort > "$out/expected"
lake env lean --version
lake build
lake env lean checks/Audit.lean | tee "$out/audit"
awk '$1 == "MODULE" {print $2}' "$out/audit" | sort > "$out/imported"
diff -u "$out/expected" "$out/imported"

# Lean 4.35 treats this module name as a prefix and replays its submodules.
lake env leanchecker -v ForcedLatticeStages | tee "$out/checker"
awk '$1 == "replaying" {print $2}' "$out/checker" | sort > "$out/replayed"
diff -u "$out/expected" "$out/replayed"
echo "PASS Every source module was imported, audited and replayed."
