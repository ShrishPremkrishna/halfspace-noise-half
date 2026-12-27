#!/bin/bash
# Check a single common proof export. Run export, then each verifier separately.
set -euo pipefail
cd "$(dirname "$0")"
out=${OUT:-$PWD/.out}
file=$out/half.ndjson
case "${1:-}" in
 export)
   test -f "$out/FinalCheck.olean"
   if test -z "${MATHLIB_PATH:-}"; then MATHLIB_PATH=$(lake env printenv LEAN_PATH); fi
   export LEAN_PATH="$out:$MATHLIB_PATH" LEAN_NUM_THREADS=1
   leanexport FinalCheck -- ThirdChallenge.verifiedBound ThirdChallenge.verified ThirdChallenge.verifiedStrict \
     Third.change_bound Third.gaussian Third.not_all_boolean Third.matching_rate \
     Third.coordinate_moments Third.three_identity >"$file"
   wc -lc "$file"
   ;;
 nanoda)
   cat >"$out/config.json" <<'JSON'
{"use_stdin":true,"permitted_axioms":["propext","Classical.choice","Quot.sound"],"unpermitted_axiom_hard_error":true,"nat_extension":true,"string_extension":true,"print_success_message":true,"pp_to_stdout":true,"pp_declars":["ThirdChallenge.verifiedBound","ThirdChallenge.verified","ThirdChallenge.verifiedStrict"],"num_threads":1}
JSON
   nanoda_bin "$out/config.json" <"$file"
   ;;
 con-leche)
   con-leche --verified --jobs=1 "$file"
   ;;
 *) echo 'usage: ./second.sh export|nanoda|con-leche' >&2; exit 2;;
esac
