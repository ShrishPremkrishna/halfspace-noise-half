#!/bin/bash
# Compile serially from source, using only the installed dependency cache.
set -eu
cd "$(dirname "$0")"
out=${OUT:-$PWD/.out}
mkdir -p "$out"
if test -z "${MATHLIB_PATH:-}"; then MATHLIB_PATH=$(lake env printenv LEAN_PATH); fi
export LEAN_PATH="$out:$MATHLIB_PATH" LEAN_NUM_THREADS=1
for m in Challenge Third/Tensor Third/Kernel Third/Triangle Third/Proof Third/Probability Controls FinalCheck; do
    mkdir -p "$out/$(dirname "$m")"
    echo "Checking $m"
    lean -j1 -DElab.async=false -o "$out/$m.olean" "$m.lean"
done
printf 'import FinalCheck\nexample : ThirdChallenge.affine 0.334 := ThirdChallenge.verified\n' > "$out/Strength.lean"
if lean -j1 -DElab.async=false "$out/Strength.lean" > "$out/Strength.log" 2>&1; then
    echo 'Unexpected acceptance of the stronger target'
    exit 1
fi
grep -q 'Type mismatch' "$out/Strength.log"
grep -q 'affine 0.334' "$out/Strength.log"
echo 'Refused the 0.334 target as expected.'
