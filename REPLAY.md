# Reproducing the verification

## Lean

Use Bash and [elan](https://github.com/leanprover/elan). The files in `lean/` pin Lean v4.37.0-rc2 and mathlib at commit `0c200c9b54fe785fbaeea52be8f47c60245788bc`. Run from a fresh checkout.

```bash
cd lean
lake exe cache get
./check.sh
```

The script runs Lean directly, one module at a time in dependency order, and writes compiled files to `.out`. To reuse a matching dependency cache, supply `MATHLIB_PATH` as the colon-separated list of directories containing mathlib and dependency oleans. To choose an empty output directory, set `OUT` to its absolute path. No prior project build is required. A clean run here used an empty output directory and the existing pinned dependency cache.

The build checked eight modules, including the independent statements and two controls. The theorem `Third.not_all_boolean` uses parity on two bits, with stability 1/4. The last build step creates a temporary file that attempts to use `ThirdChallenge.verified` at 0.334. The script requires a type mismatch mentioning that target. This failure is intentional. The positive declarations report only `propext`, `Classical.choice` and `Quot.sound`.

## Independent kernels

Use the matching `leanexport`, `nanoda_bin` and `con-leche` on PATH. The run recorded here used the versions in the pinned Lean toolchain's binary directory. From the same `lean/` directory with the same settings, run

```bash
export PATH="$(dirname "$(elan which lean)"):$PATH"
./second.sh export
./second.sh nanoda
./second.sh con-leche
```

The exporter selects the three public theorem statements plus the change probability, Gaussian evaluation, parity control, parameter identity, coordinate moments and three-point identity. Both checkers receive the same file. Nanoda enforces an allowlist of the three axioms above. Con-leche runs with `--verified --jobs=1`. A nonzero exit from either verifier fails the check.

| Observation | Recorded result |
|---|---:|
| Selected declarations | 9 |
| Exported lines | 1,625,034 |
| Exported bytes | 86,607,224 |
| Nanoda | 18,786 declarations, no errors |
| Con-leche | 17,522 declarations accepted |

The counts are the checkers' own reports. The exact bytes and counts may depend on tool versions. The observed export had SHA-256 `a744fa530c0d8ca7a5cd05941a4bd1ca73080aa58675689b725c5b29566d0e4e`. The hash is a diagnostic. Rebuild and check the proof to verify it.

## Paper

From the repository root, `make pdf` rebuilds the three-page PDF, and `make check` checks declaration names in the index. The PDF build needs latexmk, pdfLaTeX, AMS packages, Latin Modern, geometry, microtype, booktabs and hyperref.
