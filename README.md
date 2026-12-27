# Noise stability of halfspaces at correlation one half

Shrish Premkrishna

[Paper](paper/half.pdf) · [LaTeX source](paper/half.tex) · [Lean statements](lean/Challenge.lean) · [Proof index](claims.md) · [Replay instructions](REPLAY.md)

**Theorem, proved in Lean.** Let $f$ be an affine halfspace on the uniform discrete cube of dimension $n$. Any weights and threshold are allowed, with either fixed sign on ties. Then

$$
S_{1/2}(f)=\sum_{A\subseteq[n]} 2^{-|A|}\widehat f(A)^2
\ge \frac13+\frac16\left(\frac58\right)^n.
$$

Equivalently, after independently flipping each bit with probability $1/4$, the probability of a change is at most $1/3-(5/8)^n/12$.

This proves [Gopi's Conjecture 3](https://gopisivakanth.github.io/files/UndergraduateThesis_IITBombay.pdf) at correlation $1/2$. The constant $1/3$ is the limiting stability of simple majorities in odd dimensions, by Gopi's Proposition 5 or [O'Donnell, Theorem 2.45](https://arxiv.org/abs/2105.10386). The limit is cited. The theorem here concerns one correlation.

## The proof on page 2

Subtract the noisy point from the original point and divide by two. The sign of the resulting score records the direction of every change. Take three copies of this sparse vector whose entries in each coordinate are either all zero or a permutation of $0,1,-1$. A bound on three pair products and a sum of squares give the theorem directly, with no extra coordinate for the threshold.

## Verification

[FinalCheck.lean](lean/FinalCheck.lean) proves the statements written independently over mathlib in [Challenge.lean](lean/Challenge.lean). Start at `ThirdChallenge.verifiedBound`. The only proof axioms are `propext`, `Classical.choice` and `Quot.sound`.

A clean serial build and both independent kernel checks passed. The [controls](lean/Controls.lean) include a proof that the inequality fails for unrestricted Boolean functions. The replay also checks that Lean rejects an attempted use of the strict theorem with the target changed to 0.334.

To compile from source with Lean and mathlib v4.37.0-rc2, run these commands from this directory.

```bash
cd lean
lake exe cache get
./check.sh
```

For the paper, `make pdf` uses latexmk and pdfLaTeX. The command `make check` checks the declaration index with Python 3. It does not verify proofs.

**Provenance.** AI systems found the proof, wrote the Lean formalization and prepared the paper. No person has checked the argument.

The [paper](LICENSE-PAPER.txt) is licensed under CC BY 4.0 and the [Lean development](lean/LICENSE) under the MIT License.
