# Guide to the statements and proof

The numbered equations refer to [the paper](paper/half.pdf). The first two rows use the namespace `ThirdChallenge`. The remaining rows use `Third`. All declarations listed here are definitions or proven results in the accompanying Lean source.

| Claim or construction | Declarations | Source |
|---|---|---|
| Independent statements | `stability`, `affine`, `quantitative`, `strictHomogeneous` | [Challenge](lean/Challenge.lean) |
| Theorem 1, strict inequality and strict homogeneous case | `verifiedBound`, `verified`, `verifiedStrict` | [FinalCheck](lean/FinalCheck.lean) |
| Product averages and two-coordinate marginals | `avg`, `pair`, `mass_one`, `push` | [Tensor](lean/Third/Tensor.lean) |
| Common Gram matrix and equation (4) | `gram`, `coord`, `factor`, `residual`, `residual_eq` | [Tensor](lean/Third/Tensor.lean) |
| Rows of the Gram matrix | `w`, `X`, `Z`, `gram_X`, `w_nonneg` | [Kernel](lean/Third/Kernel.lean) |
| Walsh expansion at one half | `product_X`, `stability_pair` | [Kernel](lean/Third/Kernel.lean) |
| Law of the flip and its two marginals with the sparse part | `p`, `p_sum`, `diff`, `diff_val`, `pair_xx`, `pair_xz`, `pair_yz` | [Kernel](lean/Third/Kernel.lean) |
| Score, uniform tie rule and sparse sign | `score`, `cut`, `half`, `sparse`, `sparse_odd`, `sparse_bound` | [Proof](lean/Third/Proof.lean) |
| Score difference and equation (2) | `score_diff`, `cut_identity`, `flip_identity` | [Proof](lean/Third/Proof.lean) |
| Three coupled letters and their pair laws | `q`, `U`, `V`, `T`, `Edge`, `uv`, `vt`, `tu`, `edge_avg` | [Triangle](lean/Third/Triangle.lean) |
| Scalar three-point inequality and equation (3) | `three_bounds`, `triangle` | [Triangle](lean/Third/Triangle.lean) |
| Squared-distance remainder and equation (1) | `with_residual`, `affine_bound`, `affine`, `homogeneous` | [Proof](lean/Third/Proof.lean) |
| Gaussian value at one half | `gaussian` | [Proof](lean/Third/Proof.lean) |
| Change probability in Theorem 1 | `changeProb`, `change_eq`, `change_bound` | [Probability](lean/Third/Probability.lean) |
| Three-point identity and why one half | `three_identity`, `law`, `coordinate_moments`, `matching_rate` | [Probability](lean/Third/Probability.lean) |
| Control for all Boolean functions | `parity_value`, `stability_parity`, `not_all_boolean` | [Controls](lean/Controls.lean) |

The binary letter is a Boolean. The ternary letters 0, 1, 2 represent the numbers 0, 1, −1. In the three-copy law, letter 0 of the seven-point sample space selects the all-zero column and letters 1 through 6 select the six permutations. The negative sign in the last probability table on page 2 is implemented by `flip` in the definition of `Edge`.

The majority limit and the history on page 1 are cited results. The build and checker counts are observations reported in [REPLAY.md](REPLAY.md). The 0.334 check tests that the theorem has the stated type. It supplies no proof by itself of the negation of the altered statement.
