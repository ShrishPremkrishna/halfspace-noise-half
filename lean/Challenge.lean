import Mathlib

/-! Independent statements in terms of sums over the Boolean cube. -/
namespace ThirdChallenge
open Finset Real
noncomputable section

def stability {n : ℕ} (f : (Fin n → Bool) → ℝ) : ℝ :=
  ∑ A : Finset (Fin n), (1/2 : ℝ)^A.card *
    ((∑ x : Fin n → Bool, f x * ∏ i ∈ A, (if x i then (1:ℝ) else -1)) / 2^n)^2

def affine (c : ℝ) : Prop :=
  ∀ (n : ℕ) (a : Fin n → ℝ) (s b : ℝ), b = 1 ∨ b = -1 →
    let f := fun x : Fin n → Bool =>
      let z := ∑ i, a i * (if x i then (1:ℝ) else -1)
      if z = s then b else Real.sign (z - s)
    c < stability f

def quantitative : Prop :=
  ∀ (n : ℕ) (a : Fin n → ℝ) (s b : ℝ), b = 1 ∨ b = -1 →
    let f := fun x : Fin n → Bool =>
      let z := ∑ i, a i * (if x i then (1:ℝ) else -1)
      if z = s then b else Real.sign (z - s)
    1/3 + (5/8 : ℝ)^n / 6 ≤ stability f

def strictHomogeneous : Prop :=
  ∀ (n : ℕ) (a : Fin n → ℝ),
    let z := fun x : Fin n → Bool => ∑ i, a i * (if x i then (1:ℝ) else -1)
    (∀ x, z x ≠ 0) →
    1/3 + (5/8 : ℝ)^n / 6 ≤ stability (fun x => Real.sign (z x))

end
end ThirdChallenge
