import Third.Proof

/-! # Change probability and the correlation parameter -/
noncomputable section
namespace Third
open Finset Real
variable {n : ℕ}

def changeProb (f : Vec n Bool → ℝ) :=
  avg p fun t => if f (Prod.fst ∘ t) = f (Prod.snd ∘ t) then 0 else 1

theorem change_eq (f : Vec n Bool → ℝ) (h : ∀ x, f x = 1 ∨ f x = -1) :
    changeProb f = (1 - ThirdChallenge.stability f) / 2 := by
  have e (x y) : (if f x = f y then (0:ℝ) else 1) = (1 - f x * f y) / 2 := by
    rcases h x with hx|hx <;> rcases h y with hy|hy <;> norm_num [hx,hy]
  conv_rhs => rw [← pair_xx, ← avg_const (n := n) p p_sum 1, ← avg_sub]
  unfold changeProb
  simp only [avg, e, mul_div_assoc, sum_div]

theorem change_bound (a : Fin n → ℝ) (s b : ℝ) (hb : b = 1 ∨ b = -1) :
    changeProb (half a s b) ≤ 1/3 - (5/8 : ℝ)^n / 12 := by
  rw [change_eq]
  · linarith only [affine_bound a s b hb]
  · intro x
    unfold half cut
    split
    · exact hb
    · rename_i h
      rcases lt_or_gt_of_ne h with hl|hr
      · exact Or.inr (Real.sign_of_neg (sub_neg.mpr hl))
      · exact Or.inl (Real.sign_of_pos (sub_pos.mpr hr))

theorem three_identity (x y z : ℝ) :
    1 + x*y + y*z + z*x = ((1+x)*(1+y)*(1+z) + (1-x)*(1-y)*(1-z))/2 := by ring

/-- A bit pair with arbitrary flip rate ε. -/
def law (ε : ℝ) (t : Bool × Bool) : ℝ := if t.1 = t.2 then (1-ε)/2 else ε/2

theorem coordinate_moments (ε : ℝ) :
    (∑ t, law ε t * (bit t.1 * bit t.2)) = 1 - 2*ε ∧
    (∑ t, law ε t * (bit t.1 * val (diff t))) = ε ∧
    (∑ t, law ε t * (val (diff t))^2) = ε := by
  norm_num [Fintype.sum_prod_type, Fintype.sum_bool, law, bit, diff, val]
  ring

theorem matching_rate {r ε : ℝ} (hr : 0 ≤ r) (he : ε = (1-r)/2) :
    r^2 = ε ↔ r = 1/2 := by
  constructor
  · intro h
    have t : (r+1)*(r-1/2) = 0 := by linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp t).resolve_left (by linarith))
  · intro h; rw [he,h]; norm_num

end Third
