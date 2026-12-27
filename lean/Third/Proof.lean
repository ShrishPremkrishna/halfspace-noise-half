import Third.Triangle

/-! # The flip identity and the one-third bound -/
noncomputable section
namespace Third
open Finset Real
variable {n : ℕ}

def score (a : Fin n → ℝ) (x : Vec n Bool) := ∑ i, a i * bit (x i)
def cut (s b u : ℝ) : ℝ := if u = s then b else Real.sign (u - s)
def half (a : Fin n → ℝ) (s b : ℝ) (x : Vec n Bool) := cut s b (score a x)
def sparse (a : Fin n → ℝ) (t : Vec n (Fin 3)) :=
  Real.sign (∑ i, a i * val (t i))

theorem sparse_odd (a : Fin n → ℝ) (t : Vec n (Fin 3)) :
    sparse a (flip ∘ t) = -sparse a t := by
  have h (x : Fin 3) : val (flip x) = -val x := by fin_cases x <;> norm_num [flip,val]
  simp only [sparse, Function.comp_apply, h, mul_neg, sum_neg_distrib, Real.sign_neg]

theorem sparse_bound (a : Fin n → ℝ) (t : Vec n (Fin 3)) : |sparse a t| ≤ 1 := by
  unfold sparse
  generalize (∑ i, a i * val (t i)) = z
  rcases lt_trichotomy z 0 with h|h|h
  · simp [Real.sign_of_neg h]
  · simp [h]
  · simp [Real.sign_of_pos h]

theorem score_diff (a : Fin n → ℝ) (t : Vec n (Bool × Bool)) :
    sparse a (diff ∘ t) =
      Real.sign ((score a (Prod.fst ∘ t) - score a (Prod.snd ∘ t)) / 2) := by
  simp only [sparse, Function.comp_apply, diff_val, score, ← sum_sub_distrib, sum_div]
  exact congrArg Real.sign (sum_congr rfl fun i _ => by ring)

theorem cut_identity (u v s b : ℝ) (hb : b = 1 ∨ b = -1) :
    1 - cut s b u * cut s b v = (cut s b u - cut s b v) * Real.sign ((u-v)/2) := by
  have lo {x : ℝ} (h : x < s) : cut s b x = -1 := by
    rw [cut, ite_eq_right h.ne, Real.sign_of_neg (sub_neg.mpr h)]
  have hi {x : ℝ} (h : s < x) : cut s b x = 1 := by
    rw [cut, ite_eq_right h.ne', Real.sign_of_pos (sub_pos.mpr h)]
  have eq {x : ℝ} (h : x = s) : cut s b x = b := by simp [cut,h]
  rcases lt_trichotomy u s with hu|hu|hu <;> rcases lt_trichotomy v s with hv|hv|hv
  all_goals
    first | rw [lo hu] | rw [hi hu] | rw [eq hu]
    first | rw [lo hv] | rw [hi hv] | rw [eq hv]
    try first | rw [Real.sign_of_pos (by linarith)] | rw [Real.sign_of_neg (by linarith)]
    rcases hb with rfl|rfl <;> ring

theorem flip_identity (a : Fin n → ℝ) (s b : ℝ) (hb : b = 1 ∨ b = -1) :
    1 - ThirdChallenge.stability (half a s b) =
      2 * pair (gram w X Z) (half a s b) (sparse a) := by
  let f := half a s b
  have point (t : Vec n (Bool × Bool)) :
      1 - f (Prod.fst ∘ t) * f (Prod.snd ∘ t) =
        f (Prod.fst ∘ t) * sparse a (diff ∘ t) +
        f (Prod.snd ∘ t) * sparse a (flip ∘ (diff ∘ t)) := by
    rw [sparse_odd, mul_neg, ← sub_eq_add_neg, ← sub_mul, score_diff]
    exact cut_identity _ _ s b hb
  have h := congrArg (avg p) (funext point)
  rw [avg_sub, avg_const p p_sum, pair_xx, avg_add, pair_xz, pair_yz, ← two_mul] at h
  exact h

/-- The slack includes the entire squared distance of the two transforms. -/
theorem with_residual (a : Fin n → ℝ) (s b : ℝ) (hb : b = 1 ∨ b = -1) :
    1/3 + (5/8 : ℝ)^n / 6 + residual w X Z (half a s b) (sparse a) / 2 ≤
      ThirdChallenge.stability (half a s b) := by
  have h := triangle (sparse a) (sparse_odd a) (sparse_bound a)
  rw [residual_eq, ← stability_pair, ← flip_identity a s b hb]
  linarith only [h]

theorem affine_bound (a : Fin n → ℝ) (s b : ℝ) (hb : b = 1 ∨ b = -1) :
    1/3 + (5/8 : ℝ)^n / 6 ≤ ThirdChallenge.stability (half a s b) := by
  have h : 0 ≤ residual w X Z (half a s b) (sparse a) :=
    sum_nonneg fun _ _ => mul_nonneg (prod_nonneg fun _ _ => w_nonneg _) (sq_nonneg _)
  exact (le_add_of_nonneg_right (div_nonneg h (by norm_num))).trans (with_residual a s b hb)

theorem affine : ThirdChallenge.affine (1/3) := by
  intro n a s b hb
  exact lt_of_lt_of_le (lt_add_of_pos_right _ (by positivity)) (affine_bound a s b hb)

theorem homogeneous : ThirdChallenge.strictHomogeneous := by
  intro n a z h
  have e : (fun x => Real.sign (z x)) = half a 0 1 := by
    funext x
    change Real.sign (z x) = cut 0 1 (z x)
    rw [cut, ite_eq_right (h x), sub_zero]
  rw [e]
  exact affine_bound a 0 1 (Or.inl rfl)

theorem gaussian : (2:ℝ) / π * arcsin (1/2) = 1/3 := by
  rw [← sin_pi_div_six, arcsin_sin (by linarith [pi_pos]) (by linarith [pi_pos])]
  field_simp
  ring

end Third
