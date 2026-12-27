import Third.Kernel

/-! # Three coupled sparse vectors
Each column below has either three zeros or a permutation of (0,+1,-1). -/
noncomputable section
namespace Third
open Finset
variable {n : ℕ}

def q (j : Fin 7) : ℝ := if j = 0 then 5/8 else 1/16
def U : Fin 7 → Fin 3 := ![0, 0,0,1,1,2,2]
def V : Fin 7 → Fin 3 := ![0, 1,2,0,2,0,1]
def T : Fin 7 → Fin 3 := ![0, 2,1,2,0,1,0]

lemma q_sum : ∑ j, q j = 1 := by norm_num [q, Fin.sum_univ_succ]
lemma q_nonneg (j) : 0 ≤ q j := by unfold q; split <;> norm_num

def Edge (u v : Fin 7 → Fin 3) : Prop :=
  ∀ x y, (∑ t, if u t = x ∧ flip (v t) = y then q t else 0) = gram w Z Z x y

lemma uv : Edge U V := by
  intro x y
  fin_cases x <;> fin_cases y <;>
    norm_num [Fin.sum_univ_succ, U, V, q, flip, gram, w, Z, val]
lemma vt : Edge V T := by
  intro x y
  fin_cases x <;> fin_cases y <;>
    norm_num [Fin.sum_univ_succ, V, T, q, flip, gram, w, Z, val]
lemma tu : Edge T U := by
  intro x y
  fin_cases x <;> fin_cases y <;>
    norm_num [Fin.sum_univ_succ, T, U, q, flip, gram, w, Z, val]

theorem edge_avg {u v : Fin 7 → Fin 3} (h : Edge u v)
    (g : Vec n (Fin 3) → ℝ) (ho : ∀ t, g (flip ∘ t) = -g t) :
    avg q (fun t => g (u ∘ t) * g (v ∘ t)) = -pair (gram w Z Z) g g := by
  have e := push q u (flip ∘ v) (gram w Z Z) h g g
  change avg q (fun t => g (u ∘ t) * g (flip ∘ (v ∘ t))) = _ at e
  simp only [ho, mul_neg, avg_neg] at e
  linarith only [e]

theorem three_bounds (a b c : ℝ) (ha : |a| ≤ 1) (hb : |b| ≤ 1) (hc : |c| ≤ 1) :
    -1 ≤ a*b + b*c + c*a := by
  have hp (x : ℝ) (h : |x| ≤ 1) : 0 ≤ 1+x ∧ 0 ≤ 1-x :=
    ⟨by linarith [(abs_le.mp h).1], sub_nonneg.mpr (abs_le.mp h).2⟩
  have p := mul_nonneg (mul_nonneg (hp a ha).1 (hp b hb).1) (hp c hc).1
  have m := mul_nonneg (mul_nonneg (hp a ha).2 (hp b hb).2) (hp c hc).2
  linarith only [p,m]

theorem triangle (g : Vec n (Fin 3) → ℝ) (ho : ∀ t, g (flip ∘ t) = -g t)
    (hb : ∀ t, |g t| ≤ 1) :
    pair (gram w Z Z) g g ≤ (1 - (5/8 : ℝ)^n) / 3 := by
  have hz : g 0 = 0 := by
    have h := ho 0
    rw [show flip ∘ (0 : Vec n (Fin 3)) = 0 by funext; rfl] at h
    linarith
  let z : Vec n (Fin 7) → ℝ := fun t => if t = 0 then 1 else 0
  have hzero : avg q z = (5/8 : ℝ)^n := by
    rw [avg, sum_eq_single 0]
    · simp [z, q, div_pow]
    · intro t _ h; simp [z,h]
    · simp
  have lower (t : Vec n (Fin 7)) :
      z t - 1 ≤ g (U ∘ t) * g (V ∘ t) + g (V ∘ t) * g (T ∘ t) + g (T ∘ t) * g (U ∘ t) := by
    by_cases he : t = 0
    · subst t
      change z 0 - 1 ≤ g 0 * g 0 + g 0 * g 0 + g 0 * g 0
      simp [hz, z]
    · simpa [z, he] using three_bounds _ _ _ (hb (U ∘ t)) (hb (V ∘ t)) (hb (T ∘ t))
  have h := avg_mono q_nonneg lower
  rw [avg_sub, hzero, avg_const q q_sum, avg_add, avg_add, edge_avg uv g ho,
    edge_avg vt g ho, edge_avg tu g ho] at h
  linarith

end Third
