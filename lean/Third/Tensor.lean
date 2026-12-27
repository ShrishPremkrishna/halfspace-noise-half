import Mathlib

/-! # Product laws and Gram matrices
The one-coordinate entries include all probability factors. -/
noncomputable section
namespace Third
open Finset
variable {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ] {n : ℕ}

abbrev Vec (n : ℕ) (α : Type) := Fin n → α

def avg (p : γ → ℝ) (F : Vec n γ → ℝ) := ∑ t, (∏ i, p (t i)) * F t

def pair (K : α → β → ℝ) (f : Vec n α → ℝ) (g : Vec n β → ℝ) :=
  ∑ x, ∑ y, (∏ i, K (x i) (y i)) * f x * g y

lemma mass_one (p : γ → ℝ) (hp : ∑ i, p i = 1) :
    ∑ t : Vec n γ, ∏ i, p (t i) = 1 := by
  rw [← Fintype.prod_sum (fun (_ : Fin n) j => p j)]
  simp [hp]

lemma avg_const (p : γ → ℝ) (hp : ∑ i, p i = 1) (r : ℝ) :
    avg (n := n) p (fun _ => r) = r := by
  rw [avg, ← sum_mul, mass_one p hp, one_mul]

lemma avg_add (p : γ → ℝ) (F G : Vec n γ → ℝ) :
    avg p (fun x => F x + G x) = avg p F + avg p G := by
  simp [avg, mul_add, sum_add_distrib]

lemma avg_sub (p : γ → ℝ) (F G : Vec n γ → ℝ) :
    avg p (fun x => F x - G x) = avg p F - avg p G := by
  simp [avg, mul_sub, sum_sub_distrib]

lemma avg_mono {p : γ → ℝ} (hp : ∀ i, 0 ≤ p i)
    {F G : Vec n γ → ℝ} (h : ∀ t, F t ≤ G t) : avg p F ≤ avg p G :=
  sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (h t) (prod_nonneg fun _ _ => hp _)

lemma avg_neg (p : γ → ℝ) (F : Vec n γ → ℝ) :
    avg p (fun x => -F x) = -avg p F := by simp [avg, sum_neg_distrib]

/-- Push a product law onto two coordinatewise observables. -/
theorem push [DecidableEq α] [DecidableEq β]
    (p : γ → ℝ) (u : γ → α) (v : γ → β) (K : α → β → ℝ)
    (h : ∀ x y, (∑ t : γ, if u t = x ∧ v t = y then p t else 0) = K x y)
    (f : Vec n α → ℝ) (g : Vec n β → ℝ) :
    avg p (fun t => f (u ∘ t) * g (v ∘ t)) = pair K f g := by
  let H := fun (t : Vec n γ) (x : Vec n α) (y : Vec n β) =>
    ∏ i, if u (t i) = x i ∧ v (t i) = y i then p (t i) else 0
  have entry (t : Vec n γ) (x : Vec n α) (y : Vec n β) :
      H t x y = if (u ∘ t) = x then (if (v ∘ t) = y then ∏ i, p (t i) else 0) else 0 := by
    by_cases h₁ : (u ∘ t) = x
    · subst x
      by_cases h₂ : (v ∘ t) = y
      · subst y; simp [H]
      · rw [ite_eq_left rfl, ite_eq_right h₂]
        obtain ⟨i,hi⟩ := Function.ne_iff.mp h₂
        exact prod_eq_zero (mem_univ i) (ite_eq_right (fun h => hi h.2))
    · rw [ite_eq_right h₁]
      obtain ⟨i,hi⟩ := Function.ne_iff.mp h₁
      exact prod_eq_zero (mem_univ i) (ite_eq_right (fun h => hi h.1))
  have marg (x : Vec n α) (y : Vec n β) : ∏ i, K (x i) (y i) = ∑ t, H t x y := by
    simp_rw [← h]
    exact Fintype.prod_sum (fun i t => if u t = x i ∧ v t = y i then p t else 0)
  unfold pair avg
  simp_rw [marg, sum_mul]
  conv_rhs =>
    enter [2, x]
    rw [sum_comm]
  rw [sum_comm (f := fun x t => ∑ y, H t x y * f x * g y)]
  refine sum_congr rfl fun t _ => ?_
  simp [entry, ite_mul, mul_assoc]

/-- A common Gram representation survives taking independent products. -/
def gram (w : γ → ℝ) (A : α → γ → ℝ) (B : β → γ → ℝ) (x : α) (y : β) :=
  ∑ j, w j * A x j * B y j

def coord (A : α → γ → ℝ) (f : Vec n α → ℝ) (t : Vec n γ) :=
  ∑ x, (∏ i, A (x i) (t i)) * f x

theorem factor (w : γ → ℝ) (A : α → γ → ℝ) (B : β → γ → ℝ)
    (f : Vec n α → ℝ) (g : Vec n β → ℝ) :
    pair (gram w A B) f g =
      avg w (fun t => coord A f t * coord B g t) := by
  unfold pair gram avg coord
  simp_rw [Fintype.prod_sum, prod_mul_distrib, sum_mul]
  conv_lhs =>
    enter [2, x]
    rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun t _ => ?_
  simp only [mul_sum]
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring

def residual (w : γ → ℝ) (A : α → γ → ℝ) (B : β → γ → ℝ)
    (f : Vec n α → ℝ) (g : Vec n β → ℝ) :=
  avg w fun t => (coord A f t - coord B g t)^2

theorem residual_eq (w : γ → ℝ) (A : α → γ → ℝ) (B : β → γ → ℝ)
    (f : Vec n α → ℝ) (g : Vec n β → ℝ) :
    residual w A B f g =
      pair (gram w A A) f f + pair (gram w B B) g g - 2 * pair (gram w A B) f g := by
  rw [factor, factor, factor]
  unfold residual avg
  rw [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  exact sum_congr rfl fun t _ => by ring

end Third
