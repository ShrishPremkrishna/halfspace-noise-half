import Third.Kernel

/-! Two-bit parity violates the unrestricted Boolean analogue. -/
namespace Third
open Finset
noncomputable section

def parity {n : ℕ} (x : Vec n Bool) := ∏ i, bit (x i)

lemma parity_value {n : ℕ} (x : Vec n Bool) : |parity x| = 1 := by
  have h (b : Bool) : |bit b| = 1 := by cases b <;> simp [bit]
  simp [parity, abs_prod, h]

theorem stability_parity (n : ℕ) :
    ThirdChallenge.stability (parity (n := n)) = (1/2 : ℝ)^n := by
  rw [← pair_xx]
  let u (t : Bool × Bool) := p t * (bit t.1 * bit t.2)
  have e : ∑ t, u t = 1/2 := by norm_num [u, p, bit, Fintype.sum_prod_type, Fintype.sum_bool]
  calc
    _ = ∑ t : Vec n (Bool × Bool), ∏ i, u (t i) := by
      simp only [avg, parity, u, prod_mul_distrib, Function.comp_apply]
    _ = _ := by rw [← Fintype.prod_sum (fun (_ : Fin n) t => u t)]; simp [e]

theorem not_all_boolean :
    ¬ ∀ (n : ℕ) (f : Vec n Bool → ℝ), (∀ x, |f x| = 1) →
      1/3 < ThirdChallenge.stability f := by
  intro h
  have := h 2 parity parity_value
  rw [stability_parity] at this
  norm_num at this

#print axioms not_all_boolean
end
end Third
