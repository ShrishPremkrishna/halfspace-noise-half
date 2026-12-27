import Challenge
import Third.Tensor

/-! # The binary and ternary one-coordinate vectors -/
noncomputable section
namespace Third
open Finset
variable {n : ℕ}

def bit (x : Bool) : ℝ := if x then 1 else -1

/-- Row 0 is the zero letter, rows 1 and 2 are the positive and negative letters. -/
def val : Fin 3 → ℝ := ![0,1,-1]
def flip : Fin 3 → Fin 3 := ![0,2,1]

def w : Fin 3 → ℝ := ![1,2,1]
def X (x : Bool) : Fin 3 → ℝ := ![1/2, bit x / 4, 0]
def Z (z : Fin 3) : Fin 3 → ℝ :=
  ![if z = 0 then 3/4 else 1/8, val z / 8, if z = 0 then -1/4 else 1/8]

lemma w_nonneg (i : Fin 3) : 0 ≤ w i := by fin_cases i <;> norm_num [w]

lemma gram_X (x y : Bool) :
    gram w X X x y = 1/4 * (1 + 1/2 * bit x * bit y) := by
  simp [gram, X, w, Fin.sum_univ_succ]
  ring

lemma product_X (x y : Vec n Bool) :
    ∏ i, gram w X X (x i) (y i) =
      ∑ A : Finset (Fin n), (1/2 : ℝ)^A.card / (2^n)^2 *
        (∏ i ∈ A, bit (x i)) * ∏ i ∈ A, bit (y i) := by
  simp_rw [gram_X]
  rw [prod_mul_distrib, prod_one_add, prod_const, card_univ, Fintype.card_fin,
    powerset_univ, mul_sum]
  refine sum_congr rfl fun A _ => ?_
  rw [prod_mul_distrib, prod_mul_distrib, prod_const]
  rw [← pow_mul, mul_comm n, pow_mul, show (4:ℝ) = 2^2 by norm_num, one_div, inv_pow]
  ring

theorem stability_pair (f : Vec n Bool → ℝ) :
    ThirdChallenge.stability f = pair (gram w X X) f f := by
  unfold pair ThirdChallenge.stability
  simp_rw [product_X, sum_mul]
  conv_rhs =>
    enter [2,x]
    rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun A _ => ?_
  simp only [div_pow, sq]
  simp only [sum_mul, div_eq_mul_inv, mul_sum]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  simp only [bit]
  ring

/-- A random pair of bits differing one quarter of the time. -/
def p (t : Bool × Bool) : ℝ := if t.1 = t.2 then 3/8 else 1/8
def diff (t : Bool × Bool) : Fin 3 := if t.1 = t.2 then 0 else if t.1 then 1 else 2

lemma p_sum : ∑ t, p t = 1 := by norm_num [p, Fintype.sum_prod_type, Fintype.sum_bool]
lemma diff_val (t : Bool × Bool) : val (diff t) = (bit t.1 - bit t.2)/2 := by
  rcases t with ⟨x,y⟩; cases x <;> cases y <;> norm_num [diff, val, bit]

theorem pair_xx (f : Vec n Bool → ℝ) :
    avg p (fun t => f (Prod.fst ∘ t) * f (Prod.snd ∘ t)) = ThirdChallenge.stability f := by
  rw [stability_pair]
  apply push
  intro x y
  cases x <;> cases y <;> norm_num [p, gram_X, bit, Fintype.sum_prod_type, Fintype.sum_bool]

theorem pair_xz (f : Vec n Bool → ℝ) (g : Vec n (Fin 3) → ℝ) :
    avg p (fun t => f (Prod.fst ∘ t) * g (diff ∘ t)) = pair (gram w X Z) f g := by
  apply push
  intro x y
  cases x <;> fin_cases y <;>
    norm_num [p, diff, gram, X, Z, val, bit, w, Fin.sum_univ_succ, Fintype.sum_prod_type,
      Fintype.sum_bool]

theorem pair_yz (f : Vec n Bool → ℝ) (g : Vec n (Fin 3) → ℝ) :
    avg p (fun t => f (Prod.snd ∘ t) * g (flip ∘ diff ∘ t)) = pair (gram w X Z) f g := by
  apply push p Prod.snd (flip ∘ diff)
  intro x y
  cases x <;> fin_cases y <;>
    norm_num [p, diff, flip, gram, X, Z, val, bit, w, Fin.sum_univ_succ, Fintype.sum_prod_type,
      Fintype.sum_bool]

end Third
