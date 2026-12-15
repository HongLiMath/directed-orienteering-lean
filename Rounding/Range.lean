import Rounding.Potential
import Rounding.Dual
open Finset
open scoped Classical
noncomputable section
namespace Multi
open Farkas
variable {V : Type} [Fintype V] {A : Finset (Edge V)} {U : Finset V}
  {x w : Weights V} {y : Weight V}

def budget (w x : Weights V) : ℝ := (∑ e, w e) + mix w x + 1
def radix (w x : Weights V) : ℝ := ((Fintype.card V:ℝ)+1) * budget w x

theorem mix_nonneg (p : ∀ e, 0 ≤ w e) (q : ∀ e, 0 ≤ x e) : 0 ≤ mix w x :=
  sum_nonneg fun e _ => mul_nonneg (p e) (q e)

theorem budget_pos (p : ∀ e, 0 ≤ w e) (q : ∀ e, 0 ≤ x e) : 0 < budget w x :=
  add_pos_of_nonneg_of_pos (add_nonneg (sum_nonneg fun i _ => p i)
    (mix_nonneg p q)) zero_lt_one

theorem radix_pos (p : ∀ e, 0 ≤ w e) (q : ∀ e, 0 ≤ x e) : 0 < radix w x :=
  mul_pos (by positivity) (budget_pos p q)

theorem toll_bounds (p : ∀ S, 0 ≤ y S) (e : Edge V) :
    0 ≤ toll y e ∧ toll y e ≤ ∑ S, y S := by
  constructor
  · apply sum_nonneg
    intro S _
    exact mul_nonneg (p S) (by unfold entry;split <;> simp)
  apply sum_le_sum
  intro S _
  rw [entry]
  split <;> simp [p S]

theorem Price.finite_scale [DecidableEq V] (a : Adm A U x) (p : ∀ e, 0 ≤ w e) (h : Price U w x y) :
    (∀ S, y S ≤ radix w x) ∧
    ∃ f : V → ℝ, (∀ i, 0 ≤ f i ∧ f i ≤ radix w x) ∧
      ∀ e, 0 < x e → w e = diff f e + toll y e := by
  have k := budget_pos p a.1
  have q := price_total h a
  have z : (∑ S, y S) ≤ budget w x := by
    unfold budget
    linarith [show 0 ≤ ∑ e, w e from sum_nonneg fun i _ => p i]
  have m : radix w x = (Fintype.card V:ℝ) * budget w x + budget w x := by
    rw [radix,add_mul,one_mul]
  have b : 0 ≤ (Fintype.card V:ℝ) * budget w x := mul_nonneg (Nat.cast_nonneg _) k.le
  refine ⟨fun S => ?_,?_⟩
  · have t := single_le_sum (f:=y) (fun i _ => h.nn i) (mem_univ S)
    linarith
  obtain ⟨f,g⟩ := h.linear
  obtain ⟨r,i,l⟩ := spread f k.le
  refine ⟨r,fun v => ⟨(i v).1,(i v).2.trans (by linarith)⟩,fun e o => ?_⟩
  have u := single_le_sum (f:=w) (fun j _ => p j) (mem_univ e)
  have t : w e ≤ budget w x := by
    unfold budget
    linarith [mix_nonneg p a.1]
  have v := g e o
  have s := toll_bounds h.nn e
  have d : |diff f e| ≤ budget w x := by
    rw [abs_le]
    constructor <;> linarith [s.1,s.2,p e]
  have j : diff r e = diff f e := l _ _ d
  rw [j,← v]

end Multi
