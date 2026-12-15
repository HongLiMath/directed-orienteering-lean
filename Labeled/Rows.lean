import Labeled.Model
open Finset
open scoped Classical
noncomputable section
namespace Multi.Lab
open PathTSP LP Exact
variable {E V : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  (P : Lab V E)

abbrev Key (V E : Type) := V ⊕ V ⊕ E ⊕ E
def limit := 1 + ∑ e, |P.hi e|
def basis (a e : E) : ℤ := if a=e then 1 else 0

def normal : Key V E → E → ℤ
  | .inl v => P.incidence v
  | .inr (.inl v) => fun e => -P.incidence v e
  | .inr (.inr (.inl a)) => fun e => -basis a e
  | .inr (.inr (.inr a)) => basis a

def rhs : Key V E → ℚ
  | .inl _ => 0
  | .inr (.inl _) => 0
  | .inr (.inr (.inl a)) => -(P.lo a / P.limit)
  | .inr (.inr (.inr a)) => P.hi a / P.limit

def constraints := univ.image fun i : Key V E => EqLP.row (P.normal i) (P.rhs i)
def program := tableLP P.constraints (width P.rhs) (width P.price) P.price
def raw := P.program.1.getD 0
def solve (e : E) := P.limit * P.raw e

omit [Fintype V] [DecidableEq V] [DecidableEq E] in
theorem limit_pos : 0 < P.limit := add_pos_of_pos_of_nonneg one_pos (sum_nonneg fun _ _ => abs_nonneg _)

omit [Fintype V] [DecidableEq V] [DecidableEq E] in
theorem upper (e : E) : P.hi e ≤ P.limit := by
  have t : |P.hi e| ≤ ∑ i, |P.hi i| :=
    single_le_sum (f:=fun i => |P.hi i|) (fun i _ => abs_nonneg _) (mem_univ e)
  exact ((le_abs_self _).trans t).trans (le_add_of_nonneg_left zero_le_one)

omit [Fintype V] [Fintype E] in
theorem small (k) (e) : |(P.normal k e:ℝ)| ≤ 1 := by
  have t (v : V) : |(P.incidence v e:ℝ)| ≤ 1 := by
    unfold incidence sign
    split_ifs <;> norm_num
  have s (a : E) : |(basis a e:ℝ)| ≤ 1 := by unfold basis; split <;> norm_num
  rcases k with v|v|a|a
  · exact t _
  · simpa [normal] using t v
  · simpa [normal] using s a
  exact s _

theorem bounds : Bounds P.constraints (width P.rhs) := by
  intro r h
  obtain ⟨i,_,rfl⟩ := mem_image.mp h
  exact (EqLP.small _ (P.small i)).up (le_sup (f:=fun j => bits (P.rhs j)) (mem_univ i))

theorem program_spec :
    P.program.1.map vector = ideal P.constraints (vector P.price) ∧
    P.program.2 ≤ solveWork (Fintype.card E)
      (inputSize (Fintype.card E) (width P.rhs) (width P.price)) P.constraints.card 0 :=
  tableLP_ok P.bounds (width_ok _)

theorem constraint_count : P.constraints.card ≤
    Fintype.card V + (Fintype.card V + (Fintype.card E + Fintype.card E)) := by
  refine card_image_le.trans ?_
  simp [Key]

omit [DecidableEq E] in
theorem row_test (a : E → ℤ) (b : ℚ) (z : E → ℝ) :
    (EqLP.row a b).score z ≤ 0 ↔ EqLP.eval a z ≤ (b:ℝ) := by
  have n : 0 < (b.den:ℝ) := by exact_mod_cast b.den_pos
  rw [EqLP.row_eq,sub_nonpos,Rat.cast_def,le_div_iff₀ n,mul_comm]

theorem test (z : E → ℝ) :
    Feas P.constraints z ↔
    Box z ∧ ∀ i, EqLP.eval (P.normal i) z ≤ (P.rhs i:ℝ) := by
  simp only [Feas,constraints,forall_mem_image,mem_univ,true_implies,row_test]

omit [Fintype V] in
theorem eval_lo (z : E → ℝ) (e : E) :
    EqLP.eval (P.normal (.inr (.inr (.inl e)))) z = -z e := by
  simp [EqLP.eval,normal,basis,ite_mul,neg_mul]

omit [Fintype V] in
theorem eval_hi (z : E → ℝ) (e : E) :
    EqLP.eval (P.normal (.inr (.inr (.inr e)))) z = z e := by
  simp [EqLP.eval,normal,basis,ite_mul]

omit [Fintype V] in
theorem eval_rev (z : E → ℝ) (v : V) :
    EqLP.eval (P.normal (.inr (.inl v))) z = -P.flux z v := by
  simp [EqLP.eval,normal,neg_mul,flux]

end Multi.Lab
