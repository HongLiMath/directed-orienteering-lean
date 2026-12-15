import Rounding.Sound

/-! Quotient distances. Charge a child's diameter on exit so the next
path may start with a credit for the sets containing the arrival vertex. -/
open Finset
open scoped Classical
noncomputable section
namespace Multi
open PathTSP.Exact Farkas

variable {X V I : Type} [Fintype X] [DecidableEq X] [Fintype V] [DecidableEq V]
def gate (S : Finset X) (x y : X) : ℚ := if x ∉ S ∧ y ∈ S then 1 else 0
omit [Fintype X] in
theorem gate_nn (S : Finset X) (x y : X) : 0 ≤ gate S x y := by
  unfold gate; split <;> simp

omit [Fintype X] in
theorem gate_tri (S : Finset X) (x y z : X) : gate S x z ≤ gate S x y + gate S y z := by
  by_cases a : x ∈ S <;> by_cases b : y ∈ S <;> by_cases c : z ∈ S <;> norm_num [gate,a,b,c]

theorem gate_rev (S : Finset X) (x y z : X) : gate S z x ≤ gate S y x + gate S z y := by
  rw [add_comm];exact gate_tri ..

theorem sum_tri {F : Finset I} {w : I → ℚ} {f g h : I → ℚ}
    (p : ∀ i, 0 ≤ w i) (a : ∀ i, f i ≤ g i + h i) :
    ∑ i ∈ F, w i * f i ≤ (∑ i ∈ F, w i * g i) + ∑ i ∈ F, w i * h i := by
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro i _
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (a i) (p i)

namespace Site
variable (P : Site V) [P.Valid]

def entryFee (a b : P.Tile) := ∑ S ∈ P.main, P.y S * gate (P.port S) a b
def exitFee (a b : P.Tile) := ∑ S ∈ P.K, P.D S * gate (P.port S) b a
def outerFee (a b : P.Tile) := P.boundary * gate P.live a b
def bill (a b : P.Tile) := P.entryFee a b + P.exitFee a b + P.outerFee a b

theorem boundary_nn : 0 ≤ P.boundary := by
  unfold boundary; split
  · exact P.Dnn _
  exact le_rfl

theorem entry_nn (a b : P.Tile) : 0 ≤ P.entryFee a b :=
  sum_nonneg fun i _ => mul_nonneg (P.lm.nn i) (gate_nn ..)

theorem exit_nn (a b : P.Tile) : 0 ≤ P.exitFee a b :=
  sum_nonneg fun _ _ => mul_nonneg (P.Dnn _) (gate_nn ..)

theorem outer_nn (a b : P.Tile) : 0 ≤ P.outerFee a b :=
  mul_nonneg P.boundary_nn (gate_nn ..)

theorem bill_nn (a b : P.Tile) : 0 ≤ P.bill a b :=
  add_nonneg (add_nonneg (P.entry_nn a b) (P.exit_nn a b)) (P.outer_nn a b)

theorem bill_diag (a : P.Tile) : P.bill a a = 0 := by
  simp [bill,entryFee,exitFee,outerFee,gate]

theorem bill_triangle (a b c : P.Tile) : P.bill a c ≤ P.bill a b + P.bill b c := by
  have e : P.entryFee a c ≤ P.entryFee a b + P.entryFee b c :=
    sum_tri P.lm.nn (fun i => gate_tri (P.port i) a b c)
  have d : P.exitFee a c ≤ P.exitFee a b + P.exitFee b c :=
    sum_tri P.Dnn (fun i => gate_rev (P.port i) a b c)
  have o : P.outerFee a c ≤ P.outerFee a b + P.outerFee b c := by
    unfold outerFee
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (gate_tri ..) P.boundary_nn
  unfold bill
  linarith

def metric : DirectedOP.Instance P.Tile where
  vertices := univ.toList
  once := nodup_toList _
  complete := fun _ => mem_toList.mpr (mem_univ _)
  d := P.bill
  diag := P.bill_diag
  nonneg := P.bill_nn
  triangle := P.bill_triangle
  w := fun _ => 0
  positive := fun _ => le_rfl

end Site
end Multi
