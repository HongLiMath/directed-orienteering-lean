import Rounding.Core
import Rounding.Network
import Rounding.Diameter

/-! Rational costs and vertex budgets in a vertebrate instance. -/
open Finset
open scoped Classical
noncomputable section
namespace Multi
open PathTSP.Exact

variable {X I J : Type} [Fintype X] [DecidableEq X] [DecidableEq I]

def visitsIn (z : Copies X) (S : Finset X) : ℕ := ∑ e ∈ cutIn S, z e
omit [DecidableEq X] in
theorem hits_nat (z : Copies X) (S : Finset X) : (visitsIn z S:ℝ) = hits z S := by
  simp [hits,cap,liftNat,visitsIn]

namespace Core
variable (C : Core X I)
def cost (z : Copies X) := ∑ i ∈ C.index, C.price i * (visitsIn z (C.part i):ℚ)

omit [DecidableEq I] in
theorem cost_real (z : Copies X) : (C.cost z:ℝ) = C.spent z := by
  simp [cost,spent,hits_nat]

omit [DecidableEq X] [DecidableEq I] in
@[simp] theorem cost_zero : C.cost 0 = 0 := by simp [cost,visitsIn]
omit [DecidableEq X] [DecidableEq I] in
@[simp] theorem cost_add (z r : Copies X) : C.cost (z+r) = C.cost z + C.cost r := by
  simp [cost,visitsIn,sum_add_distrib,mul_add]

theorem cost_sum (F : Finset J) (f : J → Copies X) :
    C.cost (∑ j ∈ F, f j) = ∑ j ∈ F, C.cost (f j) := by
  induction F using Finset.induction_on with
  | empty => simp
  | @insert i F k ih => rw [sum_insert k,sum_insert k,cost_add,ih]

omit [DecidableEq I] in
theorem cost_nn (h : C.Sound) (z : Copies X) : 0 ≤ C.cost z :=
  sum_nonneg fun i m => mul_nonneg (h.nn i m) (Nat.cast_nonneg _)

def weight (v : X) := ∑ i ∈ C.loose, if v ∈ C.part i then C.price i else 0
def volume (S : Finset X) := ∑ v ∈ S, C.weight v
def floorPay := C.extra / (20 * ((Fintype.card X:ℚ) + 1))
def pay (v : X) := 5 / 2 * C.weight v + C.floorPay
def budget (S : Finset X) := ∑ v ∈ S, C.pay v

omit [DecidableEq I] in
theorem loose_client {i} (m : i ∈ C.loose) : C.part i ⊆ C.clients := by
  intro v a
  exact mem_sdiff.mpr ⟨mem_univ _,fun b => (mem_filter.mp m).2 ⟨v,mem_inter.mpr ⟨b,a⟩⟩⟩

omit [DecidableEq I] in
theorem extra_nn (h : C.Sound) : 0 ≤ C.extra :=
  sum_nonneg fun i m => h.nn i (mem_filter.mp m).1

omit [DecidableEq I] in
theorem weight_nn (h : C.Sound) (v : X) : 0 ≤ C.weight v := by
  apply sum_nonneg
  intro i m
  split
  · exact h.nn i (mem_filter.mp m).1
  exact le_rfl

theorem all_weight (h : C.Sound) : C.volume C.clients = C.extra := by
  unfold volume weight
  rw [sum_comm]
  apply sum_congr rfl
  intro i m
  obtain ⟨v,a⟩ := card_eq_one.mp (h.backbone i m)
  have b : v ∈ C.clients := C.loose_client m (by simp [a])
  simp [a,b]

theorem floor_nn (h : C.Sound) : 0 ≤ C.floorPay :=
  div_nonneg (C.extra_nn h) (by positivity)

theorem pay_le (h : C.Sound) (v : X) : C.floorPay ≤ C.pay v :=
  le_add_of_nonneg_left (mul_nonneg (by norm_num) (C.weight_nn h v))

theorem pay_nn (h : C.Sound) (v : X) : 0 ≤ C.pay v := (C.floor_nn h).trans (C.pay_le h v)

theorem budget_ge (h : C.Sound) (S : Finset X) : 5 / 2 * C.volume S ≤ C.budget S := by
  rw [volume,mul_sum]
  exact sum_le_sum fun _ _ => le_add_of_nonneg_right (C.floor_nn h)

theorem budget_total (h : C.Sound) : C.budget C.clients ≤ 51 / 20 * C.extra := by
  have n : (C.clients.card:ℚ) ≤ (Fintype.card X:ℚ) + 1 :=
    (Nat.cast_le.mpr (card_le_univ _)).trans (le_add_of_nonneg_right zero_le_one)
  have f : 20 * ((Fintype.card X:ℚ)+1) * C.floorPay = C.extra := by
    unfold floorPay
    exact mul_div_cancel₀ _ (by positivity)
  unfold budget pay
  rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul]
  have a : (∑ x ∈ C.clients, C.weight x) = C.extra := C.all_weight h
  rw [a]
  linarith only [f,mul_le_mul_of_nonneg_right n (C.floor_nn h)]

end Core
end Multi
