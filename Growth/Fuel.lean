import Growth.Fill
import Growth.Overlap

open Finset
open scoped Classical
noncomputable section
namespace Multi.Core
variable {X I : Type} [Fintype X] [DecidableEq X] [DecidableEq I]
  {C : Core X I} {H : Finset (Block X)} {A : Block X}

def restarts (n : ℕ) := n * (2550*(n+1))^50

theorem Light.bounded (l : C.Light H) (h : C.Sound) (m : A ∈ H) :
    C.slack A ≤ 51/20 * C.extra := by
  unfold slack
  exact (sub_le_self _ (C.cost_nn h _)).trans
    ((C.budget_mono h (l.ready A m).internal.1).trans (C.budget_total h))

omit [DecidableEq I] in
theorem potential_nn (C : Core X I) (H : Finset (Block X)) : 0 ≤ C.potential H :=
  sum_nonneg fun _ _ => by positivity

theorem Light.upper (l : C.Light H) (h : C.Sound) :
    C.potential H ≤ (restarts (Fintype.card X):ℚ) * (C.floorPay / 50)^50 := by
  let n := Fintype.card X
  let r : ℚ := 51/20 * C.extra
  have a : C.potential H ≤ ∑ _ ∈ H, r^50 :=
    sum_le_sum fun _ m => pow_le_pow_left₀ (l.good _ m) (l.bounded h m) _
  rw [sum_const,nsmul_eq_mul] at a
  have t : C.potential H ≤ (n:ℚ) * r^50 :=
    a.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr l.size) (by positivity))
  have e : (2550 * ((n:ℚ)+1)) * (C.floorPay / 50) = r := by
    have f : 20 * ((n:ℚ)+1) * C.floorPay = C.extra := by
      unfold floorPay
      exact mul_div_cancel₀ _ (by positivity)
    unfold r
    linarith only [f]
  change _ ≤ (restarts n:ℚ) * _
  unfold restarts
  push_cast
  rw [mul_assoc,← mul_pow,e]
  exact t

end Multi.Core
