import Growth.Apply
import Restore.Subtour

/-! General directed orienteering. This file verifies the approximation
and infeasibility guarantees without a rounding or solver hypothesis. -/
noncomputable section
namespace DirectedOP
variable {V : Type} [DecidableEq V]

def directed1200 (G : Graph V) (s t : V) (B : ℚ) (hb : 0 ≤ B) : Option (List V) :=
  MD.withCover Multi.subtour G s t B hb

theorem directed_none (G : Graph V) (s t : V) (B : ℚ) (hb : 0 ≤ B) :
    directed1200 G s t B hb = none ↔ ¬∃ o, G.feasible s t B o :=
  MD.withCover_infeasible _ _ _ _ _ _

theorem directed_spec (G : Graph V) (s t : V) (B : ℚ) (hb : 0 ≤ B) {xs : List V}
    (hz : directed1200 G s t B hb = some xs) :
    G.feasible s t B xs ∧
      ∀ o, G.feasible s t B o → G.gain s t o ≤ 1200 * G.gain s t xs :=
  MD.withCover_spec Multi.subtour_ok G s t B hb hz

/-- The computed answer reports infeasibility exactly or gives a walk
within budget, comparing its distinct prize with every feasible walk. -/
theorem directed_orienteering (G : Graph V) (s t : V) (B : ℚ) (hb : 0 ≤ B) :
    match directed1200 G s t B hb with
    | none => ¬∃ o, G.feasible s t B o
    | some xs => G.feasible s t B xs ∧
        ∀ o, G.feasible s t B o → G.gain s t o ≤ 1200 * G.gain s t xs := by
  cases k : directed1200 G s t B hb with
  | none => exact (directed_none G s t B hb).mp k
  | some xs => exact directed_spec G s t B hb k

theorem directed_returns (G : Graph V) (s t : V) (B : ℚ) (hb : 0 ≤ B)
    (h : ∃ o, G.feasible s t B o) :
    ∃ xs, directed1200 G s t B hb = some xs ∧ G.feasible s t B xs ∧
      ∀ o, G.feasible s t B o → G.gain s t o ≤ 1200 * G.gain s t xs := by
  cases k : directed1200 G s t B hb with
  | none => exact False.elim ((directed_none G s t B hb).mp k h)
  | some xs => exact ⟨xs,rfl,directed_spec G s t B hb k⟩

end DirectedOP
