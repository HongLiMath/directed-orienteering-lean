import Rounding.Sound
/-! The recursive bound, in the entering-cut convention. -/
open Finset
open scoped Classical
noncomputable section
namespace Multi.Site
open Frame
variable {V : Type} [Fintype V] [DecidableEq V] (P : Site V) [P.Valid]

def back := if P.W ∈ P.L then Nice.tour P.q P.L P.y P.W else 0

theorem back_info : onSet P.W P.q P.back ∧ circ (liftNat P.back) ∧
    (P.W ∈ P.L → Joins P.B P.back) ∧ fare P.y P.back ≤ 2 * (P.boundary:ℝ) ∧
    P.boundary ≤ mass P.y P.M := by
  by_cases k : P.W ∈ P.L
  · have e : P.B = Nice.spine P.q P.L P.y P.W := by
      rcases P.mode with ⟨r,_⟩|⟨_,r⟩
      · exact False.elim (no_whole P.lm (r ▸ k))
      exact r
    obtain ⟨a,b,c,d⟩ := Nice.tour_spec P.lm k
    rw [back,if_pos k,boundary,if_pos k,M,e]
    exact ⟨a,b,fun _ => c,d,(Nice.spine_spec P.lm k).2.2⟩
  rw [back,if_neg k,boundary,if_neg k,fare_zero,Rat.cast_zero,mul_zero]
  exact ⟨by simp [onSet],fun v => net_zero v,fun h => (k h).elim,le_rfl,mass_nn P.lm _⟩

def allowance (S : Finset V) :=
  15 * (mass P.y (inner P.L S):ℝ) - 9 * (P.D S:ℝ)

theorem kids_budget :
    (∑ S ∈ P.K, (9 * ((P.y S + P.D S:ℚ):ℝ) + P.allowance S)) ≤
      15 * ((∑ S ∈ P.K, (P.y S + mass P.y (inner P.L S)):ℚ):ℝ) := by
  rw [Rat.cast_sum,mul_sum]
  apply sum_le_sum
  intro S _
  have j : 0 ≤ (P.y S:ℝ) := by exact_mod_cast P.lm.nn S
  rw [allowance,Rat.cast_add,Rat.cast_add]
  linarith

theorem limit {z : Copies V} {f : Finset V → Copies V}
    (a : fare P.y z ≤ 2 * (P.small.full:ℝ) + 7 * (P.small.extra:ℝ))
    (b : ∀ S ∈ P.K, fare P.y (f S) ≤ P.allowance S) :
    fare P.y z + (∑ S ∈ P.K, fare P.y (f S)) + fare P.y P.back + 9 * (P.boundary:ℝ) ≤
      15 * (mass P.y P.F:ℝ) := by
  have j := sum_le_sum b
  have h := P.kids_budget
  have g : mass P.y P.F = mass P.y P.M +
      ∑ S ∈ P.K, (P.y S + mass P.y (inner P.L S)) := partition P.lm P.W P.B
  have k := P.back_info.2.2.2
  have i : (P.boundary:ℝ) ≤ (mass P.y P.M:ℝ) := Rat.cast_le.mpr k.2
  rw [P.costs.1,P.costs.2,Rat.cast_add,Rat.cast_add] at a
  rw [sum_add_distrib,← mul_sum,← Rat.cast_sum] at h
  rw [g,Rat.cast_add]
  linarith only [a,h,k.1,i,j]

end Multi.Site
