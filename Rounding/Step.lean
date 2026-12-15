import Rounding.Transit
open Finset
open scoped Classical
noncomputable section
namespace Multi.Site
open Frame
variable {V : Type} [Fintype V] [DecidableEq V] (P : Site V) [P.Valid]
  {v w t : V} {a b : P.Tile}

def Position (a : P.Tile) (v : V) := v ∈ P.W ∧ (a ∈ P.live → P.proj v = a)

def step (a b : P.Tile) (v : V) : V × Copies V :=
  if b ∉ P.live ∨ a = b then (v,0) else
    let e := P.pick a b v
    if a ∈ P.live then (e.2,P.repair v e.1 + unit e.1 e.2)
    else (e.2,Nice.walk P.q P.L v e.2)

theorem inner_step (i : v ∈ P.W) (j : w ∈ P.W) (m : P.proj t = P.proj v)
    (n : P.proj v ≠ P.proj w) (p : 0 < P.q (t,w)) :
    Link P.q P.W v w (P.repair v t + unit t w) ∧
    fare P.y (P.repair v t + unit t w) + P.credit v ≤
      (P.bill (P.proj v) (P.proj w):ℝ) + P.credit w := by
  have h := P.live_iff.mp (show P.proj t ∈ P.live from m.symm ▸ P.live_iff.mpr i)
  obtain ⟨l,c⟩ := P.repair_spec i m n
  refine ⟨l.add (unit_link h j (.inr p)),?_⟩
  have g := P.step_bound h j p
  rw [m] at g
  have k : 0 ≤ (P.outerFee (P.proj v) (P.proj w):ℝ) := by exact_mod_cast P.outer_nn _ _
  rw [fare_add,bill,Rat.cast_add,Rat.cast_add]
  linarith

theorem outer_step (i : v ∈ P.W) (j : w ∈ P.W) (o : a ∉ P.live) :
    Link P.q P.W v w (Nice.walk P.q P.L v w) ∧
    fare P.y (Nice.walk P.q P.L v w) + P.credit v ≤
      (P.bill a (P.proj w):ℝ) + P.credit w := by
  have h : P.W ∈ P.L := by
    rcases P.mode with ⟨r,_⟩|⟨r,_⟩
    · obtain ⟨u,rfl⟩ := P.onto a
      exact False.elim (o (P.live_iff.mpr (by simp [r])))
    exact r
  refine ⟨Nice.nice_link P.lm h i j,?_⟩
  have s : P.D P.W ≤ P.bill a (P.proj w) := by
    have e : P.outerFee a (P.proj w) = P.D P.W := by
      simp [outerFee,boundary,h,gate,o,P.live_iff.mpr j]
    unfold bill
    rw [e]
    exact le_add_of_nonneg_left (add_nonneg (P.entry_nn ..) (P.exit_nn ..))
  refine (add_le_add le_rfl (Rat.cast_le.mpr (P.credit_le v))).trans ?_
  exact (Nice.walk_cost P.lm h i j).trans
    ((Rat.cast_le.mpr s).trans (le_add_of_nonneg_right (by exact_mod_cast P.credit_nn w)))

theorem step_spec (pos : P.Position a v) (m : a = b ∨ 0 < P.small.flow (a,b)) :
    let r := P.step a b v
    P.Position b r.1 ∧ Link P.q P.W v r.1 r.2 ∧
      fare P.y r.2 + P.credit v ≤ (P.bill a b:ℝ) + P.credit r.1 := by
  unfold step
  split
  · rename_i k
    refine ⟨⟨pos.1,?_⟩,Link.idle ..,?_⟩
    · intro i
      have e := k.resolve_left (not_not.mpr i)
      subst b
      exact pos.2 i
    dsimp only
    rw [fare_zero]
    exact add_le_add (by exact_mod_cast P.bill_nn a b) le_rfl
  rename_i k
  push_neg at k
  let e := P.pick a b v
  obtain ⟨f,g,p⟩ := P.pick_spec (m.resolve_left k.2) v
  have j := P.live_iff.mp (show P.proj e.2 ∈ P.live by rw [show P.proj e.2 = b from g]; exact k.1)
  dsimp only
  split
  · rename_i i
    have r := pos.2 i
    have u : P.proj v ≠ P.proj e.2 := by rw [r,show P.proj e.2 = b from g]; exact k.2
    refine ⟨⟨j,fun _ => g⟩,?_⟩
    have a1 := P.inner_step pos.1 j (show P.proj e.1 = P.proj v from f.trans r.symm) u p
    rw [r,show P.proj e.2 = b from g] at a1
    exact a1
  rename_i i
  refine ⟨⟨j,fun _ => g⟩,?_⟩
  have a1 := P.outer_step pos.1 j i
  rw [show P.proj e.2 = b from g] at a1
  exact a1

end Multi.Site
