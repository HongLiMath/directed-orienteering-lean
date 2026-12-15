import Labeled.Peak
/-! Cancelling upper cycles internal to the current blocks. -/
open Finset
open scoped Classical
noncomputable section
namespace Multi.Core
open PathTSP.Exact
variable {X I : Type} [Fintype X] [DecidableEq X] [DecidableEq I]
  {C : Core X I} {u v : X} {S T : Finset X} {i : I}
  {H : Finset (Block X)} {A : Block X}

def inside (H : Finset (Block X)) (e : Edge X) :=
  ∃ A ∈ H, e.1 ∈ A.nodes ∧ e.2 ∈ A.nodes
def saved (C : Core X I) (H : Finset (Block X)) : Lab X (Edge X) where
  atEdge := id
  lo := fun _ => 0
  hi := fun e => if inside H e then C.upper H e else 0
  price := fun _ => -1
def trim (C : Core X I) (H : Finset (Block X)) (e : Edge X) :=
  C.upper H e - (C.saved H).solve e

theorem Sound.savings (h : C.Sound) (H : Finset (Block X)) :
    (C.saved H).Matched (vector (C.saved H).solve) := by
  have k : (C.saved H).Sane := by
    refine ⟨fun _ => le_refl _,fun e => ?_⟩
    simp only [saved]
    split
    · exact h.upper_nn _ _
    exact le_rfl
  refine Lab.solve_ok k ⟨0,fun e => ?_,fun e => ?_,?_⟩
  · simp [saved]
  · exact Rat.cast_nonneg.mpr (k.nn_hi _)
  intro v
  simp [Lab.flux]

theorem Sound.savings_bal (h : C.Sound) (H : Finset (Block X)) :
    circ (vector (C.saved H).solve) := (h.savings H).minimum.valid.balanced

theorem Sound.rebate (h : C.Sound) (H : Finset (Block X)) (e : Edge X) :
    0 ≤ (C.saved H).solve e ∧ (C.saved H).solve e ≤ C.upper H e ∧
      (0 < (C.saved H).solve e → inside H e) := by
  have a := (h.savings H).minimum.valid
  have k : (C.saved H).solve e ≤ (C.saved H).hi e := Rat.cast_le.mp (a.hi e)
  refine ⟨Rat.cast_le.mp (a.lo e),?_,?_⟩
  · apply k.trans
    simp only [saved]
    split
    · exact le_rfl
    exact h.upper_nn H e
  intro m
  by_contra n
  exact m.not_ge (by simpa [saved,n] using k)

theorem Sound.trim_nn (h : C.Sound) (H : Finset (Block X)) (e : Edge X) :
    0 ≤ C.trim H e := sub_nonneg.mpr (h.rebate H e).2.1

theorem Sound.trim_le (h : C.Sound) (H : Finset (Block X)) (e : Edge X) :
    C.trim H e ≤ C.upper H e := sub_le_self _ (h.rebate H e).1

theorem Sound.rising (h : C.Sound) (H : Finset (Block X)) :
    ∃ q : X → ℝ, ∀ e, inside H e → 0 < C.trim H e → q e.1 < q e.2 := by
  obtain ⟨p,b⟩ := (h.savings H).dual
  refine ⟨fun v => -p v,fun e i m => ?_⟩
  have l : (C.saved H).solve e < (C.saved H).hi e := by
    simpa [saved,i] using (sub_pos.mp m : (C.saved H).solve e < C.upper H e)
  have k := b.left e (Rat.cast_lt.mpr l)
  simp only [saved,id_eq,diff,Rat.cast_neg,Rat.cast_one] at k
  linarith

theorem Sound.no_change (h : C.Sound) (t : C.Tiling H) (i : A ∈ H)
    {e : Edge X} (g : cross (C.peak H A) e) : C.trim H e = C.upper H e := by
  rw [trim,sub_eq_self]
  by_contra n
  have b := h.rebate H e
  have a := b.1.lt_of_ne (Ne.symm n)
  obtain ⟨B,j,k,l⟩ := b.2.2 a
  have f := t.sep B j A i ⟨e.2,mem_inter.mpr ⟨l,C.peak_sub H A g.2⟩⟩
  exact peak_enter t i g (a.trans_le b.2.1) (f ▸ k)

theorem Sound.peak_cap (h : C.Sound) (t : C.Tiling H) (i : A ∈ H) :
    1 ≤ cap (vector (C.lower H)) (C.peak H A) +
      cap (vector (C.trim H)) (C.peak H A) := by
  have a := t.ready _ i
  refine (h.feasible.2.2.2 _ (C.peak_live H a.nonempty)
    (Subset.trans (C.peak_sub H A) a.internal.1)).trans_eq ?_
  rw [cap,cap,cap,← sum_add_distrib]
  apply sum_congr rfl
  intro e j
  simp [vector,h.no_change t i (mem_filter.mp j).2,upper]

end Multi.Core
