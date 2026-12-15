import Labeled.Deck
import Labeled.Zones
open Finset
open scoped Classical
noncomputable section
namespace Multi.Core
open PathTSP.Exact
variable {X I : Type} [Fintype X] [DecidableEq X] [DecidableEq I]
  {C : Core X I} {u v : X} {S T : Finset X} {i : I}
  {H : Finset (Block X)} {A : Block X}

def sheet (S : Finset X) (b : Bool) : Finset (Place X) := S ×ˢ {b}

@[simp] theorem on_sheet {x : X} {b c : Bool} :
    (x,b) ∈ sheet S c ↔ x ∈ S ∧ b=c := by simp only [sheet,mem_product,mem_singleton]

def large (C : Core X I) (H : Finset (Block X)) (A : Block X) :=
  A.nodes.filter fun x => 1/2 ≤ (C.deck H).through (x,true)

def region (C : Core X I) (H : Finset (Block X)) (A : H) : Finset (Place X) :=
  match takeOne (C.large H A) with
  | some x => {(x,true)}
  | none =>
    let S := C.peak H A
    if 1/2 ≤ (C.deck H).entry (sheet S true) then sheet S true else sheet S false

theorem Sound.loop (h : C.Sound) (H : Finset (Block X)) (l : Line X)
    (k : (direction l).1 = (direction l).2) : (C.deck H).mass l = 0 := by
  rcases l with (⟨u,v⟩|⟨u,v⟩)|x|x
  · simp [direction] at k
    subst v
    have z := (h.parts H (u,u)).2.trans (h.bounds _).2.2
    rw [h.loopless] at z
    exact le_antisymm z (h.lower_nn _ _)
  · simp [direction] at k
    subst v
    have z := (h.trim_le H (u,u)).trans (sub_le_self _ (h.lower_nn H (u,u)))
    rw [h.loopless] at z
    exact le_antisymm z (h.trim_nn _ _)
  · simp [direction] at k
  simp [direction] at k

theorem Sound.single_entry (h : C.Sound) (H : Finset (Block X)) (x : Place X) :
    (C.deck H).entry {x} = (C.deck H).through x := by
  unfold Track.entry Track.through inflow atPoint
  apply sum_congr rfl
  intro e _
  change (if cross {x} (direction e) then _ else _) =
    if (direction e).2 = x then _ else _
  by_cases j : (direction e).1 = x
  · by_cases k : (direction e).2 = x
    · simp [j,k,cross,h.loop H e (j.trans k.symm)]
    simp [cross,k]
  simp [cross,j]

theorem Sound.sheet_entry (h : C.Sound) (H : Finset (Block X)) (S : Finset X) (b : Bool) :
    cap (vector (if b then C.trim H else C.lower H)) S ≤
      ((C.deck H).entry (sheet S b):ℝ) := by
  have n (l) : 0 ≤ if cross (sheet S b) (direction l) then (C.deck H).mass l else 0 := by
    split
    · exact (h.deck_ok H).nn _
    exact le_rfl
  unfold Track.entry
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type,Rat.cast_add,Rat.cast_add]
  apply le_add_of_le_of_nonneg _ (Rat.cast_nonneg.mpr (sum_nonneg fun l _ => n (.inr l)))
  rw [cap,cutIn,sum_filter]
  cases b
  · apply le_add_of_le_of_nonneg _ (Rat.cast_nonneg.mpr (sum_nonneg fun l _ => n (.inl (.inr l))))
    rw [Rat.cast_sum]
    apply le_of_eq
    apply sum_congr rfl
    intro e _
    simp only [deck,direction,cross,on_sheet,Sum.elim_inl,vector,Bool.false_eq_true,
      if_false,and_true]
    split <;> simp
  apply le_add_of_nonneg_of_le (Rat.cast_nonneg.mpr (sum_nonneg fun l _ => n (.inl (.inl l))))
  rw [Rat.cast_sum]
  apply le_of_eq
  apply sum_congr rfl
  intro e _
  simp only [deck,direction,cross,on_sheet,Sum.elim_inl,Sum.elim_inr,vector,if_true,and_true]
  split <;> simp

end Multi.Core
