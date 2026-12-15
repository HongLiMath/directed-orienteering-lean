import Growth.Bank
open Finset
open scoped Classical
noncomputable section
namespace Multi.Stage
variable {X I : Type} [Fintype X] [DecidableEq X] [DecidableEq I]
  {P : Stage X I} [P.Valid] {R : Finset (Block X)} {D : Block X} {S : Finset X}

theorem Funded.extend (b : P.Funded R) (w : P.Winner R S) (j : D ∈ P.cheap S) :
    P.Funded (insert D R) := by
  obtain ⟨q,_,g⟩ := mem_filter.mp j
  have pp := b.keep _ w.whole (w.clients b.included) w.openSet
  refine ⟨insert_subset_iff.mpr ⟨q,b.included⟩,?_,?_⟩
  · intro T k
    have m := P.add_whole k
    by_cases i : (T ∩ D.nodes).Nonempty
    · obtain ⟨a,_⟩ := w.cross j k i
      obtain ⟨e,r⟩ := P.bill_cut w.whole a
      have f := b.safe _ (m.diff w.whole)
      rw [P.spend_more (w.fresh j) i,r,e]
      linarith only [g,pp,f]
    rw [P.spend_same i]
    exact b.safe T m
  intro T k x o
  have m := P.add_whole k
  by_cases i : (T ∩ D.nodes).Nonempty
  · obtain ⟨a,t⟩ := w.cross j k i
    obtain ⟨e,r⟩ := P.bill_cut w.whole a
    have f := b.keep _ (m.diff w.whole) (Subset.trans sdiff_subset x) (o.mono_left sdiff_subset)
    have s := w.survives m t x o
    rw [P.spend_more (w.fresh j) i,r,e]
    linarith only [g,pp,f,s]
  rw [P.spend_same i]
  exact b.keep T m x o

variable (P)
def grow : ℕ → Finset (Block X) → Finset (Block X)
  | 0,R => R
  | n+1,R =>
    match P.choose R with
    | none => R
    | some S =>
      match takeOne (P.cheap S) with
      | none => R
      | some D => grow n (insert D R)

structure Steady (P : Stage X I) (R : Finset (Block X)) : Prop extends Funded P R where
  fixed : ∀ S, P.choose R = some S → P.C.locked P.J P.U S

theorem grow_spec (n : ℕ) (b : P.Funded R) (k : P.U.card < n+R.card) :
    P.Steady (P.grow n R) := by
  induction n generalizing R with
  | zero => have t := card_le_card b.included; omega
  | succ n ih =>
    rw [grow]
    cases m : P.choose R with
    | none => exact ⟨b,by simp [m]⟩
    | some S =>
      dsimp only
      cases j : takeOne (P.cheap S) with
      | none =>
        refine ⟨b,?_⟩
        intro T e
        have u := Option.some.inj (m.symm.trans e)
        subst T
        intro D a t
        apply lt_of_not_ge
        intro v
        have d : D ∈ P.cheap S := mem_filter.mpr ⟨a,t,v⟩
        rw [take_none.mp j] at d
        exact notMem_empty _ d
      | some D =>
        have d := take_mem j
        have w := P.winner m
        have e := card_insert_of_notMem (w.fresh d)
        exact ih (b.extend w d) (by rw [e];omega)

def groups := P.grow (P.U.card+1) ∅

theorem groups_ok : P.Steady P.groups := P.grow_spec _ P.base (by simp)

end Multi.Stage
