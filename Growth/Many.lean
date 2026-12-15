import Growth.Finish
open Finset
open scoped Classical
noncomputable section
namespace Multi.Stage
variable {X I : Type} [Fintype X] [DecidableEq X] [DecidableEq I]
  {P : Stage X I} [P.Valid] {R : Finset (Block X)} {S : Finset X}

theorem Winner.many (w : P.Winner R S) (m : R ⊆ P.U) :
    1 < (touch P.H S).card ∧ P.group R S ∉ P.J := by
  obtain ⟨x,i⟩ := w.nonempty
  have g := w.clients m
  obtain ⟨A,j,k⟩ := P.cur.find (g i)
  have a : A ∈ touch P.H S := mem_filter.mpr ⟨j,x,mem_inter.mpr ⟨i,k⟩⟩
  have f := (P.left w.whole).contains a
  obtain ⟨D,d,⟨v,p⟩,y,t⟩ := P.good.progress A j (w.openSet.mono_left f)
  have u : D.nodes ⊆ S :=
    P.right w.whole D d ⟨v,mem_inter.mpr ⟨f (mem_inter.mp p).2,(mem_inter.mp p).1⟩⟩
  have l := u (mem_sdiff.mp t).1
  obtain ⟨B,b,c⟩ := P.cur.find (g l)
  have e : B ∈ touch P.H S := mem_filter.mpr ⟨b,y,mem_inter.mpr ⟨l,c⟩⟩
  have n : B ≠ A := fun z => (mem_sdiff.mp t).2 (z ▸ c)
  constructor
  · have r := card_lt_card (show {A} ⊂ touch P.H S from
      ⟨singleton_subset_iff.mpr a,fun q => n (mem_singleton.mp (q e))⟩)
    simpa using r
  intro r
  have s : S ⊆ A.nodes := P.cur.grows _ r A j ⟨x,mem_inter.mpr ⟨i,k⟩⟩
  exact (mem_sdiff.mp t).2 (s l)

def next (P : Stage X I) (R : Finset (Block X)) (S : Finset X) :=
  insert (P.group R S) (P.H \ touch P.H S)

theorem Winner.new (w : P.Winner R S) (m : R ⊆ P.U) :
    P.C.Tiling (P.next R S) ∧ (P.next R S).card < P.H.card ∧
    Coarser P.J (P.next R S) := by
  have a := P.left w.whole
  have r := a.clients_in (w.clients m) P.cur.toTiling
  have e : (P.group R S).nodes = area (touch P.H S) := r.symm
  obtain ⟨k,n⟩ := P.cur.change (touch_sub ..) (P.grouped m w) (show (P.group R S).nodes ⊆ area (touch P.H S) by rw [e])
  refine ⟨⟨k,Subset.antisymm k.inside ?_⟩,?_,?_⟩
  · intro x i
    obtain ⟨A,j,t⟩ := P.cur.find i
    by_cases b : A ∈ touch P.H S
    · exact in_area (mem_insert_self ..) (a.contains b t)
    exact in_area (mem_insert_of_mem (mem_sdiff.mpr ⟨j,b⟩)) t
  · have g := (w.many m).1
    have d := card_le_card (touch_sub P.H S)
    rw [next,card_insert_of_notMem n,card_sdiff_of_subset (touch_sub P.H S)]
    omega
  intro A i B j u
  rcases mem_insert.mp j with rfl|b
  · obtain ⟨x,p⟩ := u
    obtain ⟨t,h⟩ := mem_inter.mp p
    obtain ⟨D,g,f⟩ := P.cur.find ((P.init.ready _ i).internal.1 t)
    exact Subset.trans (P.cur.grows _ i _ g ⟨x,mem_inter.mpr ⟨t,f⟩⟩)
      (a D g ⟨x,mem_inter.mpr ⟨h,f⟩⟩)
  exact P.cur.grows _ i _ (mem_sdiff.mp b).1 u

end Multi.Stage
