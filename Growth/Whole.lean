import Growth.Tiling
/-! Closed sets for families of blocks. -/
open Finset
open scoped Classical
noncomputable section
namespace Multi
variable {X I : Type} [Fintype X] [DecidableEq X] [DecidableEq I]
  {C : Core X I} {F G : Finset (Block X)} {A : Block X} {R S T : Finset X}

def Whole (F : Finset (Block X)) (S : Finset X) :=
  ∀ A ∈ F, (S ∩ A.nodes).Nonempty → A.nodes ⊆ S

theorem whole_all (F : Finset (Block X)) : Whole F univ := fun _ _ _ => subset_univ _
omit [Fintype X] in
theorem whole_empty (S : Finset X) : Whole ∅ S := by simp [Whole]

omit [Fintype X] in
theorem Whole.sub (h : Whole F S) (i : G ⊆ F) : Whole G S := fun _ m => h _ (i m)
omit [Fintype X] in
theorem Whole.contains (h : Whole F S) (a : A ∈ touch F S) : A.nodes ⊆ S :=
  h _ (mem_filter.mp a).1 (mem_filter.mp a).2

omit [Fintype X] in
theorem Whole.union (f : Whole F S) (g : Whole G S) : Whole (F ∪ G) S := by
  intro A m
  exact (mem_union.mp m).elim (f A) (g A)

omit [Fintype X] in
theorem Whole.diff (f : Whole F S) (g : Whole F T) : Whole F (S \ T) := by
  rintro A a ⟨v,m⟩
  obtain ⟨i,b⟩ := mem_inter.mp m
  obtain ⟨k,n⟩ := mem_sdiff.mp i
  intro x u
  exact mem_sdiff.mpr ⟨f A a ⟨v,mem_inter.mpr ⟨k,b⟩⟩ u,
    fun l => n (g A a ⟨x,mem_inter.mpr ⟨l,u⟩⟩ b)⟩

omit [Fintype X] in
theorem Whole.inter (f : Whole F S) (g : Whole F T) : Whole F (S ∩ T) := by
  rintro A a ⟨v,m⟩
  obtain ⟨i,b⟩ := mem_inter.mp m
  obtain ⟨k,n⟩ := mem_inter.mp i
  exact subset_inter (f _ a ⟨v,mem_inter.mpr ⟨k,b⟩⟩) (g _ a ⟨v,mem_inter.mpr ⟨n,b⟩⟩)

theorem Whole.sum_split (m : Whole F T) (i : T ⊆ S) (p : Block X → ℚ) :
    ∑ A ∈ touch F S, p A =
    (∑ A ∈ touch F T, p A) + ∑ A ∈ touch F (S \ T), p A := by
  have e : touch F S = touch F T ∪ touch F (S \ T) := by
    ext A
    constructor
    · intro a
      obtain ⟨k,v,h⟩ := mem_filter.mp a
      obtain ⟨g,n⟩ := mem_inter.mp h
      by_cases c : v ∈ T
      · exact mem_union_left _ (mem_filter.mpr ⟨k,v,mem_inter.mpr ⟨c,n⟩⟩)
      exact mem_union_right _ (mem_filter.mpr ⟨k,v,mem_inter.mpr ⟨mem_sdiff.mpr ⟨g,c⟩,n⟩⟩)
    intro a
    rcases mem_union.mp a with k|k
    · obtain ⟨g,v,h⟩ := mem_filter.mp k
      exact mem_filter.mpr ⟨g,v,mem_inter.mpr ⟨i (mem_inter.mp h).1,(mem_inter.mp h).2⟩⟩
    obtain ⟨g,v,h⟩ := mem_filter.mp k
    exact mem_filter.mpr ⟨g,v,mem_inter.mpr
      ⟨(mem_sdiff.mp (mem_inter.mp h).1).1,(mem_inter.mp h).2⟩⟩
  rw [e,sum_union]
  apply disjoint_left.mpr
  intro A a b
  obtain ⟨v,g⟩ := (mem_filter.mp b).2
  exact (mem_sdiff.mp (mem_inter.mp g).1).2 (m.contains a (mem_inter.mp g).2)

theorem touch_all (n : ∀ A ∈ F, A.nodes.Nonempty) : touch F univ = F := by
  apply Subset.antisymm (filter_subset ..)
  intro A m
  exact mem_filter.mpr ⟨m,by simpa using n A m⟩

theorem Whole.clients_in (h : Whole F S) (m : S ⊆ C.clients) (k : C.Tiling F) :
    area (touch F S) = S := by
  refine Subset.antisymm ?_ (k.touched m)
  intro v b
  obtain ⟨A,i,g⟩ := mem_biUnion.mp b
  exact h.contains i g

end Multi
