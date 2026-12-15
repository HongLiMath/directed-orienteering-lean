import Growth.Tiling
open Finset
open scoped Classical
noncomputable section
namespace Multi.Core
variable {X I : Type} [Fintype X] [DecidableEq X] [DecidableEq I]
  {C : Core X I} {H F : Finset (Block X)} {S T : Finset X} {A B : Block X} {v : X}

def pad (C : Core X I) (H : Finset (Block X)) :=
  H ∪ (C.clients \ area H).image Block.single

omit [DecidableEq I] in
theorem Packing.insert (p : C.Packing H) (d : C.Ready A) (m : Disjoint A.nodes (area H)) :
    C.Packing (insert A H) := by
  refine ⟨fun B i => ?_,?_⟩
  · rcases mem_insert.mp i with rfl|r
    · exact d
    exact p.ready _ r
  intro B i D j k
  obtain ⟨v,s⟩ := k
  obtain ⟨b,t⟩ := mem_inter.mp s
  rcases mem_insert.mp i with rfl|r <;> rcases mem_insert.mp j with rfl|w
  · rfl
  · exact False.elim (disjoint_left.mp m b (in_area w t))
  · exact False.elim (disjoint_left.mp m t (in_area r b))
  exact p.sep _ r _ w ⟨v,s⟩

theorem Packing.pad (p : C.Packing H) : C.Tiling (C.pad H) := by
  have k (A) (i : A ∈ C.pad H) :
      A ∈ H ∨ ∃ v, v ∈ C.clients ∧ v ∉ area H ∧ Block.single v = A := by
    rcases mem_union.mp i with m|m
    · exact .inl m
    obtain ⟨v,h,r⟩ := mem_image.mp m
    exact .inr ⟨v,(mem_sdiff.mp h).1,(mem_sdiff.mp h).2,r⟩
  have u : C.Packing (C.pad H) := by
    constructor
    · intro A i
      rcases k A i with m|⟨v,d,_,rfl⟩
      · exact p.ready _ m
      exact Ready.single d
    intro A i B j s
    obtain ⟨v,m⟩ := s
    obtain ⟨a,b⟩ := mem_inter.mp m
    rcases k _ i with h|⟨x,_,f,rfl⟩ <;> rcases k _ j with g|⟨y,_,e,rfl⟩
    · exact p.sep _ h _ g ⟨v,m⟩
    · exact False.elim (e ((mem_singleton.mp b) ▸ in_area h a))
    · exact False.elim (f ((mem_singleton.mp a) ▸ in_area g b))
    exact congrArg Block.single ((mem_singleton.mp a).symm.trans (mem_singleton.mp b))
  refine ⟨u,Subset.antisymm u.inside ?_⟩
  intro v m
  by_cases i : v ∈ area H
  · exact area_mono (show H ⊆ C.pad H from subset_union_left) i
  have h : Block.single v ∈ C.pad H :=
    mem_union_right _ (mem_image_of_mem _ (mem_sdiff.mpr ⟨m,i⟩))
  exact in_area h (mem_singleton_self _)

def slack (C : Core X I) (A : Block X) := C.budget A.nodes - C.cost A.arcs
def potential (C : Core X I) (H : Finset (Block X)) := ∑ A ∈ H, (C.slack A)^50

structure Light (C : Core X I) (H : Finset (Block X)) : Prop extends Tiling C H where
  good : ∀ A ∈ H, 0 ≤ C.slack A

theorem light_pad (h : C.Sound) (p : C.Packing H) (g : ∀ A ∈ H, 0 ≤ C.slack A) :
    C.Light (C.pad H) := by
  refine ⟨p.pad,?_⟩
  intro A m
  rcases mem_union.mp m with a|a
  · exact g _ a
  obtain ⟨v,_,rfl⟩ := mem_image.mp a
  simpa [slack,budget,Block.single] using C.pay_nn h v

omit [DecidableEq I] in
theorem potential_mono (h : F ⊆ H) : C.potential F ≤ C.potential H :=
  sum_le_sum_of_subset_of_nonneg h fun _ _ _ => by positivity

theorem start (h : C.Sound) : C.Light (C.pad ∅) :=
  light_pad h ⟨by simp,by simp [Separate]⟩ (by simp)

end Multi.Core
