import Growth.Block

open Finset
open scoped Classical
noncomputable section
namespace Multi
variable {X I J : Type} [Fintype X] [DecidableEq X] [DecidableEq I]
  {H F : Finset (Block X)} {S T : Finset X} {A B : Block X} {v : X}

def area (H : Finset (Block X)) := H.biUnion Block.nodes
def touch (H : Finset (Block X)) (S : Finset X) :=
  H.filter fun A => (S ∩ A.nodes).Nonempty

omit [Fintype X] in
theorem in_area (a : A ∈ H) : A.nodes ⊆ area H := fun _ b => mem_biUnion.mpr ⟨A,a,b⟩
theorem area_mono (s : F ⊆ H) : area F ⊆ area H := by
  intro v m
  obtain ⟨A,i,j⟩ := mem_biUnion.mp m
  exact in_area (s i) j

omit [Fintype X] in
theorem touch_sub (H : Finset (Block X)) (S : Finset X) : touch H S ⊆ H := filter_subset _ _

def Separate (H : Finset (Block X)) : Prop :=
  ∀ A ∈ H, ∀ B ∈ H, (A.nodes ∩ B.nodes).Nonempty → A = B

omit [Fintype X] in
theorem Separate.shrink (d : Separate H) (s : F ⊆ H) : Separate F :=
  fun _ i _ j => d _ (s i) _ (s j)

omit [Fintype X] in
theorem Separate.off (d : Separate H) (i : A ∈ H) (m : v ∈ A.nodes)
    (s : F ⊆ H) (n : A ∉ F) : v ∉ area F := by
  intro k
  obtain ⟨B,j,u⟩ := mem_biUnion.mp k
  exact n ((d B (s j) A i ⟨v,mem_inter.mpr ⟨u,m⟩⟩) ▸ j)

omit [Fintype X] in
theorem Separate.sum (d : Separate H) (f : X → ℚ) :
    ∑ x ∈ area H, f x = ∑ A ∈ H, ∑ x ∈ A.nodes, f x := by
  apply sum_biUnion
  intro A i B j n
  exact disjoint_left.mpr fun v m k => n (d A i B j ⟨v,mem_inter.mpr ⟨m,k⟩⟩)

theorem Separate.size (d : Separate H) (n : ∀ A ∈ H, A.nodes.Nonempty) :
    H.card ≤ Fintype.card X := by
  have h : (H.card:ℚ) ≤ (area H).card := by
    have t := d.sum fun _ => 1
    simp only [sum_const,nsmul_eq_mul,mul_one] at t
    have r : (H.card:ℚ) = ∑ _ ∈ H, (1:ℚ) := by simp
    rw [t,r]
    exact sum_le_sum fun A m => by exact_mod_cast card_pos.mpr (n A m)
  exact (Nat.cast_le.mp h).trans (card_le_univ _)

namespace Core
variable {C : Core X I}

structure Packing (C : Core X I) (H : Finset (Block X)) : Prop where
  ready : ∀ A ∈ H, C.Ready A
  sep : Separate H

structure Tiling (C : Core X I) (H : Finset (Block X)) : Prop extends Packing C H where
  fill : area H = C.clients

omit [DecidableEq I] in
theorem Packing.sub (h : C.Packing H) (s : F ⊆ H) : C.Packing F :=
  ⟨fun A i => h.ready A (s i),h.sep.shrink s⟩

omit [DecidableEq I] in
theorem Packing.inside (h : C.Packing H) : area H ⊆ C.clients := by
  intro x k
  obtain ⟨B,m,i⟩ := mem_biUnion.mp k
  exact (h.ready _ m).internal.1 i

omit [DecidableEq I] in
theorem Packing.size (h : C.Packing H) : H.card ≤ Fintype.card X :=
  h.sep.size fun _ i => (h.ready _ i).nonempty

omit [DecidableEq I] in
theorem Tiling.find (h : C.Tiling H) (m : v ∈ C.clients) : ∃ A ∈ H, v ∈ A.nodes := by
  rw [← h.fill] at m
  exact mem_biUnion.mp m

theorem Tiling.touched (h : C.Tiling H) (s : S ⊆ C.clients) : S ⊆ area (touch H S) := by
  intro x i
  obtain ⟨A,m,n⟩ := h.find (s i)
  exact in_area (mem_filter.mpr ⟨m,x,mem_inter.mpr ⟨i,n⟩⟩) n

theorem Tiling.meets (h : C.Tiling H) (d : C.Ready B) : (touch H B.nodes).Nonempty := by
  obtain ⟨x,i⟩ := d.nonempty
  obtain ⟨A,m,n⟩ := h.find (d.internal.1 i)
  exact ⟨A,mem_filter.mpr ⟨m,x,mem_inter.mpr ⟨i,n⟩⟩⟩

end Core
end Multi
