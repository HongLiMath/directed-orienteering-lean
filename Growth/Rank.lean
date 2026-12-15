import Growth.Fill
/-! All selections below are scans over explicit finite tables. -/
open Finset
open scoped Classical
noncomputable section
namespace Multi

def takeOne {X : Type} (F : Finset X) := F.toList.head?
theorem take_none {X : Type} {F : Finset X} : takeOne F = none ↔ F = ∅ := by simp [takeOne]
theorem take_mem {X : Type} {F : Finset X} {x : X} (e : takeOne F = some x) : x ∈ F :=
  mem_toList.mp (List.mem_of_mem_head? e)

def high {X : Type} (F : Finset X) (f : X → ℚ) : ℚ :=
  (insert 0 (F.image f)).max' (insert_nonempty _ _)

theorem le_high {X : Type} {F : Finset X} (f : X → ℚ) {x : X} (h : x ∈ F) :
    f x ≤ high F f := le_max' _ _ (mem_insert_of_mem (mem_image_of_mem _ h))

theorem high_nn {X : Type} (F : Finset X) (f : X → ℚ) : 0 ≤ high F f :=
  le_max' _ _ (mem_insert_self ..)

theorem high_cut {X : Type} {F : Finset X} {f : X → ℚ} {r : ℚ}
    (p : 0 ≤ r) (h : ∀ x ∈ F, f x ≤ r) : high F f ≤ r := by
  apply max'_le
  intro a k
  rcases mem_insert.mp k with e|e
  · exact e.symm ▸ p
  obtain ⟨x,i,rfl⟩ := mem_image.mp e
  exact h x i

theorem high_eq {X : Type} {F : Finset X} {f : X → ℚ}
    (n : F.Nonempty) (p : ∀ x ∈ F, 0 ≤ f x) : ∃ x ∈ F, f x = high F f := by
  obtain ⟨x,m,k⟩ := exists_max_image F f n
  exact ⟨x,m,le_antisymm (le_high f m) (high_cut (p _ m) k)⟩

namespace Core
variable {X I : Type} [Fintype X] [DecidableEq X] [DecidableEq I]
  {C : Core X I} {H : Finset (Block X)} {S T : Finset X} {A : Block X}

def rank (C : Core X I) (H : Finset (Block X)) (S : Finset X) :=
  high (touch H S) C.slack

omit [DecidableEq I] in
theorem rank_nn (C : Core X I) (H : Finset (Block X)) (S : Finset X) : 0 ≤ C.rank H S :=
  high_nn _ _

theorem rank_mono (C : Core X I) (H : Finset (Block X)) (p : S ⊆ T) :
    C.rank H S ≤ C.rank H T := by
  apply high_cut (C.rank_nn _ _)
  intro A m
  obtain ⟨i,v,g⟩ := mem_filter.mp m
  exact le_high _ (mem_filter.mpr ⟨i,v,mem_inter.mpr
    ⟨p (mem_inter.mp g).1,(mem_inter.mp g).2⟩⟩)

theorem Light.rank_witness (l : C.Light H) (n : S.Nonempty) (p : S ⊆ C.clients) :
    ∃ A ∈ touch H S, C.slack A = C.rank H S := by
  obtain ⟨v,j⟩ := n
  obtain ⟨B,b,i⟩ := l.find (p j)
  have m : (touch H S).Nonempty := ⟨B,mem_filter.mpr ⟨b,v,mem_inter.mpr ⟨j,i⟩⟩⟩
  exact high_eq m fun _ k => l.good _ (mem_filter.mp k).1

theorem Light.rank_self (l : C.Light H) (m : A ∈ H) : C.rank H A.nodes = C.slack A := by
  obtain ⟨B,b,k⟩ := l.rank_witness (l.ready _ m).nonempty (l.ready _ m).internal.1
  have e := l.sep A m B (mem_filter.mp b).1 (mem_filter.mp b).2
  subst B
  exact k.symm

end Core
end Multi
