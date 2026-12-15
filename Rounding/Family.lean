import Rounding.Fare
/-! The subproblems at a backbone are pairwise disjoint. -/
open Finset
open scoped Classical
noncomputable section
namespace Multi
namespace Frame
variable {V : Type} [Fintype V] [DecidableEq V]
  {U W S T R B : Finset V} {q : Edge V → ℚ} {y : Finset V → ℚ}
  {L F : Finset (Finset V)} {s t : V}

def away (F : Finset (Finset V)) (B : Finset V) := F \ marked F B
def kids (F : Finset (Finset V)) (B : Finset V) :=
  (away F B).filter fun S => ∀ T ∈ away F B, S ⊆ T → T ⊆ S

omit [Fintype V] in
theorem far_from (m : S ∈ away F B) (b : s ∈ B) : s ∉ S := fun i =>
  (mem_sdiff.mp m).2 (mem_filter.mpr ⟨(mem_sdiff.mp m).1,s,mem_inter.mpr ⟨b,i⟩⟩)

theorem up (m : R ∈ away F B) : ∃ T ∈ kids F B, R ⊆ T := by
  let K := (away F B).filter fun S => R ⊆ S
  obtain ⟨T,e,a⟩ := exists_max_image K Finset.card ⟨R,mem_filter.mpr ⟨m,Subset.refl _⟩⟩
  obtain ⟨f,i⟩ := mem_filter.mp e
  refine ⟨T,mem_filter.mpr ⟨f,?_⟩,i⟩
  intro S p k
  by_contra n
  exact (card_lt_card (show T ⊂ S from ⟨k,n⟩)).not_ge
    (a S (mem_filter.mpr ⟨p,Subset.trans i k⟩))

theorem kid_in (m : T ∈ kids (inner L W) B) : T ∈ L ∧ T ⊂ W :=
  mem_filter.mp (mem_sdiff.mp (mem_filter.mp m).1).1

theorem unique_kid (l : Laminar U q L y)
    (a : S ∈ kids (inner L W) B) (b : T ∈ kids (inner L W) B)
    (h : (S ∩ T).Nonempty) : S = T := by
  rcases l.nested _ (kid_in a).1 _ (kid_in b).1 h with k|k
  · exact Subset.antisymm k ((mem_filter.mp a).2 T (mem_filter.mp b).1 k)
  exact Subset.antisymm ((mem_filter.mp b).2 S (mem_filter.mp a).1 k) k

theorem down (a : T ∈ kids (inner L W) B) (r : R ∈ L) (i : R ⊆ T) :
    R ∈ away (inner L W) B := by
  have j := (kid_in a).2
  refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨r,Subset.trans i j.1,fun p =>
    j.2 (Subset.trans p i)⟩,?_⟩
  intro k
  obtain ⟨v,u⟩ := (mem_filter.mp k).2
  exact far_from (mem_filter.mp a).1 (mem_inter.mp u).1 (i (mem_inter.mp u).2)

theorem bundle (l : Laminar U q L y) (W B : Finset V) :
    mass y (away (inner L W) B) =
      ∑ T ∈ kids (inner L W) B, (y T + mass y (inner L T)) := by
  let A := away (inner L W) B
  let K := kids (inner L W) B
  have one (R) (m : R ∈ A) :
      y R = ∑ T ∈ K, if R ⊆ T then y R else 0 := by
    obtain ⟨T,a,k⟩ := up m
    rw [sum_eq_single_of_mem T a,if_pos k]
    intro S b n
    apply if_neg
    intro j
    obtain ⟨v,i⟩ := (l.active R (mem_filter.mp (mem_sdiff.mp m).1).1).1.1
    exact n (unique_kid l b a ⟨v,mem_inter.mpr ⟨j i,k i⟩⟩)
  change (∑ R ∈ A, y R) = _
  rw [sum_congr rfl one,sum_comm]
  apply sum_congr rfl
  intro T a
  have j : A.filter (fun R => R ⊆ T) = insert T (inner L T) := by
    ext R
    rw [mem_filter,mem_insert,inner,mem_filter]
    constructor
    · rintro ⟨m,i⟩
      by_cases r : T ⊆ R
      · exact .inl (Subset.antisymm i r)
      exact .inr ⟨(mem_filter.mp (mem_sdiff.mp m).1).1,i,r⟩
    rintro (rfl|⟨m,i⟩)
    · exact ⟨(mem_filter.mp a).1,Subset.refl _⟩
    exact ⟨down a m i.1,i.1⟩
  rw [← sum_filter,j,sum_insert]
  · rfl
  exact fun m => (mem_filter.mp m).2.2 (Subset.refl _)

theorem partition (l : Laminar U q L y) (W B : Finset V) :
    mass y (inner L W) = mass y (marked (inner L W) B) +
      ∑ T ∈ kids (inner L W) B, (y T + mass y (inner L T)) := by
  rw [← bundle l,add_comm]
  exact (sum_sdiff (s₁:=marked (inner L W) B) (filter_subset _ _)).symm

end Frame
end Multi
