import Growth.Whole
open Finset
open scoped Classical
noncomputable section
namespace Multi
variable {X : Type} [Fintype X] [DecidableEq X]
  {F G : Finset (Block X)} {A : Block X} {R S T : Finset X} {x y : X}

def zone (F : Finset (Block X)) (x : X) : ℕ → Finset X
  | 0 => {x}
  | k+1 => let S := zone F x k; S ∪ area (touch F S)
def reach (F : Finset (Block X)) (x : X) := zone F x (Fintype.card X)

omit [Fintype X] in
theorem origin_mem (F : Finset (Block X)) (x : X) (k : ℕ) : x ∈ zone F x k := by
  induction k with
  | zero => exact mem_singleton_self _
  | succ k ih => rw [zone];exact mem_union_left _ ih

omit [Fintype X] in
theorem Whole.zone_in (h : Whole F S) (i : x ∈ S) (k : ℕ) : zone F x k ⊆ S := by
  induction k with
  | zero => exact singleton_subset_iff.mpr i
  | succ k ih =>
    rw [zone]
    apply union_subset ih
    intro v m
    obtain ⟨B,p,q⟩ := mem_biUnion.mp m
    obtain ⟨b,u,w⟩ := mem_filter.mp p
    exact h B b ⟨u,mem_inter.mpr ⟨ih (mem_inter.mp w).1,(mem_inter.mp w).2⟩⟩ q

theorem Whole.reach_in (h : Whole F S) (i : x ∈ S) : reach F x ⊆ S :=
  h.zone_in i _

theorem reach_whole (F : Finset (Block X)) (x : X) : Whole F (reach F x) := by
  have stage (k) : Whole F (zone F x k) ∨ k+1 ≤ (zone F x k).card := by
    induction k with
    | zero => exact .inr (card_pos.mpr ⟨x,origin_mem F x 0⟩)
    | succ k ih =>
      have a : zone F x k ⊆ zone F x (k+1) := by rw [zone];exact subset_union_left
      by_cases s : zone F x (k+1) ⊆ zone F x k
      · left
        rw [Subset.antisymm s a]
        intro B m j
        apply Subset.trans _ s
        rw [zone]
        exact Subset.trans (in_area (A:=B) (show B ∈ touch F (zone F x k)
          from mem_filter.mpr ⟨m,j⟩)) subset_union_right
      have e := ih.resolve_left fun h => s (h.zone_in (origin_mem _ _ k) _)
      have f := card_lt_card (show zone F x k ⊂ zone F x (k+1) from ⟨a,s⟩)
      exact .inr (Nat.succ_le_of_lt (lt_of_le_of_lt e f))
  exact (stage _).resolve_right (not_le_of_gt (Nat.lt_succ_of_le (card_le_univ _)))

theorem own (F : Finset (Block X)) (x : X) : x ∈ reach F x := origin_mem ..

theorem same_reach (h : y ∈ reach F x) : reach F y = reach F x := by
  have a := (reach_whole F x).reach_in h
  have b : x ∈ reach F y := by
    by_contra n
    have d := ((whole_all F).diff (reach_whole F y)).reach_in
      (mem_sdiff.mpr ⟨mem_univ x,n⟩)
    exact (mem_sdiff.mp (d h)).2 (own F y)
  exact Subset.antisymm a ((reach_whole F y).reach_in b)

theorem reach_mono (k : F ⊆ G) (x : X) : reach F x ⊆ reach G x :=
  ((reach_whole G x).sub k).reach_in (own G x)

theorem same_whole (h : y ∈ reach F x) (w : Whole F S) : x ∈ S ↔ y ∈ S :=
  ⟨fun i => w.reach_in i h,fun j => w.reach_in j (by rw [same_reach h];exact own ..)⟩

end Multi
