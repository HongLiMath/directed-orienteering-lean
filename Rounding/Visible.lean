import Rounding.Site
import Rounding.Push
/-! The priced sets retained in the quotient are unions of blocks. -/
open Finset
open scoped Classical
noncomputable section
namespace Multi.Site
open Frame PathTSP.Exact
variable {V : Type} [Fintype V] [DecidableEq V] (P : Site V) [P.Valid] {S T : Finset V} {v w : V}

def main := P.M ∪ P.K
def border := if P.W ∈ P.L then {P.W} else (∅ : Finset (Finset V))
def visible := P.main ∪ P.border

theorem mark_in (a : S ∈ P.M) : S ∈ P.L ∧ S ⊂ P.W :=
  mem_filter.mp (mem_filter.mp a).1

theorem mark_seen (a : S ∈ P.M) : (P.B ∩ S).Nonempty := (mem_filter.mp a).2

theorem here (a : S ∈ P.main) : S ∈ P.L ∧ S ⊂ P.W := by
  rcases mem_union.mp a with h|h
  · exact P.mark_in h
  exact P.inside h

theorem border_iff : S ∈ P.border ↔ S = P.W ∧ P.W ∈ P.L := by
  unfold border
  by_cases h : P.W ∈ P.L <;> simp [h]

theorem visible_in (h : S ∈ P.visible) : S ∈ P.L ∧ S ⊆ P.W := by
  rcases mem_union.mp h with a|a
  · exact ⟨(P.here a).1,(P.here a).2.1⟩
  obtain ⟨rfl,k⟩ := P.border_iff.mp a
  exact ⟨k,Subset.refl _⟩

theorem absorbs (h : S ∈ P.visible) (m : T ∈ P.K) (k : (T ∩ S).Nonempty) : T ⊆ S := by
  rcases mem_union.mp h with h|h
  · rcases mem_union.mp h with h|h
    · rcases P.lm.nested _ (P.inside m).1 _ (P.mark_in h).1 k with u|u
      · exact u
      obtain ⟨v,i⟩ := P.mark_seen h
      exact False.elim (far_from (mem_filter.mp m).1 (mem_inter.mp i).1 (u (mem_inter.mp i).2))
    rw [unique_kid P.lm m h k]
  rw [(P.border_iff.mp h).1]
  exact (P.inside m).2.1

def port (S : Finset V) := S.image P.proj
def anchors := P.port P.B
def live := P.port P.W

theorem port_subset (m : S ⊆ T) : P.port S ⊆ P.port T := image_mono P.proj m

theorem port_inside (h : S ∈ P.visible) (i : v ∈ S) : P.cell v ⊆ S := by
  rcases P.cell_in ((P.visible_in h).2 i) with a|a
  · exact P.absorbs h a ⟨v,mem_inter.mpr ⟨P.member v,i⟩⟩
  rw [a,singleton_subset_iff]; exact i

theorem port_iff (h : S ∈ P.visible) : P.proj v ∈ P.port S ↔ v ∈ S := by
  constructor
  · intro k
    obtain ⟨w,m,e⟩ := mem_image.mp k
    exact P.port_inside h m (P.tile_iff.mpr e.symm)
  exact fun k => mem_image_of_mem _ k

theorem port_pre (h : S ∈ P.visible) : pre P.proj (P.port S) = S := by
  ext v; rw [mem_pre,P.port_iff h]

theorem port_inj (h : S ∈ P.visible) (i : T ∈ P.visible) (e : P.port S = P.port T) :
    S = T := by rw [← P.port_pre h,e,P.port_pre i]

theorem live_iff : P.proj v ∈ P.live ↔ v ∈ P.W := by
  rcases P.mode with ⟨h,_⟩|⟨h,_⟩
  · exact iff_of_true (mem_image_of_mem _ (show v ∈ P.W by simp [h])) (by simp [h])
  exact P.port_iff (mem_union_right _ (P.border_iff.mpr ⟨rfl,h⟩))

theorem anchor_iff : P.proj v ∈ P.anchors ↔ v ∈ P.B := by
  constructor
  · intro a
    obtain ⟨w,b,e⟩ := mem_image.mp a
    have u : v ∈ P.cell w := P.tile_iff.mpr e.symm
    rw [P.fixed b,mem_singleton] at u
    exact u.symm ▸ b
  exact fun i => mem_image_of_mem _ i

theorem tile_kid (a : T ∈ P.K) (k : v ∈ T) : P.port T = {P.proj v} := by
  apply Subset.antisymm
  · intro i m
    obtain ⟨w,h,rfl⟩ := mem_image.mp m
    exact mem_singleton.mpr (Subtype.ext ((P.cell_kid a h).trans (P.cell_kid a k).symm))
  exact singleton_subset_iff.mpr (mem_image_of_mem _ k)

end Multi.Site
