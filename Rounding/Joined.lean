import Rounding.Network
import Rounding.Visible

open Finset
open scoped Classical
noncomputable section
namespace Multi
variable {V : Type} [Fintype V] [DecidableEq V]
  {q : Edge V → ℚ} {W T : Finset V} {z : Copies V}

theorem restrict_hits (h : onSet W q z) (T : Finset V) : hits z (W ∩ T) = hits z T := by
  simp only [hits,cap,cutIn,sum_filter]
  apply sum_congr rfl
  intro e _
  by_cases a : z e = 0
  · simp [liftNat,a]
  obtain ⟨i,j,_⟩ := h e a
  simp [cross,i,j]

namespace Site
variable (P : Site V) [P.Valid]

def Reaches (z : Copies V) :=
  ∀ T ⊆ P.W, T.Nonempty → Disjoint P.B T → 1 ≤ hits z T

def Attached (z : Copies V) :=
  ∀ R ⊆ P.live, R.Nonempty → Disjoint P.anchors R → 1 ≤ hits z (pre P.proj R)

theorem glue_cuts {f : Finset V → Copies V} (a : P.Attached z)
    (b : ∀ S ∈ P.K, Joins S (f S)) : P.Reaches (z + ∑ S ∈ P.K, f S) := by
  intro T i n d
  rw [hits_add]
  by_cases h : ∃ S ∈ P.K, (S \ T).Nonempty ∧ (S ∩ T).Nonempty
  · obtain ⟨S,m,u,v⟩ := h
    exact ((b S m T u v).trans (hits_part f m T)).trans
      (le_add_of_nonneg_left (hits_nn ..))
  have e : pre P.proj (P.port T) = T := by
    ext v
    rw [mem_pre]
    constructor
    · intro j
      obtain ⟨w,k,u⟩ := mem_image.mp j
      have s : v ∈ P.cell w := P.tile_iff.mpr u.symm
      rcases P.cell_in (i k) with m|m
      · by_contra r
        exact h ⟨_,m,⟨v,mem_sdiff.mpr ⟨s,r⟩⟩,w,mem_inter.mpr ⟨P.member w,k⟩⟩
      rw [m,mem_singleton] at s
      exact s.symm ▸ k
    exact fun k => mem_image_of_mem _ k
  have j : Disjoint P.anchors (P.port T) := by
    apply disjoint_left.mpr
    intro x b m
    obtain ⟨v,k,rfl⟩ := mem_image.mp m
    exact disjoint_left.mp d (P.anchor_iff.mp b) k
  have k := a (P.port T) (P.port_subset i) (n.image P.proj) j
  rw [e] at k
  exact k.trans (le_add_of_nonneg_right (hits_nn ..))

theorem add_tour {r : Copies V} (a : Network P.q P.W z) (b : P.Reaches z)
    (c : Joins P.B r) : Joins P.W (z+r) := by
  intro T i j
  rw [hits_add]
  by_cases u : (P.B ∩ T).Nonempty
  · by_cases v : (P.B \ T).Nonempty
    · exact (c T v u).trans (le_add_of_nonneg_left (hits_nn ..))
    have k : Disjoint P.B (P.W ∩ (univ \ T)) := by
      apply disjoint_left.mpr
      intro x p m
      exact v ⟨x,mem_sdiff.mpr ⟨p,(mem_sdiff.mp (mem_inter.mp m).2).2⟩⟩
    obtain ⟨x,m⟩ := i
    obtain ⟨p,t⟩ := mem_sdiff.mp m
    have q := b _ inter_subset_left ⟨x,mem_inter.mpr ⟨p,mem_sdiff.mpr ⟨mem_univ _,t⟩⟩⟩ k
    rw [restrict_hits a.used,hits_complement a.balanced] at q
    exact q.trans (le_add_of_nonneg_right (hits_nn ..))
  have k := b _ inter_subset_left j (disjoint_left.mpr
    fun x p m => u ⟨x,mem_inter.mpr ⟨p,(mem_inter.mp m).2⟩⟩)
  rw [restrict_hits a.used] at k
  exact k.trans (le_add_of_nonneg_right (hits_nn ..))

end Site
end Multi
