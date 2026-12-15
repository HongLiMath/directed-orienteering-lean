import Rounding.Visible
import Rounding.Core

/-! Feasibility of the block instance, including the external block. -/
open Finset
open scoped Classical
noncomputable section
namespace Multi.Site
open Frame PathTSP.Exact
variable {V : Type} [Fintype V] [DecidableEq V] (P : Site V) [P.Valid]
  {S T : Finset V} {v w : V}

def D (S : Finset V) := Nice.diam P.q P.L P.y S
def boundary := if P.W ∈ P.L then P.D P.W else 0
def price (S : Finset V) := if S = P.W then P.D S else
  if S ∈ P.K then P.y S + P.D S else P.y S

def small : Core P.Tile (Finset V) :=
  ⟨P.anchors,push P.proj P.q,P.visible,P.port,P.price⟩

theorem anchor_border (m : S ∈ P.border) : (P.B ∩ S).Nonempty := by
  obtain ⟨rfl,h⟩ := P.border_iff.mp m
  have j := (Nice.spine_spec P.lm h).1
  rcases P.mode with ⟨a,_⟩|⟨_,e⟩
  · exact False.elim (no_whole P.lm (a ▸ h))
  rw [← e] at j
  obtain ⟨v,k⟩ := j
  exact ⟨v,mem_inter.mpr ⟨k,P.home k⟩⟩

theorem covers (m : S ∈ P.visible) :
    (P.anchors ∩ P.port S).Nonempty ↔ (P.B ∩ S).Nonempty := by
  constructor
  · rintro ⟨A,k⟩
    obtain ⟨v,rfl⟩ := P.onto A
    exact ⟨v,mem_inter.mpr ⟨P.anchor_iff.mp (mem_inter.mp k).1,
      (P.port_iff m).mp (mem_inter.mp k).2⟩⟩
  rintro ⟨v,k⟩
  exact ⟨P.proj v,mem_inter.mpr ⟨P.anchor_iff.mpr (mem_inter.mp k).1,
    (P.port_iff m).mpr (mem_inter.mp k).2⟩⟩

theorem loose_eq : P.small.loose = P.K := by
  ext S
  change S ∈ P.visible.filter (fun T => ¬(P.anchors ∩ P.port T).Nonempty) ↔ _
  rw [mem_filter]
  constructor
  · rintro ⟨m,o⟩
    have g := mt (P.covers m).mpr o
    rcases mem_union.mp m with a|a
    · exact (mem_union.mp a).resolve_left (fun k => g (P.mark_seen k))
    exact False.elim (g (P.anchor_border a))
  intro k
  have m : S ∈ P.visible := mem_union_left _ (mem_union_right _ k)
  refine ⟨m,fun g => ?_⟩
  obtain ⟨v,i⟩ := (P.covers m).mp g
  exact far_from (mem_filter.mp k).1 (mem_inter.mp i).1 (mem_inter.mp i).2

theorem admits {R : Finset P.Tile} (m : R.Nonempty) (k : R ⊆ P.small.clients) :
    1 ≤ cap (vector P.small.flow) R := by
  change 1 ≤ cap (vector (push P.proj P.q)) R
  rw [cap_push]
  have n : (pre P.proj R).Nonempty := by
    obtain ⟨A,a⟩ := m
    obtain ⟨v,rfl⟩ := P.onto A
    exact ⟨v,mem_pre.mpr a⟩
  have outside (v) (b : v ∈ P.B) : v ∉ pre P.proj R :=
    fun j => (mem_sdiff.mp (k (mem_pre.mp j))).2 (P.anchor_iff.mpr b)
  have f := P.lm.feasible
  rcases P.mode with ⟨_,e⟩|⟨h,e⟩
  · apply f.2.2.2 _ n
    intro v i
    by_contra u
    exact outside v (by rw [e]; exact mem_sdiff.mpr ⟨mem_univ _,u⟩) i
  have u := (P.lm.active _ h).1.2
  by_cases a : pre P.proj R ⊆ P.W
  · exact f.2.2.2 _ n (Subset.trans a u)
  rw [← cap_complement f.2.2.1]
  obtain ⟨b,g⟩ := (Nice.spine_spec P.lm h).1
  rw [← e] at g
  apply f.2.2.2 _ ⟨b,mem_sdiff.mpr ⟨mem_univ _,outside b g⟩⟩
  apply Subset.trans _ u
  intro v i
  by_contra j
  apply a
  intro w t
  by_contra r
  have eq : P.proj w = P.proj v := Subtype.ext ((P.cell_out r).trans (P.cell_out j).symm)
  exact (mem_sdiff.mp i).2 (mem_pre.mpr (eq ▸ mem_pre.mp t))

end Multi.Site
