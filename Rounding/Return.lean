import Rounding.Trace
import Rounding.Network
open Finset
open scoped Classical
noncomputable section
namespace Multi.Site
open DirectedOP
variable {V : Type} [Fintype V] [DecidableEq V] (P : Site V) [P.Valid]
  {v : V} {a b : P.Tile} {R : Finset P.Tile}

omit [P.Valid] in
theorem nonempty_tile (a : P.Tile) : a.val.Nonempty := by
  obtain ⟨v,_,e⟩ := mem_image.mp a.property
  rw [← e]
  refine ⟨v,?_⟩
  unfold cell
  split
  · split
    · rename_i h; exact (mem_filter.mp (PathTSP.Scan.pickSet_mem h)).2
    exact mem_singleton_self _
  simpa using ‹v ∉ P.W›

def origin (a : P.Tile) : V := PathTSP.Scan.label (P.nonempty_tile a)

theorem proj_origin (a : P.Tile) : P.proj (P.origin a) = a :=
  P.tile_iff.mp (PathTSP.Scan.label_mem _)

theorem anchored (k : a ∈ P.anchors) : P.origin a ∈ P.B :=
  P.anchor_iff.mp (by rw [P.proj_origin];exact k)

theorem finish (k : a ∈ P.anchors) (i : P.Position a v) : v = P.origin a := by
  have g := P.anchored k
  have j : a ∈ P.live := by rw [← P.proj_origin a];exact P.live_iff.mpr (P.home g)
  have f : P.proj v = P.proj (P.origin a) := (i.2 j).trans (P.proj_origin a).symm
  have b : v ∈ P.cell (P.origin a) := P.tile_iff.mpr f
  rwa [P.fixed g,mem_singleton] at b

def expand (u : Action P.Tile) :=
  (P.follow u.atLabel (u.walk.rotated u.atLabel) u.atLabel (P.origin u.atLabel)).2

def admissible (u : Action P.Tile) :=
  u.atLabel ∈ P.anchors ∧ u.atLabel ∈ u.walk.labels ∧
    Pass P.small.flow u.atLabel u.atLabel (u.walk.rotated u.atLabel)

theorem expand_spec (u : Action P.Tile) (h : P.admissible u) :
    Network P.q P.W (P.expand u) ∧ fare P.y (P.expand u) ≤ (u.walk.cost P.metric:ℝ) ∧
    ∀ R ⊆ P.live, Disjoint P.anchors R →
    ∀ a ∈ u.walk.labels, a ∈ R → 1 ≤ hits (P.expand u) (pre P.proj R) := by
  obtain ⟨k,i,p⟩ := h
  have b := P.anchored k
  have pos : P.Position u.atLabel (P.origin u.atLabel) :=
    ⟨P.home b,fun _ => P.proj_origin _⟩
  obtain ⟨f,j,c⟩ := P.follows pos p
  have e := P.finish k f
  rw [e] at j c
  refine ⟨⟨j.used,j.closed⟩,?_,?_⟩
  · rw [Circle.rotate_cost _ _ _ i] at c
    exact le_of_add_le_add_right c
  intro R r d a m n
  have o : P.proj (P.origin u.atLabel) ∉ R := by
    rw [P.proj_origin]
    exact disjoint_left.mp d k
  refine P.follows_cross pos p r o ⟨a,mem_inter.mpr ⟨?_,n⟩⟩
  simpa [Nice.seen] using (Circle.rotate_mem _ _ i a).mp m

end Multi.Site
