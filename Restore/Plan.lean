import Restore.Endpoint
import Restore.Preserve
import Labeled.Selection
set_option synthInstance.maxSize 512
open Finset
open scoped Classical
noncomputable section
namespace Multi
open Core Track

structure Plan (X I : Type) where
  C : Core X I
  H : Finset (Block X)
  seed : X

namespace Plan
variable {X I : Type} [Fintype X] [DecidableEq X] [DecidableEq I]
  (P : Plan X I)

abbrev Node := Place X ⊕ ↥P.H
abbrev Evt := Track.Use (Place X) (Line X) ↥P.H
abbrev base := P.C.deck P.H
abbrev moves := P.base.divert (P.C.region P.H)
abbrev all := P.moves.events
abbrev src := P.moves.src
abbrev dst := P.moves.dst
def arr := P.base.ingress (P.C.region P.H) (P.seed,false)
def dep := P.base.egress (P.C.region P.H) (P.seed,false)
def anchor (n : P.Node) := (P.arr n).1 ∈ P.C.depots
def root := P.moves.attached P.anchor
def planted := P.moves.chosen P.all P.root
def free := P.moves.chosen P.all fun n => ¬ P.root n
def top (n : P.Node) := (P.arr n).2 = true
def kept := P.moves.chosen P.free P.top
def bottom := P.moves.chosen P.free fun n => ¬P.top n
def ground := (univ.filter P.root).image fun n => (P.arr n).1
def bare (e : P.Evt) := ((P.dep (P.src e)).1,(P.arr (P.dst e)).1)

structure Valid : Prop where
  sound : P.C.Sound
  tile : P.C.Tiling P.H

variable {P} {B : P.H} {e : P.Evt} {n : P.Node}

namespace Valid
variable (a : P.Valid)
include a

theorem zones : P.base.Zones (P.C.region P.H) := a.sound.chosen a.tile
theorem round : P.moves.Rounded := a.zones.rounded

theorem port (B : P.H) :
    P.arr (.inr B) ∈ P.C.region P.H B ∧ P.dep (.inr B) ∈ P.C.region P.H B :=
  a.zones.port _ _

theorem inside (B : P.H) :
    (P.arr (.inr B)).1 ∈ B.val.nodes ∧ (P.dep (.inr B)).1 ∈ B.val.nodes :=
  ⟨region_sub (a.port B).1,region_sub (a.port B).2⟩

theorem location (n : P.Node) :
    (P.arr n).2 = (P.dep n).2 ∧
    P.C.depth (P.arr n).1 = P.C.depth (P.dep n).1 ∧
    P.C.level P.H (P.arr n).1 = P.C.level P.H (P.dep n).1 := by
  rcases n with x|B
  · exact ⟨rfl,rfl,rfl⟩
  have m := region_same (a.port B).1 (a.port B).2
  exact ⟨m.1,(a.tile.ready _ B.property).internal.equal (a.inside B).1 (a.inside B).2,m.2⟩

theorem positive (k : e ∈ P.all) : 0 < P.base.mass e.1.1 := (a.zones.shares k).1
theorem begin_at (k : e ∈ P.all) :
    P.dep (P.src e) = (direction e.1.1).1 := a.zones.departs _ k
theorem end_at (k : e ∈ P.all) :
    P.arr (P.dst e) = (direction e.1.1).2 := a.zones.arrives _ k

theorem root_fixed : P.moves.fixed P.all P.root := a.round.attached _
theorem rooted : P.moves.Conserves P.planted := a.round.conserves.restrict a.root_fixed
theorem unrooted : P.moves.Conserves P.free := a.round.conserves.restrict a.root_fixed.neg

end Valid

theorem client (g : ¬ P.root n) : (P.arr n).1 ∈ P.C.clients :=
  mem_sdiff.mpr ⟨mem_univ _,fun m => g (Track.attached_self (D:=P.anchor) m)⟩

theorem chosen_iff {V E : Type} {T : Track V E} {F : Finset (E × ℕ)} {p : V → Prop}
    {j : E × ℕ} : j ∈ T.chosen F p ↔ j ∈ F ∧ p (T.src j) := mem_filter

theorem free_iff : e ∈ P.free ↔ e ∈ P.all ∧ ¬P.root (P.src e) := chosen_iff

theorem Valid.free_nodes (a : P.Valid) (k : e ∈ P.free) :
    (P.dep (P.src e)).1 ∈ P.C.clients ∧ (P.arr (P.dst e)).1 ∈ P.C.clients := by
  obtain ⟨m,b⟩ := free_iff.mp k
  refine ⟨?_,client ((a.root_fixed.neg e m).mp b)⟩
  have u := client (P:=P) (n:=P.src e) b
  revert u
  cases P.src e with
  | inl x => exact id
  | inr B => exact fun _ => (a.tile.ready _ B.property).internal.1 (a.inside B).2

end Plan
end Multi
