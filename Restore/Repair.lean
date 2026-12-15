import Restore.Plan
import Restore.LocalCost
import Restore.Access
set_option synthInstance.maxSize 512
open Finset
open scoped Classical
noncomputable section
namespace Multi.Plan
open Core Track
variable {X I : Type} [Fintype X] [DecidableEq X] [DecidableEq I]
  {P : Plan X I} {u v : X} {B : P.H} {n : P.Node} {e : P.Evt}
  {S : Finset X} {F : Finset P.Evt}

def patch (P : Plan X I) : P.Node → Copies X
  | .inl _ => 0
  | .inr B => Spur.path B.val.arcs (P.arr (.inr B)).1 (P.dep (.inr B)).1

def allowance (P : Plan X I) : P.Node → ℚ
  | .inl _ => 0
  | .inr B => P.C.volume B.val.nodes

def step (P : Plan X I) (e : P.Evt) : Copies X :=
  P.patch (P.src e) + unit (P.bare e).1 (P.bare e).2

def build (P : Plan X I) (F : Finset P.Evt) : Copies X := ∑ e ∈ F, P.step e

theorem patch_empty (k : (P.arr n).1 = (P.dep n).1) : P.patch n = 0 := by
  rcases n with x|B
  · rfl
  rw [patch,k,Spur.path_self]

namespace Valid
variable (a : P.Valid)
include a

theorem port_link (B : P.H) :
    Link P.C.flow B.val.nodes (P.arr (.inr B)).1 (P.dep (.inr B)).1 (P.patch (.inr B)) ∧
    (∀ v, tails (P.patch (.inr B)) v ≤ 1) ∧ tails (P.patch (.inr B)) (P.dep (.inr B)).1 = 0 := by
  have b := a.tile.ready _ B.property
  have j := Spur.of_route (b.joins.link (a.inside B).1 (a.inside B).2)
  exact ⟨j.shorten b.net.used,j.limit,j.final⟩

theorem patch_link (n : P.Node) :
    Link P.C.flow univ (P.arr n).1 (P.dep n).1 (P.patch n) := by
  rcases n with z|B
  · exact Link.idle P.C.flow univ z.1
  exact (a.port_link B).1.monotone (subset_univ _)

theorem patch_degree (n : P.Node) :
    (∀ v, tails (P.patch n) v ≤ 1) ∧ tails (P.patch n) (P.dep n).1 = 0 := by
  rcases n with z|B
  · simp [patch]
  exact (a.port_link B).2

theorem patch_cost (n : P.Node) : P.C.cost (P.patch n) ≤ P.allowance n := by
  rcases n with z|B
  · simp [patch,allowance]
  obtain ⟨d,l,m⟩ := a.port_link B
  exact a.sound.cost_bound (a.tile.ready _ B.property).internal d m l

theorem allowance_nn (n : P.Node) : 0 ≤ P.allowance n :=
  (P.C.cost_nn a.sound _).trans (a.patch_cost n)

theorem allowance_total :
    (∑ e ∈ P.all, P.allowance (P.src e)) = P.C.extra := by
  rw [P.moves.group_price P.src P.allowance,Fintype.sum_sum_type]
  simp only [a.round.depart,allowance,smul_zero,sum_const_zero,zero_add,a.zones.portal_count,
    one_smul]
  rw [← P.C.all_weight a.sound,volume,← a.tile.fill,a.tile.sep.sum]
  exact Finset.sum_attach P.H (fun A => P.C.volume A.nodes)

theorem step_degree (e : P.Evt) (v) : tails (P.step e) v ≤ 1 := by
  rw [step,tails_add,tails_unit]
  split
  · next j =>
    rw [← j.2]
    change tails (P.patch (P.src e)) (P.dep (P.src e)).1 + 1 ≤ 1
    rw [(a.patch_degree _).2,zero_add]
  rw [add_zero]
  exact (a.patch_degree _).1 _

end Valid
end Multi.Plan
