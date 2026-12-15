import Restore.Crossing
import Restore.Packing
import Restore.Quota
set_option synthInstance.maxSize 512
open Finset
open scoped Classical
noncomputable section
namespace Multi.Plan
open Core Track
variable {X I : Type} [Fintype X] [DecidableEq X] [DecidableEq I]
  {P : Plan X I} {u v : X} {B : P.H} {n : P.Node} {e : P.Evt}
  {S : Finset X} {F : Finset P.Evt}

open Circuitry

def pack (P : Plan X I) :=
  decompose (Fintype.card (Edge X)) (P.build P.kept)
def cycles (P : Plan X I) := P.pack.filter (exposure P.H)
def cover (P : Plan X I) : Cover X :=
  ⟨P.build P.planted,P.ground,P.cycles⟩

theorem cycle_sub (P : Plan X I) : P.cycles ⊆ P.pack := filter_subset _ _

namespace Valid
variable (a : P.Valid)
include a

theorem pack_ok : Pack P.C (P.build P.kept) P.pack :=
  decompose_ok a.sound ⟨a.kept_net,a.kept_flat⟩ (card_le_univ _)

theorem degree (m : v ∈ P.C.clients) :
    ∑ D ∈ P.cycles, (if v ∈ D.nodes then P.C.weight v else 0) ≤ 2 * P.C.weight v := by
  rcases (P.C.weight_nn a.sound v).eq_or_lt with b|b
  · simp [← b]
  let f := fun D : Block X => if v ∈ D.nodes then (1:ℕ) else 0
  have j : ∑ D ∈ P.cycles, f D ≤ 2 :=
    (sum_le_sum_of_subset P.cycle_sub).trans ((a.pack_ok.use v).trans (a.kept_degree m b))
  have k : (∑ D ∈ P.cycles, f D : ℕ) • P.C.weight v ≤ 2 * P.C.weight v := by
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast j) b.le
  rw [sum_smul] at k
  refine le_trans (le_of_eq ?_) k
  apply sum_congr rfl
  intro D _
  unfold f
  split <;> simp

theorem cost :
    P.C.cost (P.build P.planted) + ∑ D ∈ P.cycles, P.C.cost D.arcs ≤
      2 * P.C.full + P.C.extra :=
  (add_le_add le_rfl ((sum_le_sum_of_subset_of_nonneg P.cycle_sub
    (fun i _ _ => P.C.cost_nn a.sound i.arcs)).trans a.pack_ok.charge)).trans a.total_bill

theorem progress (A : Block X) (j : A ∈ P.H) (m : Disjoint A.nodes P.ground) :
    ∃ D ∈ P.cycles, splitBy D.nodes A.nodes := by
  obtain ⟨l,c,k⟩ := a.crosses ⟨A,j⟩ m
  obtain ⟨D,y,t,f⟩ := a.pack_ok.both _ k
  have b : splitBy D.nodes A.nodes :=
    ⟨⟨l.2,mem_inter.mpr ⟨f,c.2⟩⟩,⟨l.1,mem_sdiff.mpr ⟨t,c.1⟩⟩⟩
  exact ⟨D,mem_filter.mpr ⟨y,A,j,b⟩,b⟩

theorem correct : P.C.Good P.H P.cover :=
  ⟨a.planted_net,fun _ d j => a.rooted_cuts d j,fun D k => a.pack_ok.good D (P.cycle_sub k),
    fun _ k => (mem_filter.mp k).2,a.progress,a.cost,fun _ i => a.degree i⟩

end Valid
end Multi.Plan

namespace Multi
open Finset
open scoped Classical
noncomputable section

def subtour : Subroutine := fun {X _I} _ _ _ C H =>
  match takeOne (univ : Finset X) with
  | none => ⟨0,∅,∅⟩
  | some x => Plan.cover ⟨C,H,x⟩

theorem subtour_ok : SubroutineCorrect subtour := by
  intro X I _ _ _ C H a t
  change C.Good H (match takeOne (univ : Finset X) with
    | none => ⟨0,∅,∅⟩
    | some x => Plan.cover ⟨C,H,x⟩)
  cases k : takeOne (univ : Finset X) with
  | some s => exact Plan.Valid.correct (P:=⟨C,H,s⟩) ⟨a,t⟩
  | none =>
    have n (x : X) : False := by
      have d := mem_univ x
      rw [take_none.mp k] at d
      exact notMem_empty _ d
    have b : 0 ≤ C.full := sum_nonneg fun i m => a.nn i m
    refine ⟨Network.zero ..,?_,?_,?_,?_,?_,fun x => (n x).elim⟩
    · simp
    · simp
    · simp
    · intro A m
      obtain ⟨x,_⟩ := (t.ready A m).nonempty
      exact (n x).elim
    simpa using add_nonneg (mul_nonneg (by norm_num : (0:ℚ) ≤ 2) b) (C.extra_nn a)

end
end Multi
