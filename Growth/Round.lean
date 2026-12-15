import Growth.Fund
import Growth.Many
import Growth.Charge

open Finset
open scoped Classical
noncomputable section
namespace Multi.Stage
variable {X I : Type} [Fintype X] [DecidableEq X] [DecidableEq I]
  {P : Stage X I} [P.Valid] {R : Finset (Block X)} {S : Finset X}

theorem Steady.done (u : P.Steady R) (b : P.choose R = none) : P.C.Answer (P.result R) := by
  have d := u.safe _ (whole_all _)
  rw [spent,bank,touch_all (fun A i => (P.usable A (u.included i)).nonempty),
    touch_all (fun A i => (P.cur.ready A i).nonempty)] at d
  apply P.finish u.included b
  rw [result,pool,pool,pool,P.C.cost_add,P.C.cost_add,P.C.cost_add,
    P.C.cost_sum,P.C.cost_sum,P.C.cost_sum]
  unfold score at d
  linarith only [P.cur.total P.ok,P.good.cost,d]

theorem Steady.reserve (u : P.Steady R) (w : P.Winner R S) :
    P.C.reserve P.J (P.group R S) ≤ ∑ A ∈ touch P.H S, P.C.reserve P.J A := by
  have a := u.keep _ w.whole (w.clients u.included) w.openSet
  have j := Core.paid P.cur P.ok P.good P.paid (P.right w.whole)
  have e : P.C.cost (P.group R S).arcs = P.spent P.H S + P.spent P.G.cycles S + P.spent R S := by
    simp only [group,pool,Core.cost_add,Core.cost_sum,spent]
  have v : (∑ A ∈ touch P.H S, P.C.reserve P.J A) =
      P.spent P.H S + P.bank S + ∑ A ∈ touch P.H S, P.C.spare P.J A := by
    rw [spent,bank,← sum_add_distrib,← sum_add_distrib]
    rfl
  have y : P.spent P.G.cycles S ≤ ∑ A ∈ touch P.H S, P.C.spare P.J A := j
  rw [v,Core.reserve,e,if_neg (w.many u.included).2,add_zero]
  change _ + P.score S ≤ _
  linarith only [a,y]

theorem Steady.merge (u : P.Steady R) (b : P.choose R = some S) :
    P.C.Current P.J P.U (P.next R S) ∧ (P.next R S).card < P.H.card := by
  have w := P.winner b
  obtain ⟨t,s,c⟩ := w.new u.included
  refine ⟨⟨t,c,?_,?_⟩,s⟩
  · intro A m
    rcases mem_insert.mp m with rfl|k
    · exact Or.inr (u.fixed S b)
    exact P.cur.tight _ (mem_sdiff.mp k).1
  have e : (P.group R S).nodes = area (touch P.H S) :=
    ((P.left w.whole).clients_in (w.clients u.included) P.cur.toTiling).symm
  have n := (P.cur.change (touch_sub P.H S) (P.grouped u.included w) (by rw [e])).2
  have q := P.cur.bill
  rw [← sum_sdiff (touch_sub P.H S)] at q
  rw [next,sum_insert n,add_comm]
  exact (add_le_add le_rfl (u.reserve w)).trans q

end Multi.Stage
