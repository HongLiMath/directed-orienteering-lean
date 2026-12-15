import Growth.Round
import Growth.Fuel

open Finset
open scoped Classical
noncomputable section
namespace Multi
variable {X I : Type} [Fintype X] [DecidableEq X] [DecidableEq I]

inductive Reply (X : Type) where
  | answer (z : Copies X)
  | restart (J : Finset (Block X))
  | learn (D : Block X)
  | merge (H : Finset (Block X))

namespace Stage
variable (P : Stage X I)

def inspect : Reply X :=
  match P.choose P.groups with
  | none => .answer (P.result P.groups)
  | some S => .merge (P.next P.groups S)

def alarms :=
  (P.G.cycles ×ˢ P.J).filter fun p => P.C.trigger P.J p.1 p.2
def missing :=
  P.G.cycles.filter fun D => ¬P.C.available P.J P.H D

def review : Reply X :=
  match takeOne P.alarms with
  | some p => .restart (P.C.replace P.J (P.C.reason p.1 p.2) p.2)
  | none =>
    match takeOne P.missing with
    | some D => .learn D
    | none => P.inspect

def OK : Reply X → Prop
  | .answer z => P.C.Answer z
  | .restart J => P.C.Light J ∧
      P.C.potential P.J + (P.C.floorPay / 50)^50 < P.C.potential J
  | .learn D => P.C.Circuit D ∧
      (P.C.marks P.J P.U).card < (P.C.marks P.J (insert D P.U)).card
  | .merge H => P.C.Current P.J P.U H ∧ H.card < P.H.card

theorem inspect_ok [P.Valid] : P.OK P.inspect := by
  unfold inspect
  cases e : P.choose P.groups with
  | none => exact P.groups_ok.done e
  | some S => exact P.groups_ok.merge e

theorem review_ok (h : P.C.Sound) (l : P.C.Light P.J) (u : ∀ D ∈ P.U, P.C.Circuit D)
    (t : P.C.Current P.J P.U P.H) (g : P.C.Good P.H P.G) : P.OK P.review := by
  rw [review]
  cases e : takeOne P.alarms with
  | some p =>
    obtain ⟨m,a⟩ := mem_filter.mp (take_mem e)
    have b := a.up (g.simple _ (mem_product.mp m).1) h l
    exact b.replace_spec h l
  | none =>
    cases j : takeOne P.missing with
    | some D =>
      obtain ⟨m,n⟩ := mem_filter.mp (take_mem j)
      refine ⟨g.simple _ m,Core.unseen l t g m ?_ n⟩
      intro A i a
      have k : (D,A) ∈ P.alarms := mem_filter.mpr ⟨mem_product.mpr ⟨m,i⟩,a⟩
      rw [take_none.mp e] at k
      exact notMem_empty _ k
    | none =>
      have c (D) (a : D ∈ P.G.cycles) : P.C.available P.J P.H D := by
        by_contra n
        have k : D ∈ P.missing := mem_filter.mpr ⟨a,n⟩
        rw [take_none.mp j] at k
        exact notMem_empty _ k
      haveI : P.Valid := ⟨h,l,u,t,g,c⟩
      exact P.inspect_ok

end Stage
end Multi
