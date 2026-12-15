import Rounding.Return
import Rounding.Amounts
open Finset
open scoped Classical
noncomputable section
namespace Multi.Site
open DirectedOP DirectedOP.MD
variable {V : Type} [Fintype V] [DecidableEq V] (P : Site V) [P.Valid]
  {z : Copies P.Tile} {us : List (Action P.Tile)}

def combine (us : List (Action P.Tile)) := (us.map P.expand).sum

theorem combined (h : ∀ u ∈ us, P.admissible u) :
    Network P.q P.W (P.combine us) ∧
    fare P.y (P.combine us) ≤ (actionCost P.metric us:ℝ) ∧
    ∀ R ⊆ P.live, Disjoint P.anchors R →
    ∀ a ∈ reached us, a ∈ R → 1 ≤ hits (P.combine us) (pre P.proj R) := by
  induction us with
  | nil =>
    refine ⟨Network.zero ..,?_,by simp [reached]⟩
    simp [combine,actionCost,total]
  | cons u us ih =>
    obtain ⟨x,y,w⟩ := ih (fun r m => h _ (List.mem_cons_of_mem _ m))
    obtain ⟨i,j,k⟩ := P.expand_spec u (h _ List.mem_cons_self)
    have e : P.combine (u::us) = P.expand u + P.combine us := by simp [combine]
    rw [e]
    refine ⟨i.add x,?_,?_⟩
    · change fare P.y _ ≤ ((u.walk.cost P.metric + actionCost P.metric us:ℚ):ℝ)
      rw [fare_add,Rat.cast_add]
      exact add_le_add j y
    intro R r d a m n
    rw [reached_cons,List.mem_append] at m
    rw [hits_add]
    rcases m with f|f
    · exact (k R r d a f n).trans (le_add_of_nonneg_right (hits_nn ..))
    exact (w R r d a f n).trans (le_add_of_nonneg_left (hits_nn ..))

def lift (z : Copies P.Tile) := P.combine (actions P.anchors z)

theorem lift_spec (a : P.small.Answer z) :
    Network P.q P.W (P.lift z) ∧
    fare P.y (P.lift z) ≤ 2 * (P.small.full:ℝ) + 7 * (P.small.extra:ℝ) ∧
    ∀ R ⊆ P.live, R.Nonempty → Disjoint P.anchors R →
      1 ≤ hits (P.lift z) (pre P.proj R) := by
  obtain ⟨h,f,g⟩ := actions_spec P.metric a.support (B:=P.anchors) a.feasible
  obtain ⟨j,k,l⟩ := P.combined (us:=actions P.anchors z) h
  rw [P.bill_cost a.feasible.2.2.1] at g
  refine ⟨j,k.trans (g.trans a.cost),?_⟩
  rintro R m ⟨v,i⟩ b
  exact l R m b v (f v) i

end Multi.Site
