import Labeled.RoundFlow
import Labeled.Propagate
/-! Work with one occurrence per integral unit. The number of
occurrences is bounded by the product of the two input cardinalities. -/
open Finset
open scoped Classical
noncomputable section
namespace Multi
open PathTSP.Exact
variable {V E J : Type} [Fintype V] [Fintype E] [Fintype J]
  [DecidableEq V] [DecidableEq E] [DecidableEq J]

namespace Track
variable {T : Track V E} {F : Finset (E × ℕ)} {e : E × ℕ}

def events (T : Track V E) := univ.biUnion fun e : E => (range (T.copies e)).image (e,·)
def src (T : Track V E) (e : E × ℕ) := (T.ends e.1).1
def dst (T : Track V E) (e : E × ℕ) := (T.ends e.1).2

theorem event_iff : e ∈ T.events ↔ e.2 < T.copies e.1 := by
  rcases e with ⟨i,n⟩
  simp [events,Prod.mk.injEq]

theorem event_sum (T : Track V E) {R : Type} [AddCommMonoid R] (p : E → R) :
    ∑ e ∈ T.events, p e.1 = ∑ i, T.copies i • p i := by
  unfold events
  rw [sum_biUnion]
  · apply sum_congr rfl
    intro e _
    rw [sum_image]
    · simp
    exact fun i _ j _ b => (Prod.mk.inj b).2
  intro i _ j _ n
  apply disjoint_left.mpr
  intro e a b
  obtain ⟨k,_,rfl⟩ := mem_image.mp a
  obtain ⟨l,_,z⟩ := mem_image.mp b
  exact n (Prod.mk.inj z).1.symm

theorem Rounded.size (a : T.Rounded) :
    T.events.card ≤ Fintype.card E * Fintype.card V := by
  have z := T.event_sum (fun _ => (1:ℕ))
  simp only [sum_const,smul_eq_mul,mul_one] at z
  rw [z]
  exact (sum_le_sum (fun e (_ : e ∈ univ) => a.small e)).trans_eq (by simp)

theorem event_price (T : Track V E) :
    ∑ e ∈ T.events, T.fee e.1 = ∑ i, T.fee i * (T.copies i:ℚ) := by
  rw [event_sum]
  simp [nsmul_eq_mul,mul_comm]

theorem event_count (T : Track V E) (d : E → V) (v : V) :
    (T.events.filter (fun e => d e.1 = v)).card = number d T.copies v := by
  have z := T.event_sum (fun i => if d i = v then (1:ℕ) else 0)
  rw [← sum_filter] at z
  simpa [number,smul_eq_mul,mul_ite] using z

theorem Rounded.depart (a : T.Rounded) (v) :
    (T.events.filter (fun e => T.src e = v)).card = T.counts v :=
  (T.event_count (fun i => (T.ends i).1) v).trans (a.source v)

theorem Rounded.arrive (a : T.Rounded) (v) :
    (T.events.filter (fun e => T.dst e = v)).card = T.counts v :=
  (T.event_count (fun i => (T.ends i).2) v).trans (a.target v)

theorem group_price (T : Track V E) {R : Type} [AddCommMonoid R] (d : E × ℕ → V)
    (p : V → R) :
    ∑ e ∈ T.events, p (d e) = ∑ v, (T.events.filter (fun e => d e = v)).card • p v := by
  calc
    _ = ∑ e ∈ T.events, ∑ v, if d e = v then p v else 0 := by simp
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro v _
      rw [← sum_filter,sum_const]

def Conserves (T : Track V E) (F : Finset (E × ℕ)) :=
  ∀ p : V → ℝ, ∑ e ∈ F, p (T.dst e) = ∑ e ∈ F, p (T.src e)

theorem Rounded.conserves (a : T.Rounded) : T.Conserves T.events := by
  intro p
  rw [T.group_price T.dst,T.group_price T.src]
  simp only [a.arrive,a.depart]

end Track
end Multi
