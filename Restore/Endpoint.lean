import Restore.Event
import Labeled.Divert
import Growth.Rank
open Finset
open scoped Classical
noncomputable section
namespace Multi
open PathTSP.Exact
variable {V E J : Type} [Fintype V] [Fintype E] [Fintype J]
  [DecidableEq V] [DecidableEq E] [DecidableEq J]

namespace Track
variable {T : Track V E} {S : Finset V} {Z : J → Finset V}

abbrev Use (V E J : Type) := ChoiceEdge V E J × ℕ

def ingress (T : Track V E) (Z : J → Finset V) (s : V) : V ⊕ J → V
  | .inl x => x
  | .inr j => match takeOne ((T.divert Z).events.filter
      fun e => (T.divert Z).dst e = .inr j) with
    | some e => (T.ends e.1.1).2
    | none => s

def egress (T : Track V E) (Z : J → Finset V) (s : V) : V ⊕ J → V
  | .inl x => x
  | .inr j => match takeOne ((T.divert Z).events.filter
      fun e => (T.divert Z).src e = .inr j) with
    | some e => (T.ends e.1.1).1
    | none => s

theorem singleton_pick {X : Type} {F : Finset X} {x : X}
    (n : F.card = 1) (h : x ∈ F) : takeOne F = some x := by
  obtain ⟨u,rfl⟩ := card_eq_one.mp n
  rw [mem_singleton] at h
  simp [h,takeOne]

namespace Zones
variable (h : T.Zones Z) (s : V) {e : Use V E J}
include h

theorem shares (k : e ∈ (T.divert Z).events) :
    0 < T.mass e.1.1 ∧
    0 < T.share Z (T.ends e.1.1).1 (T.ends e.1.1).2 ((T.divert Z).src e) ∧
    0 < T.share Z (T.ends e.1.1).2 (T.ends e.1.1).1 ((T.divert Z).dst e) :=
  h.margins (h.rounded.support e.1 (lt_of_le_of_lt (Nat.zero_le _) (event_iff.mp k)))

theorem arrives (k : e ∈ (T.divert Z).events) :
    T.ingress Z s ((T.divert Z).dst e) = (T.ends e.1.1).2 := by
  cases m : (T.divert Z).dst e with
  | inl v =>
    have a := (h.shares k).2.2
    rw [m] at a
    exact (share_left a).symm
  | inr j =>
    have u := (h.rounded.arrive (.inr j)).trans (h.portal_count j)
    rw [ingress,singleton_pick u (mem_filter.mpr ⟨k,m⟩)]

theorem departs (k : e ∈ (T.divert Z).events) :
    T.egress Z s ((T.divert Z).src e) = (T.ends e.1.1).1 := by
  cases m : (T.divert Z).src e with
  | inl v =>
    have a := (h.shares k).2.1
    rw [m] at a
    exact (share_left a).symm
  | inr j =>
    have u := (h.rounded.depart (.inr j)).trans (h.portal_count j)
    rw [egress,singleton_pick u (mem_filter.mpr ⟨k,m⟩)]

theorem exists_in (j : J) :
    ∃ e ∈ (T.divert Z).events, (T.divert Z).dst e = .inr j := by
  have u := (h.rounded.arrive (.inr j)).trans (h.portal_count j)
  exact (filter_nonempty_iff.mp (card_pos.mp (Nat.zero_lt_one.trans_eq u.symm)))

theorem exists_out (j : J) :
    ∃ e ∈ (T.divert Z).events, (T.divert Z).src e = .inr j := by
  have u := (h.rounded.depart (.inr j)).trans (h.portal_count j)
  exact (filter_nonempty_iff.mp (card_pos.mp (Nat.zero_lt_one.trans_eq u.symm)))

theorem port (j : J) :
    T.ingress Z s (.inr j) ∈ Z j ∧ T.egress Z s (.inr j) ∈ Z j := by
  constructor
  · obtain ⟨e,k,n⟩ := h.exists_in j
    have a := (h.shares k).2.2
    rw [n] at a
    rw [← n,h.arrives s k]
    exact (share_right a).1
  obtain ⟨e,k,n⟩ := h.exists_out j
  have a := (h.shares k).2.1
  rw [n] at a
  rw [← n,h.departs s k]
  exact (share_right a).1

end Zones
end Track
end Multi
