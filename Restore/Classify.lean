import Restore.Plan
set_option synthInstance.maxSize 512
open Finset
open scoped Classical
noncomputable section
namespace Multi.Plan
open Core Track
variable {X I : Type} [Fintype X] [DecidableEq X] [DecidableEq I]
  {P : Plan X I} {u v : X} {B : P.H} {n : P.Node} {e : P.Evt}
  {S : Finset X} {F : Finset P.Evt}

theorem planted_iff : e ∈ P.planted ↔ e ∈ P.all ∧ P.root (P.src e) := chosen_iff
theorem kept_iff : e ∈ P.kept ↔ e ∈ P.free ∧ P.top (P.src e) := chosen_iff
theorem bottom_iff : e ∈ P.bottom ↔ e ∈ P.free ∧ ¬P.top (P.src e) := chosen_iff
theorem free_sub (P : Plan X I) : P.free ⊆ P.all := fun _ k => (free_iff.mp k).1
theorem kept_sub (P : Plan X I) : P.kept ⊆ P.all := fun _ k => P.free_sub (kept_iff.mp k).1
theorem bottom_sub (P : Plan X I) : P.bottom ⊆ P.all :=
  fun _ k => P.free_sub (bottom_iff.mp k).1

namespace Valid
variable (a : P.Valid)
include a

theorem tariff (k : e ∈ P.all) :
    P.C.tariff (P.bare e) = P.base.fee e.1.1 ∧
      ((P.bare e).1 = (P.bare e).2 ∨ 0 < P.C.flow (P.bare e)) := by
  have d := a.positive k
  rw [bare,a.begin_at k,a.end_at k]
  cases r : e.1.1 with
  | inl f =>
    rw [r] at d
    rcases f with j|j
    · exact ⟨rfl,.inr (lt_of_lt_of_le (show 0 < P.C.lower P.H j from d)
        ((a.sound.parts P.H j).2.trans (a.sound.bounds j).2.2))⟩
    have m := lt_of_lt_of_le (show 0 < P.C.trim P.H j from d) (a.sound.trim_le P.H j)
    exact ⟨rfl,.inr ((a.sound.lower_nn P.H j).trans_lt (sub_pos.mp m))⟩
  | inr g =>
    rcases g with x|x <;> exact ⟨by simp [direction,Core.tariff,cross,base,deck],.inl rfl⟩

theorem top_back (k : e ∈ P.free) : P.top (P.dst e) → P.top (P.src e) := by
  have m := P.free_sub k
  have j := (a.free_nodes k).1
  have d := a.positive m
  unfold top
  rw [(a.location (P.src e)).1,a.begin_at m,a.end_at m]
  rw [a.begin_at m] at j
  cases r : e.1.1 with
  | inl f => cases f <;> simp [direction]
  | inr f =>
    rcases f with x|x
    · simp [direction]
    rw [r] at j d
    have z : 0 < P.C.ascent P.H x := d
    exact False.elim ((a.sound.no_lift P.H (v:=x) j).le.not_gt z)

theorem stable : P.moves.fixed P.free P.top := by
  have s := a.unrooted.steady (P:=fun x => ¬P.top x) (fun e b => mt (a.top_back b))
  exact fun e k => ⟨fun m => Classical.byContradiction fun n => (s e k).mpr n m,a.top_back k⟩

theorem kept_bal : P.moves.Conserves P.kept := a.unrooted.restrict a.stable
theorem bottom_bal : P.moves.Conserves P.bottom := a.unrooted.restrict a.stable.neg

theorem top_edge (k : e ∈ P.kept) : 0 < P.C.trim P.H (P.bare e) := by
  obtain ⟨m,g⟩ := kept_iff.mp k
  have f := (a.stable e m).mp g
  have j := P.kept_sub k
  have d := a.positive j
  unfold top at f g
  rw [(a.location _).1,a.begin_at j] at g
  rw [a.end_at j] at f
  rw [bare,a.begin_at j,a.end_at j]
  cases r : e.1.1 with
  | inl l =>
    rw [r] at g d
    rcases l with x|x
    · simp [direction] at g
    exact d
  | inr l =>
    rw [r] at g f
    cases l <;> simp [direction] at g f

theorem bottom_edge (k : e ∈ P.bottom) : 0 < P.C.lower P.H (P.bare e) := by
  obtain ⟨m,g⟩ := bottom_iff.mp k
  have f := (a.stable.neg e m).mp g
  have j := P.bottom_sub k
  have d := a.positive j
  unfold top at f g
  rw [(a.location _).1,a.begin_at j] at g
  rw [a.end_at j] at f
  rw [bare,a.begin_at j,a.end_at j]
  cases r : e.1.1 with
  | inl l =>
    rw [r] at g d
    rcases l with x|x
    · exact d
    simp [direction] at g
  | inr l =>
    rw [r] at g f
    cases l <;> simp [direction] at g f

end Valid
end Multi.Plan
