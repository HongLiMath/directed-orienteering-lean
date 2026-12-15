import Growth.Review
import Growth.Clock

open Finset
open scoped Classical
noncomputable section
namespace Multi.Core
variable {X I : Type} [Fintype X] [DecidableEq X] [DecidableEq I]
  (C : Core X I) {J U H : Finset (Block X)} {f : Subroutine}

def run (f : Subroutine) : ℕ → Finset (Block X) → Finset (Block X) → Finset (Block X) → Copies X
  | 0,_,_,_ => 0
  | n+1,J,U,H =>
    let P : Stage X I := ⟨C,J,U,H,f C H⟩
    match P.review with
    | .answer z => z
    | .restart K => run f n K ∅ K
    | .learn D => run f n J (insert D U) J
    | .merge T => run f n J U T

theorem run_ok (g : SubroutineCorrect f) (h : C.Sound) {n i : ℕ}
    (l : C.Light J) (c : ∀ D ∈ U, C.Circuit D)
    (t : C.Current J U H) (a : C.Advanced J i)
    (b : C.remaining J U H i < n) : C.Answer (C.run f n J U H) := by
  induction n generalizing i J U H with
  | zero => omega
  | succ n ih =>
    let P : Stage X I := ⟨C,J,U,H,f C H⟩
    have d := P.review_ok h l c t (g C H h t.toTiling)
    rw [run]
    change C.Answer (match P.review with
      | .answer z => z
      | .restart K => C.run f n K ∅ K
      | .learn D => C.run f n J (insert D U) J
      | .merge T => C.run f n J U T)
    have e := Nat.le_of_lt_succ b
    cases r : P.review with
    | answer z => rw [r] at d;exact d
    | restart K =>
      rw [r,Stage.OK] at d
      have k : C.Light K := d.1
      have u := a.more (K:=K) d.2
      apply ih k (by simp) (initial h k _) u
      refine lt_of_lt_of_le ?_ e
      apply tick_high _ (Nat.sub_le ..) k.size
      have := u.bound h k
      omega
    | learn D =>
      rw [r,Stage.OK] at d
      have q (A) (m : A ∈ insert D U) : C.Circuit A := by
        rcases mem_insert.mp m with rfl|j
        · exact d.1
        exact c _ j
      apply ih l q (initial h l _) a
      refine lt_of_lt_of_le ?_ e
      apply tick_mid _ l.size
      have x : (C.marks J U).card < (C.marks J (insert D U)).card := d.2
      have y := C.marks_cap l (insert D U)
      omega
    | merge T =>
      rw [r,Stage.OK] at d
      apply ih l c d.1 a
      refine lt_of_lt_of_le ?_ e
      exact Nat.add_lt_add_left d.2 _

end Multi.Core

namespace Multi

def fromCover (f : Subroutine) : Vertebrate := fun {X _I} _ _ _ C =>
  C.run f (Core.fuel (Fintype.card X)) (C.pad ∅) ∅ (C.pad ∅)

theorem fromCover_ok {f : Subroutine} (g : SubroutineCorrect f) :
    VertebrateCorrect (fromCover f) := by
  intro X I _ _ _ C h
  have l := Core.start h
  exact C.run_ok g h l (by simp) (Core.initial h l _) (.inl rfl) (C.max_fuel _ _ _ l.size)

end Multi
