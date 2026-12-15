import Growth.Driver
import Rounding.Root

open Finset
noncomputable section
namespace DirectedOP.MD
open Multi
variable {V : Type} [DecidableEq V] {f : Subroutine}

def withCover (f : Subroutine) (G : Graph V) (s t : V) (B : ℚ) (hb : 0 ≤ B) :=
  withCore (fromCover f) G s t B hb

theorem withCover_infeasible (f : Subroutine)
    (G : Graph V) (s t : V) (B : ℚ) (hb : 0 ≤ B) :
    withCover f G s t B hb = none ↔ ¬∃ o, G.feasible s t B o :=
  withCore_infeasible _ _ _ _ _ _

theorem withCover_spec (a : SubroutineCorrect f)
    (G : Graph V) (s t : V) (B : ℚ) (hb : 0 ≤ B) {xs : List V}
    (hz : withCover f G s t B hb = some xs) :
    G.feasible s t B xs ∧
      ∀ o, G.feasible s t B o → G.gain s t o ≤ 1200 * G.gain s t xs :=
  withCore_spec (fromCover_ok a) G s t B hb hz

end DirectedOP.MD
