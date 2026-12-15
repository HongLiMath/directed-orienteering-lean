import Rounding.Assemble
import Rounding.Glue

open Finset
open scoped Classical
noncomputable section
namespace Multi
open PathTSP.Exact

variable {V : Type} [DecidableEq V] {alg : Vertebrate}

def fromCore (alg : Vertebrate) : LamAlg V :=
  fun U q L y => Site.solve alg (Fintype.card V + 1) (Site.root U q L y)

theorem fromCore_ok (a : VertebrateCorrect alg) : LamCorrect (fromCore (V:=V) alg) := by
  intro inst U q L y l
  let P := Site.root U q L y
  let z := Site.solve alg (Fintype.card V + 1) P
  haveI : P.Valid := Site.root_valid l
  have h : P.Certified z := P.solve_spec a (Nat.lt_succ_of_le (card_le_univ _))
  change LaminarAnswer U q y z
  refine ⟨?_,⟨fun e => Nat.cast_nonneg _,fun e m => False.elim (m (mem_univ _)),
    h.net.balanced,?_⟩,?_⟩
  · intro e m
    have k : z e ≠ 0 := by simpa [liftNat] using m
    have p : 0 < q e := (h.net.used e k).2.2
    simpa [vector] using p
  · intro S n s
    apply h.reach S (subset_univ _) n
    exact disjoint_left.mpr fun _ i j => (mem_sdiff.mp i).2 (s j)
  have b := h.bound
  have t : P.F = L := all_inner l
  have e : P.boundary = 0 := by
    unfold Site.boundary
    exact if_neg (no_whole l)
  rw [e,Rat.cast_zero,mul_zero,add_zero,t] at b
  rw [← mass_eq l]
  exact b

end Multi

namespace DirectedOP.MD
open Multi
variable {V : Type} [DecidableEq V] {alg : Vertebrate}

def withCore (alg : Vertebrate) (G : Graph V) (s t : V) (B : ℚ) (hb : 0 ≤ B) :=
  withLaminar (fromCore alg) G s t B hb

theorem withCore_infeasible (alg : Vertebrate)
    (G : Graph V) (s t : V) (B : ℚ) (hb : 0 ≤ B) :
    withCore alg G s t B hb = none ↔ ¬∃ o, G.feasible s t B o :=
  withLaminar_infeasible _ G s t B hb

theorem withCore_spec (a : VertebrateCorrect alg)
    (G : Graph V) (s t : V) (B : ℚ) (hb : 0 ≤ B) {xs : List V}
    (hz : withCore alg G s t B hb = some xs) :
    G.feasible s t B xs ∧
      ∀ o, G.feasible s t B o → G.gain s t o ≤ 1200 * G.gain s t xs :=
  withLaminar_spec (fromCore_ok a) G s t B hb hz

end DirectedOP.MD
