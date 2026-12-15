import Rounding.Laminar
open Finset
open scoped Classical
noncomputable section
namespace DirectedOP.MD
open Multi PathTSP.Exact
variable {V : Type} [DecidableEq V]

def rooted [Fintype V] (alg : LamAlg V) (J : Instance V) (vs D : List V) :=
  output vs (Multi.compose alg (active vs) (clients vs D) (costs J))

theorem rooted_spec [Fintype V] {alg : LamAlg V} (a : LamCorrect alg)
    (J : Instance V) {vs D : List V} {F : Flow V} (h : Feasible vs D F) :
    EulerCover vs D (rooted alg J vs D) ∧
    arcTotal J.d (rooted alg J vs D) ≤ 15 * integral J.d F := by
  have u := compose_spec a (c:=costs J) (fun e => J.nonneg e.1 e.2) (toAdm h)
  obtain ⟨e,w⟩ := output_spec J u.1
  refine ⟨e,?_⟩
  rw [← Rat.cast_le (K:=ℝ),Rat.cast_mul,Rat.cast_ofNat,(collect_rep F) J.d,rooted,w]
  exact u.2

def lamRound (alg : LamAlg V) : RoundAlg V :=
  fun J vs D _ =>
    letI := finiteIndex J
    rooted alg J vs D

theorem lam_rounds {alg : LamAlg V} (a : LamCorrect alg) : RoundsLP (lamRound alg) := by
  intro J vs D F _ _ _ _ h
  letI := finiteIndex J
  exact rooted_spec a J h.1

/-- Skip the redundant solve that a generic RoundsLP program would incur. -/
def tours (alg : LamAlg V) : TourAlg V :=
  fun J vs D _ _ =>
    letI := finiteIndex J
    unpack D (rooted alg J vs D)

theorem tours_ok {alg : LamAlg V} (a : LamCorrect alg) : ToursCorrect (tours alg) := by
  intro J vs D t qs h
  exact algorithm_spec exactLP_ok (lam_rounds a) J vs D t qs h

def withLaminar (alg : LamAlg V) (G : Graph V) (s t : V) (B : ℚ) (hb : 0 ≤ B) :=
  withTours (tours alg) G s t B hb

theorem withLaminar_infeasible (alg : LamAlg V)
    (G : Graph V) (s t : V) (B : ℚ) (hb : 0 ≤ B) :
    withLaminar alg G s t B hb = none ↔ ¬ ∃ o, G.feasible s t B o :=
  withTours_infeasible _ G s t B hb

theorem withLaminar_spec {alg : LamAlg V} (a : LamCorrect alg)
    (G : Graph V) (s t : V) (B : ℚ) (hb : 0 ≤ B) {xs : List V}
    (hz : withLaminar alg G s t B hb = some xs) :
    G.feasible s t B xs ∧
      ∀ o, G.feasible s t B o → G.gain s t o ≤ 1200 * G.gain s t xs :=
  withTours_spec (tours_ok a) G s t B hb hz

end DirectedOP.MD
