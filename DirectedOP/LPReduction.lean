import DirectedOP.Euler
namespace DirectedOP.MD

variable {V : Type} [DecidableEq V]

def algorithm (lp : LPAlg V) (rnd : RoundAlg V) : TourAlg V :=
  fun J vs D _ _ => unpack D (rnd J vs D (lp J vs D))

theorem algorithm_spec {lp : LPAlg V} {rnd : RoundAlg V}
    (hs : SolvesLP lp) (hr : RoundsLP rnd) :
    ToursCorrect (algorithm lp rnd) := by
  intro J vs D t qs h
  obtain ⟨he,hcost⟩ := rounded_spec hs hr J h
  obtain ⟨hdepot,hv,hc,_⟩ := unpack_spec J h.2.2.2.1 he
  exact ⟨hdepot.1,fun v hm _ => List.mem_flatMap.mp (hv v hm),
    Rat.le_trans (Rat.mul_le_mul_of_nonneg_left hc (Rat.le_of_lt h.2.2.2.2.1)) hcost⟩

def viaLP (lp : LPAlg V) (rnd : RoundAlg V) (G : Graph V)
    (s t : V) (B : Rat) (hb : 0 ≤ B) :=
  withTours (algorithm lp rnd) G s t B hb

theorem viaLP_infeasible (lp : LPAlg V) (rnd : RoundAlg V)
    (G : Graph V) (s t : V) (B : Rat) (hb : 0 ≤ B) :
    viaLP lp rnd G s t B hb = none ↔ ¬ ∃ o, G.feasible s t B o :=
  withTours_infeasible _ G s t B hb

/-- This is a reduction. The interfaces are respectively exact MD-P
optimization and LP-relative Eulerian rounding. -/
theorem viaLP_spec {lp : LPAlg V} {rnd : RoundAlg V}
    (hs : SolvesLP lp) (hr : RoundsLP rnd)
    (G : Graph V) (s t : V) (B : Rat) (hb : 0 ≤ B) {xs : List V}
    (hz : viaLP lp rnd G s t B hb = some xs) :
    G.feasible s t B xs ∧
    ∀ o, G.feasible s t B o → G.gain s t o ≤ 1200 * G.gain s t xs :=
  withTours_spec (algorithm_spec hs hr) G s t B hb hz

end DirectedOP.MD
