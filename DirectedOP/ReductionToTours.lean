import DirectedOP.Normalize
namespace DirectedOP

variable {V : Type} [DecidableEq V]

def connect (f : Reducer V) (alg : TourAlg V) (J : Instance V) (_a _b : V) (H : Rat)
    (t : Trial V) := Row.normalize (Scale.count J : Rat) H (rawTable f alg J t)

theorem connect_spec {f : Reducer V} {alg : TourAlg V}
    (hf : Preserves f) (ht : ToursCorrect alg) : Connects (connect f alg) := by
  intro J a b H t hH _ hv
  obtain ⟨hr,hm,he,hh⟩ := raw_spec hf ht hv
  exact Row.normalize_spec hr hH (Scale.positive (Scale.count_pos J a)) hm he
    (d:=demand J t.y) hh

def directed (f : Reducer V) (alg : TourAlg V)
    (G : Graph V) (s t : V) (B : Rat) (hb : 0 ≤ B) :=
  solveWith (connect f alg) G s t B hb

theorem directed_infeasible (f : Reducer V) (alg : TourAlg V)
    (G : Graph V) (s t : V) (B : Rat) (hb : 0 ≤ B) :
    directed f alg G s t B hb = none ↔ ¬ ∃ o, G.feasible s t B o :=
  solveWith_none _ G s t B hb

theorem reduction_to_tours {f : Reducer V} {alg : TourAlg V}
    (hf : Preserves f) (ht : ToursCorrect alg)
    (G : Graph V) (s t : V) (B : Rat) (hb : 0 ≤ B) {xs : List V}
    (hz : directed f alg G s t B hb = some xs) :
    G.feasible s t B xs ∧
    ∀ o, G.feasible s t B o → G.gain s t o ≤ 1200 * G.gain s t xs :=
  solveWith_spec (connect_spec hf ht) G s t B hb hz

/-- Without recompression the same mathematical guarantee holds, but
the number of rows need not be polynomial. -/
theorem uncompressed_spec {alg : TourAlg V} (ht : ToursCorrect alg)
    (G : Graph V) (s t : V) (B : Rat) (hb : 0 ≤ B) {xs : List V}
    (hz : directed (fun _ R => R) alg G s t B hb = some xs) :
    G.feasible s t B xs ∧
    ∀ o, G.feasible s t B o → G.gain s t o ≤ 1200 * G.gain s t xs :=
  reduction_to_tours identity_preserves ht G s t B hb hz

end DirectedOP
