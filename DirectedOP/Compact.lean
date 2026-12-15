import DirectedOP.Move

namespace DirectedOP.Compress
open Row Linear
variable {V : Type} [DecidableEq V]
  {J : Instance V} {a b : V} {H : Rat} {R : List (Row V)}

theorem live_spec (hr : Row.Proper J a b H R) :
    Row.Proper J a b H (live R) ∧ Same (live R) R := by
  have hm := live_totals hr (fun _ => 1)
  simp only [Rat.mul_one] at hm
  exact ⟨fun _ h => hr _ (List.mem_filter.mp h).1,hm,
    live_totals hr extra,fun v => live_totals hr (fun r => bit r.path v)⟩

theorem same_trans {U W : List (Row V)} (h : Same R U) (h' : Same U W) : Same R W :=
  ⟨h.1.trans h'.1,h.2.1.trans h'.2.1,fun v => (h.2.2 v).trans (h'.2.2 v)⟩

def reduce (J : Instance V) (R : List (Row V)) : Nat → List (Row V)
  | 0 => R
  | k+1 =>
    if R.length ≤ J.vertices.length+2 then R
    else reduce J (live (shift J R)) k

theorem reduce_spec (hr : Row.Proper J a b H R) (k : Nat) (hk : R.length ≤ k) :
    Row.Proper J a b H (reduce J R k) ∧ Same (reduce J R k) R ∧
      (reduce J R k).length ≤ J.vertices.length+2 := by
  induction k generalizing R with
  | zero =>
    rw [reduce]
    exact ⟨hr,same_refl _,by omega⟩
  | succ k ih =>
    rw [reduce]
    split
    · exact ⟨hr,same_refl _,by assumption⟩
    · rename_i h
      obtain ⟨hs,hse,hl,⟨r,hm,hz⟩⟩ := shift_spec hr (by omega)
      have hlt : (live (shift J R)).length < (shift J R).length := by
        apply filter_short _ _ hm
        simp [hz]
      obtain ⟨hu,hue⟩ := live_spec hs
      obtain ⟨hv,hve,hlen⟩ := ih hu (by omega)
      exact ⟨hv,same_trans hve (same_trans hue hse),hlen⟩

def compact (J : Instance V) (R : List (Row V)) := reduce J R R.length

theorem compact_preserves : Preserves (V:=V) compact := by
  intro J a b H R hr
  obtain ⟨h1,h2,_⟩ := reduce_spec hr R.length (Nat.le_refl _)
  exact ⟨h1,h2⟩

theorem compact_size (hr : Row.Proper J a b H R) :
    (compact J R).length ≤ J.vertices.length+2 :=
  (reduce_spec hr R.length (Nat.le_refl _)).2.2

end DirectedOP.Compress

namespace DirectedOP

variable {V : Type} [DecidableEq V]

def withTours (alg : TourAlg V) (G : Graph V) (s t : V) (B : Rat) (hb : 0 ≤ B) :=
  directed Compress.compact alg G s t B hb

theorem withTours_infeasible (alg : TourAlg V)
    (G : Graph V) (s t : V) (B : Rat) (hb : 0 ≤ B) :
    withTours alg G s t B hb = none ↔ ¬ ∃ o, G.feasible s t B o :=
  directed_infeasible _ alg G s t B hb

theorem withTours_spec {alg : TourAlg V} (ht : ToursCorrect alg)
    (G : Graph V) (s t : V) (B : Rat) (hb : 0 ≤ B) {xs : List V}
    (hz : withTours alg G s t B hb = some xs) :
    G.feasible s t B xs ∧
    ∀ o, G.feasible s t B o → G.gain s t o ≤ 1200 * G.gain s t xs :=
  reduction_to_tours Compress.compact_preserves ht G s t B hb hz

end DirectedOP
