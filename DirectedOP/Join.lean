import DirectedOP.Outer
import DirectedOP.Table
import DirectedOP.Expansion

namespace DirectedOP
variable {V : Type} [DecidableEq V]

abbrev Connect (V : Type) := Instance V → V → V → Rat → Trial V → List (Row V)

def Connection (J : Instance V) (a b : V) (H : Rat) (t : Trial V) (R : List (Row V)) :=
  (∀ r ∈ R, Row.Valid J a b H r) ∧ Row.mass R = 16 ∧ Row.expense R ≤ 544 ∧
  (∀ v, demand J t.y v ≤ Row.hits R v)

def Connects (con : Connect V) : Prop :=
  ∀ (J : Instance V) (a b : V) (H : Rat) (t : Trial V),
    0 ≤ H → (∀ v, J.d a v = 0) → Trial.Valid J a b H t →
    Connection J a b H t (con J a b H t)

def tables (con : Connect V) (J : Instance V) (a b : V) (H : Rat) :=
  con J a b H (chosen J a b H)

theorem tables_correct {con : Connect V} (hcon : Connects con) : TableCorrect (tables con) := by
  intro J a b H hH ha
  have hb : J.d a b ≤ H := by rw [ha];exact hH
  obtain ⟨hv,hp⟩ := chosen_spec J a b H hb ha
  obtain ⟨hr,hm,he,hh⟩ := hcon J a b H _ hH ha hv
  refine ⟨hr,hm,he,?_⟩
  intro o ho
  apply Rat.le_trans (hp o ho)
  apply Rat.mul_le_mul_of_nonneg_left _ (by decide)
  exact dot_mono (fun v _ => J.positive v) (fun v _ => hh v)

def solveWith (con : Connect V) (G : Graph V) (s t : V) (B : Rat) (hb : 0 ≤ B) :=
  G.run (extract (tables con)) s t B hb

theorem solveWith_none (con : Connect V) (G : Graph V) (s t : V) (B : Rat) (hb : 0 ≤ B) :
    solveWith con G s t B hb = none ↔ ¬ ∃ o, G.feasible s t B o :=
  G.run_none_iff _ s t B hb

theorem solveWith_spec {con : Connect V} (hcon : Connects con)
    (G : Graph V) (s t : V) (B : Rat) (hb : 0 ≤ B) {xs : List V}
    (hz : solveWith con G s t B hb = some xs) :
    G.feasible s t B xs ∧
    ∀ o, G.feasible s t B o → G.gain s t o ≤ 1200 * G.gain s t xs :=
  G.run_spec (extract_correct (tables_correct hcon)) s t B hb hz

end DirectedOP
