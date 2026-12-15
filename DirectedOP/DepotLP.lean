import DirectedOP.Compact

namespace DirectedOP.MD
open Circle
variable {V : Type} [DecidableEq V]

abbrev Arc (V : Type) := V × V
abbrev Flow (V : Type) := List (Arc V × Rat)

def allowed (vs : List V) (e : Arc V) := e.1 ∈ vs ∧ e.2 ∈ vs
def within (vs : List V) (es : List (Arc V)) := ∀ e ∈ es, allowed vs e
def arcTotal (c : V → V → Rat) (es : List (Arc V)) := total (fun e => c e.1 e.2) es
def integral (c : V → V → Rat) (F : Flow V) := total (fun r => r.2 * c r.1.1 r.1.2) F

/-- A finite sparse representation. Parallel terms add and loops cost zero.
The entering-only cut inequalities are equivalent to two-sided inequalities
for a circulation. -/
def Feasible (vs D : List V) (F : Flow V) : Prop :=
  (∀ u ∈ F, allowed vs u.1 ∧ 0 ≤ u.2) ∧
  (∀ v, integral (enters [v]) F = integral (leaves [v]) F) ∧
  ∀ S : List V, S ≠ [] → (∀ v ∈ S, v ∈ vs) → (∀ v ∈ S, v ∉ D) →
    1 ≤ integral (enters S) F

def Optimal (J : Instance V) (vs D : List V) (F : Flow V) :=
  Feasible vs D F ∧ ∀ F', Feasible vs D F' → integral J.d F ≤ integral J.d F'

def pathEdges (s t : V) : List V → List (Arc V)
  | [] => [(s,t)]
  | v::vs => (s,v)::pathEdges v t vs

def edges (q : Circle V) := pathEdges q.base q.base q.body

omit [DecidableEq V] in
theorem path_sum (c : V → V → Rat) (s t : V) (xs : List V) :
    arcTotal c (pathEdges s t xs) = arcSum c s t xs := by
  induction xs generalizing s with
  | nil => change c s t + 0 = c s t; grind
  | cons v xs ih =>
    rw [pathEdges,arcSum,← ih]
    rfl

omit [DecidableEq V] in
theorem path_in {vs : List V} {s t : V} {xs : List V} (hs : s ∈ vs)
    (ht : t ∈ vs) (hm : ∀ x ∈ xs, x ∈ vs) : within vs (pathEdges s t xs) := by
  induction xs generalizing s with
  | nil =>
    intro e h
    have he : e = (s,t) := List.mem_singleton.mp h
    rw [he]
    exact ⟨hs,ht⟩
  | cons v xs ih =>
    have hv := hm v (.head _)
    intro e h
    rcases List.mem_cons.mp h with rfl|he
    · exact ⟨hs,hv⟩
    · exact ih hv (fun x hx => hm x (.tail _ hx)) e he

def witness (t : Rat) (qs : List (Circle V)) : Flow V :=
  (qs.flatMap edges).map (fun e => (e,32/t))

omit [DecidableEq V] in
theorem witness_sum (c : V → V → Rat) (t : Rat) (qs : List (Circle V)) :
    integral c (witness t qs) =
      32/t * total (fun q => arcSum c q.base q.base q.body) qs := by
  rw [integral,witness,total.map,total.scale,total.flatMap]
  apply congrArg (32/t * ·)
  apply total.congr
  intro q _
  exact path_sum _ _ _ _

omit [DecidableEq V] in
theorem witness_cost (J : Instance V) (t : Rat) (qs : List (Circle V)) :
    integral J.d (witness t qs) = 32/t * toursCost J qs := by
  rw [witness_sum]
  apply congrArg (32/t * ·)
  apply total.congr
  intro q _
  exact arc_cost J _ _ _

theorem witness_ok {vs D : List V} {t : Rat} {qs : List (Circle V)}
    (h : TourInput vs D t qs) : Feasible vs D (witness t qs) := by
  obtain ⟨_,_,_,_,ht,hqs,hcut⟩ := h
  refine ⟨?_,?_,?_⟩
  · intro u hu
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hu
    obtain ⟨q,hq,hem⟩ := List.mem_flatMap.mp he
    have hbase : q.base ∈ vs := hqs q hq _ (.head _)
    exact ⟨path_in hbase hbase (fun v hv => hqs q hq v (.tail _ hv)) e hem,
      quotient_nonneg (by decide) ht⟩
  · intro v
    rw [witness_sum,witness_sum]
    exact congrArg (32/t * ·) (circulation_balanced [v] qs)
  · intro S hn hs hd
    have hh := hcut S hn hs hd
    rw [witness_sum]
    apply Rat.le_of_mul_le_mul_right _ ht
    rw [Rat.one_mul,Rat.mul_assoc,Rat.mul_comm _ t,← Rat.mul_assoc,quotient_eq ht]
    exact hh

def Balanced (es : List (Arc V)) :=
  ∀ v, arcTotal (enters [v]) es = arcTotal (leaves [v]) es

def Rooted (vs D : List V) (es : List (Arc V)) :=
  ∀ S : List V, S ≠ [] → (∀ v ∈ S, v ∈ vs) → (∀ v ∈ S, v ∉ D) →
    ∃ e ∈ es, e.1 ∉ S ∧ e.2 ∈ S

def EulerCover (vs D : List V) (es : List (Arc V)) :=
  within vs es ∧ Balanced es ∧ Rooted vs D es

abbrev LPAlg (V : Type) := Instance V → List V → List V → Flow V
abbrev RoundAlg (V : Type) := Instance V → List V → List V → Flow V → List (Arc V)

def SolvesLP (lp : LPAlg V) :=
  ∀ (J : Instance V) (vs D : List V), vs.Nodup → D.Nodup → D ≠ [] → (∀ v ∈ D, v ∈ vs) →
    (∃ F, Feasible vs D F) → Optimal J vs D (lp J vs D)

def RoundsLP (rnd : RoundAlg V) :=
  ∀ (J : Instance V) (vs D : List V) (F : Flow V), vs.Nodup → D.Nodup → D ≠ [] →
    (∀ v ∈ D, v ∈ vs) → Optimal J vs D F →
    let es := rnd J vs D F
    EulerCover vs D es ∧ arcTotal J.d es ≤ 15 * integral J.d F

theorem rounded_spec {lp : LPAlg V} {rnd : RoundAlg V}
    (hs : SolvesLP lp) (hr : RoundsLP rnd) (J : Instance V) {vs D : List V}
    {t : Rat} {qs : List (Circle V)} (h : TourInput vs D t qs) :
    let es := rnd J vs D (lp J vs D)
    EulerCover vs D es ∧ t * arcTotal J.d es ≤ 480 * toursCost J qs := by
  have hw := witness_ok h
  obtain ⟨hn,hd,he,hsub,ht,_⟩ := h
  have ho := hs J vs D hn hd he hsub ⟨_,hw⟩
  obtain ⟨hv,hc⟩ := hr J vs D _ hn hd he hsub ho
  refine ⟨hv,?_⟩
  have hu := ho.2 _ hw
  rw [witness_cost] at hu
  have hmul := Rat.mul_le_mul_of_nonneg_left
    (Rat.le_trans hc (Rat.mul_le_mul_of_nonneg_left hu (by decide))) (Rat.le_of_lt ht)
  have heq : t * (15 * (32 / t * toursCost J qs)) = 480 * toursCost J qs := by
    have hcancel : 32/t*t = 32 := quotient_eq ht
    calc
      _ = 15 * ((32/t*t)*toursCost J qs) := by grind
      _ = _ := by rw [hcancel];grind
  rwa [heq] at hmul

end DirectedOP.MD
