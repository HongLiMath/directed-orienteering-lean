import DirectedOP.LayerCuts

namespace DirectedOP
open Row
variable {V : Type} [DecidableEq V]

/-- The multi-depot subproblem. All endpoints and costs are ordinary
directed metric data. The LP upper bound is supplied as a list of
closed walks, each weighted 32/t. -/
abbrev TourAlg (V : Type) :=
  Instance V → List V → List V → Rat → List (Circle V) → List (Action V)

def TourInput (vs D : List V) (t : Rat) (qs : List (Circle V)) : Prop :=
  vs.Nodup ∧ D.Nodup ∧ D ≠ [] ∧ (∀ v ∈ D, v ∈ vs) ∧ 0 < t ∧
    (∀ q ∈ qs, ∀ v ∈ q.labels, v ∈ vs) ∧ UnitCuts vs D t qs

def TourOutput (J : Instance V) (vs D : List V) (t : Rat) (qs : List (Circle V))
    (us : List (Action V)) : Prop :=
  (∀ u ∈ us, u.atLabel ∈ D ∧ u.atLabel ∈ u.walk.labels ∧
    ∀ v ∈ u.walk.labels, v ∈ vs) ∧
  (∀ v ∈ vs, v ∉ D → ∃ u ∈ us, v ∈ u.walk.labels) ∧
  t * actionCost J us ≤ 480 * toursCost J qs

def ToursCorrect (alg : TourAlg V) : Prop :=
  ∀ (J : Instance V) (vs D : List V) (t : Rat) (qs : List (Circle V)),
    TourInput vs D t qs → TourOutput J vs D t qs (alg J vs D t qs)

def localWalks (J : Instance V) (y : Vec V) (qs : List (Circle V)) (vs : List V) :=
  bucket (anchorOf J y) (here J y vs) qs

def localTours (alg : TourAlg V) (J : Instance V) (y : Vec V)
    (qs : List (Circle V)) (vs : List V) (R : List (Row V)) :=
  let L := here J y vs
  let t := level J y vs
  let D := depots L R t
  alg J L D t (projectList (anchorOf J y) L (localWalks J y qs vs))

variable {J : Instance V} {y : Vec V} {qs : List (Circle V)} {vs : List V}
    {R : List (Row V)} {a b : V} {H : Rat} {alg : TourAlg V} {f : Reducer V}

theorem localInput (hd : vs.Nodup) (hn : vs ≠ [])
    (hp : ∀ v ∈ vs, 0 < need J y v) (h : Pending J y qs vs R) :
    TourInput (here J y vs) (depots (here J y vs) R (level J y vs)) (level J y vs)
      (projectList (anchorOf J y) (here J y vs) (localWalks J y qs vs)) := by
  have hl : (here J y vs).Nodup := hd.filter _
  refine ⟨hl,hl.filter _,depot_nonempty h hn hp,fun _ h => (in_depots.mp h).1,
    level_pos J y hn hp,?_,layer_cuts h⟩
  exact project_in _ _ _ (anchor_valid J y) (fun _ hm => ((in_bucket _ _ _ _).mp hm).2)

def serve (f : Reducer V) (alg : TourAlg V) (J : Instance V) (y : Vec V)
    (qs : List (Circle V)) (vs : List V) (R : List (Row V)) :=
  batch f J 1 (level J y vs) R (localTours alg J y qs vs R)

theorem serve_spec (hf : Preserves f) (ht : ToursCorrect alg)
    (hd : vs.Nodup) (hn : vs ≠ []) (hp : ∀ v ∈ vs, 0 < need J y v)
    (h : Pending J y qs vs R) (hr : Row.Proper J a b H R)
    (hel : Eligible J b H vs) :
    let S := serve f alg J y qs vs R
    Row.Proper J a b H S ∧ mass S = mass R ∧
    expense S ≤ expense R + 480 * toursCost J (localWalks J y qs vs) ∧
    Grows R S ∧ ∀ v ∈ here J y vs, level J y vs ≤ hits S v := by
  let t := level J y vs
  let L := here J y vs
  let D := depots L R t
  let U := localTours alg J y qs vs R
  let Q := localWalks J y qs vs
  have hout : TourOutput J L D t (projectList (anchorOf J y) L Q) U :=
    ht J _ _ _ _ (localInput hd hn hp h)
  obtain ⟨hu,hcov,hc⟩ := hout
  have hu' : ∀ u ∈ U, Ready J b H t R u := by
    intro u hm
    obtain ⟨h1,h2,h3⟩ := hu u hm
    exact ⟨h2,(in_depots.mp h1).2,fun v hv => hel v ((in_here J y vs v).mp (h3 v hv)).1⟩
  have hpos : 0 ≤ t := Rat.le_of_lt (level_pos J y hn hp)
  obtain ⟨hs,hm,he,hg,hh⟩ := batch_spec hf hr hpos (p:=1) (by decide) Rat.le_refl hu'
  refine ⟨hs,hm,?_,hg,?_⟩
  · have hproj := project_cost_le J _ L Q (anchor_valid J y)
    change expense (batch f J 1 t R U) ≤ expense R + 480 * toursCost J Q
    rw [he,Rat.one_mul]
    grind
  · intro v hv
    by_cases hd : v ∈ D
    · exact Rat.le_trans (in_depots.mp hd).2 (hg v)
    · obtain ⟨u,hu,hv⟩ := hcov v hv hd
      have hw := hh u hu v hv
      rw [Rat.one_mul] at hw
      exact hw

end DirectedOP
