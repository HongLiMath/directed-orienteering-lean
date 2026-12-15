import DirectedOP.Depot
namespace DirectedOP
open Row
variable {V : Type} [DecidableEq V]

def directInsert (f : Reducer V) (J : Instance V) (y : Vec V)
    (qs : List (Circle V)) (vs : List V) (R : List (Row V)) :=
  let t := level J y vs
  batch f J (portion t) t R (outgoing (anchorOf J y) (localWalks J y qs vs))

def process (f : Reducer V) (alg : TourAlg V) (J : Instance V) (y : Vec V)
    (qs : List (Circle V)) (vs : List V) (R : List (Row V)) :=
  directInsert f J y qs vs (serve f alg J y qs vs R)

def backlog (J : Instance V) (y : Vec V) (qs : List (Circle V)) (vs : List V) :=
  toursCost J (bucket (anchorOf J y) vs qs)

theorem backlog_split (J : Instance V) (y : Vec V) (qs : List (Circle V)) (vs : List V) :
    backlog J y qs vs = toursCost J (localWalks J y qs vs) +
      backlog J y qs (later J y vs) := bucket_split J y _ _ _ _

variable {J : Instance V} {y : Vec V} {qs : List (Circle V)} {vs : List V}
    {R : List (Row V)} {a b : V} {H : Rat} {alg : TourAlg V} {f : Reducer V}

theorem insert_spec (hf : Preserves f) (h : Pending J y qs vs R)
    (ht : 0 < level J y vs) (hr : Row.Proper J a b H R)
    (hq : ∀ q ∈ qs, Eligible J b H q.labels)
    (hh : ∀ v ∈ here J y vs, level J y vs ≤ hits R v) :
    let S := directInsert f J y qs vs R
    Row.Proper J a b H S ∧ mass S = mass R ∧
    expense S ≤ expense R + 64 * toursCost J (localWalks J y qs vs) ∧
    Grows R S ∧ Pending J y qs (later J y vs) S := by
  let t := level J y vs
  let Q := localWalks J y qs vs
  let U := outgoing (anchorOf J y) Q
  have hu : ∀ u ∈ U, Ready J b H t R u := by
    intro u hm
    obtain ⟨q,hmem,rfl⟩ := List.mem_map.mp hm
    obtain ⟨h1,h2⟩ := (in_bucket _ _ _ q).mp hmem
    exact ⟨anchor_valid J y q,hh _ h2,hq q h1⟩
  obtain ⟨h1,h2,hcost,_⟩ := portion_spec ht
  obtain ⟨hs,hm,he,hg,_⟩ := batch_spec hf hr (Rat.le_of_lt ht) h1 h2 hu
  refine ⟨hs,hm,?_,hg,pending_later h hg (fun v hl => batch_fresh hf hr ht hu v hl)⟩
  have heq : actionCost J U = toursCost J Q := by
    unfold U outgoing actionCost
    rw [total.map]
    rfl
  have hu' := Rat.mul_le_mul_of_nonneg_right hcost (tours_nonneg J Q)
  change expense (batch f J (portion t) t R U) ≤ expense R + 64 * toursCost J Q
  rw [he,heq]
  exact Rat.add_le_add_left.mpr hu'

theorem process_spec (hf : Preserves f) (ht : ToursCorrect alg)
    (hd : vs.Nodup) (hn : vs ≠ []) (hp : ∀ v ∈ vs, 0 < need J y v)
    (h : Pending J y qs vs R) (hr : Row.Proper J a b H R)
    (hel : Eligible J b H vs) (hq : ∀ q ∈ qs, Eligible J b H q.labels) :
    let S := process f alg J y qs vs R
    Row.Proper J a b H S ∧ mass S = mass R ∧
    expense S + 544 * backlog J y qs (later J y vs) ≤ expense R + 544 * backlog J y qs vs ∧
    Grows R S ∧ (∀ v ∈ here J y vs, need J y v ≤ hits S v) ∧
    Pending J y qs (later J y vs) S := by
  obtain ⟨hr',hm,he,hg,hh⟩ := serve_spec hf ht hd hn hp h hr hel
  obtain ⟨hs,hm',he',hg',hp'⟩ := insert_spec hf (pending_grows h hg)
    (level_pos J y hn hp) hr' hq hh
  refine ⟨hs,hm'.trans hm,?_,grows_trans hg hg',?_,hp'⟩
  · rw [backlog_split J y qs vs]
    unfold process
    grind
  · intro v hv
    exact Rat.le_trans (level_upper J y ((in_here J y vs v).mp hv).1)
      (Rat.le_trans (hh v hv) (hg' v))

def layers (f : Reducer V) (alg : TourAlg V) (J : Instance V) (y : Vec V)
    (qs : List (Circle V)) (vs : List V) (R : List (Row V)) : Nat → List (Row V)
  | 0 => R
  | k+1 =>
    if vs = [] then R
    else layers f alg J y qs (later J y vs) (process f alg J y qs vs R) k

theorem layers_spec (hf : Preserves f) (ht : ToursCorrect alg)
    (hd : vs.Nodup) (hp : ∀ v ∈ vs, 0 < need J y v)
    (h : Pending J y qs vs R) (hr : Row.Proper J a b H R)
    (hel : Eligible J b H vs) (hq : ∀ q ∈ qs, Eligible J b H q.labels)
    (k : Nat) (hk : vs.length ≤ k) :
    let S := layers f alg J y qs vs R k
    Row.Proper J a b H S ∧ mass S = mass R ∧
    expense S ≤ expense R + 544 * backlog J y qs vs ∧
    Grows R S ∧ ∀ v ∈ vs, need J y v ≤ hits S v := by
  induction k generalizing R vs with
  | zero =>
    have he : vs = [] := by simpa using hk
    subst vs
    have hb : 0 ≤ backlog J y qs [] := tours_nonneg _ _
    exact ⟨hr,rfl,by rw [layers]; grind,grows_refl _,by simp⟩
  | succ k ih =>
    rw [layers]
    split
    · rename_i he
      subst vs
      have hb : 0 ≤ backlog J y qs [] := tours_nonneg _ _
      exact ⟨hr,rfl,by grind,grows_refl _,by simp⟩
    · rename_i hn
      obtain ⟨hs,hm,he,hg,hh,hpend⟩ := process_spec hf ht hd hn hp h hr hel hq
      have hlen := shrink J y hn hp
      have sub := fun v hv => ((in_later J y vs v).mp hv).1
      obtain ⟨hu,hm',he',hg',hh'⟩ := ih (vs:=later J y vs) (hd.filter _)
        (fun v hv => hp v (sub v hv)) hpend hs (fun v hv => hel v (sub v hv)) (by omega)
      refine ⟨hu,hm'.trans hm,Rat.le_trans he' he,grows_trans hg hg',?_⟩
      intro v hv
      by_cases h0 : 2 * need J y v ≤ level J y vs
      · exact hh' v ((in_later J y vs _).mpr ⟨hv,h0⟩)
      exact Rat.le_trans (hh v ((in_here J y vs _).mpr ⟨hv,by grind⟩)) (hg' v)

end DirectedOP
