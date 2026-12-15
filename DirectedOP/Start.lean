import DirectedOP.Process

namespace DirectedOP
open Row Scale
variable {V : Type} [DecidableEq V]

def seedRow (z : Decomp V) : Row V := ⟨z.seed,16,0,[]⟩
def initial (zs : List (Decomp V)) := zs.map seedRow
def circles (zs : List (Decomp V)) := zs.flatMap Decomp.circles

omit [DecidableEq V] in
theorem initial_mass (zs : List (Decomp V)) :
    mass (initial zs) = (zs.length : Rat) * 16 := by
  unfold mass initial
  rw [total.map]
  exact total.constant _ _

omit [DecidableEq V] in
theorem initial_expense (zs : List (Decomp V)) : expense (initial zs) = 0 := by
  unfold expense initial
  rw [total.map]
  simp [seedRow,total.zero]

theorem initial_hits (zs : List (Decomp V)) (A : Anchor V) (v : V) :
    4 * total (fun z => Decomp.credit A z v) zs ≤
      hits (initial zs) v + 32 * visits A (circles zs) v := by
  unfold hits initial visits circles
  rw [total.map,total.flatMap,← total.scale,← total.scale,← total.add]
  apply total.mono
  intro z _
  have := (bit_bounds z.seed v).1
  simp only [seedRow,Decomp.credit]
  grind

variable {J : Instance V} {a b : V} {H : Rat} {z : Decomp V}
    {y : Vec V} {zs : List (Decomp V)}

omit [DecidableEq V] in
theorem seed_info (h : ValidResponse J a b H z) :
    Sound J a b H (seedRow z) ∧ toursCost J z.circles ≤ H := by
  obtain ⟨hc,_,hv⟩ := h
  have ht := tours_nonneg J z.circles
  have hn := Rat.le_trans (J.nonneg a b) (direct_le J a b z.seed)
  change length J a b z.seed + toursCost J z.circles ≤ H at hc
  exact ⟨⟨by change (0 : Rat) ≤ 16;decide,Rat.le_refl,fun v h => hv v (.inl h),
    by change length J a b z.seed ≤ H+0;grind⟩, by grind⟩

omit [DecidableEq V] in
theorem samples_cost (hs : ∀ z ∈ zs, ValidResponse J a b H z) :
    toursCost J (circles zs) ≤ (zs.length : Rat)*H := by
  unfold toursCost circles
  rw [total.flatMap, ← total.constant]
  exact total.mono (fun z h => (seed_info (hs z h)).2)

theorem active_eligible (hc : Covered J a b H (anchorOf J y) y zs) :
    Eligible J b H (active J y) := by
  intro v hv
  have hn := (in_active J y v).mp hv
  apply Classical.byContradiction
  intro h
  have hz : total (fun z => Decomp.credit (anchorOf J y) z v) zs = 0 := by
    apply Eq.trans _ (total.zero zs)
    apply total.congr
    intro z hz
    exact Decomp.credit_eligible _ (hc.2.1 z hz).2.2 v (by grind)
  have hh : need J y v ≤ _ := hc.2.2 v
  rw [hz] at hh
  grind

theorem active_visits (J : Instance V) (y : Vec V) (v : V) (hv : v ∈ active J y)
    (qs : List (Circle V)) :
    visits (anchorOf J y) (bucket (anchorOf J y) (active J y) qs) v =
      visits (anchorOf J y) qs v := by
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    by_cases h : anchorOf J y q ∈ active J y
    · unfold visits bucket at *
      rw [List.filter_cons_of_pos (by simp [h]),total,total,ih]
    · have he : v ∉ tailSet (anchorOf J y) q := by
        intro hmem
        apply h
        apply (in_active J y _).mpr
        have := need_anchor J y hmem
        have := (in_active J y _).mp hv
        grind
      unfold visits bucket at *
      rw [List.filter_cons_of_neg (by simp [h]),total,ih,bit,if_neg he,Rat.zero_add]

theorem initial_pending (hc : Covered J a b H (anchorOf J y) y zs) :
    Pending J y (circles zs) (active J y) (initial zs) := by
  intro v hv _
  rw [active_visits J y v hv]
  have h1 : need J y v ≤ _ := hc.2.2 v
  have h2 := initial_hits zs (anchorOf J y) v
  grind

def rawTable (f : Reducer V) (alg : TourAlg V) (J : Instance V) (t : Trial V) :=
  layers f alg J t.y (circles t.samples) (active J t.y) (initial t.samples) J.vertices.length

theorem raw_spec {f : Reducer V} {alg : TourAlg V} (hf : Preserves f)
    (ht : ToursCorrect alg) {t : Trial V} (hv : Trial.Valid J a b H t) :
    let S := rawTable f alg J t
    Row.Proper J a b H S ∧ mass S = (count J : Rat)*16 ∧
    expense S ≤ 544 * ((count J : Rat)*H) ∧
    ∀ v, need J t.y v ≤ hits S v := by
  obtain ⟨_,hc⟩ := hv
  have hp : ∀ v ∈ active J t.y, 0 < need J t.y v := fun v h => (in_active _ _ _).mp h
  have hi : Row.Proper J a b H (initial t.samples) := by
    intro r h
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp h
    exact (seed_info (hc.2.1 z hz)).1
  have hq : ∀ q ∈ circles t.samples, Eligible J b H q.labels := by
    intro q h
    obtain ⟨z,hz,hq⟩ := List.mem_flatMap.mp h
    exact fun v h => (hc.2.1 z hz).2.2 _ (.inr ⟨q,hq,h⟩)
  obtain ⟨hs,hm,he,_,hh⟩ := layers_spec hf ht (J.once.filter _) hp (initial_pending hc)
    hi (active_eligible hc) hq J.vertices.length (List.length_filter_le _ _)
  refine ⟨hs,?_,?_,?_⟩
  · exact hm.trans ((initial_mass t.samples).trans (by rw [hc.1]))
  · rw [initial_expense,Rat.zero_add] at he
    apply Rat.le_trans he
    apply Rat.mul_le_mul_of_nonneg_left _ (by decide)
    apply Rat.le_trans (bucket_le _ _ _ _)
    have h := samples_cost hc.2.1
    rwa [hc.1] at h
  · intro v
    by_cases hv : 0 < need J t.y v
    · exact hh v ((in_active J t.y v).mpr hv)
    · exact Rat.le_trans (by grind : need J t.y v ≤ 0) (hit_box hs v).1

end DirectedOP
