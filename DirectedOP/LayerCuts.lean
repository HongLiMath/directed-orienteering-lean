import DirectedOP.Circulation

namespace DirectedOP
open Row Scale
variable {V : Type} [DecidableEq V]

/-- Only clients lacking sufficient visits need an incoming-cut guarantee. -/
def Pending (J : Instance V) (y : Vec V) (qs : List (Circle V))
    (vs : List V) (R : List (Row V)) :=
  ∀ v ∈ vs, hits R v < level J y vs →
    4 * need J y v ≤ hits R v +
       32 * visits (anchorOf J y) (bucket (anchorOf J y) vs qs) v

def depots (vs : List V) (R : List (Row V)) (t : Rat) :=
  vs.filter fun v => decide (t ≤ hits R v)

theorem in_depots {vs : List V} {R : List (Row V)} {t : Rat} {v : V} :
    v ∈ depots vs R t ↔ v ∈ vs ∧ t ≤ hits R v := by simp [depots]

variable {J : Instance V} {y : Vec V} {qs : List (Circle V)} {vs : List V}
    {R S U : List (Row V)}

theorem pending_grows (h : Pending J y qs vs R) (hg : Grows R S) :
    Pending J y qs vs S := by
  intro v hv hl
  have := hg v
  have hp := h v hv (by grind)
  grind

theorem here_credit (h : Pending J y qs vs R) {v : V} (hv : v ∈ here J y vs)
    (hn : v ∉ depots (here J y vs) R (level J y vs)) :
    level J y vs ≤ 32 * visits (anchorOf J y) (bucket (anchorOf J y) (here J y vs) qs) v := by
  have hl : hits R v < level J y vs := by
    apply Classical.byContradiction
    intro hh
    exact hn (in_depots.mpr ⟨hv,by grind⟩)
  obtain ⟨hm,ht⟩ := (in_here J y vs _).mp hv
  have hp := h v hm hl
  have hz : visits (anchorOf J y) (bucket (anchorOf J y) (later J y vs) qs) v = 0 := by
    apply Eq.trans _ (total.zero (bucket (anchorOf J y) (later J y vs) qs))
    apply total.congr
    intro q hq
    have ha := ((in_bucket _ _ _ _).mp hq).2
    have hb := ((in_later J y vs _).mp ha).2
    have hnot : v ∉ tailSet (anchorOf J y) q := by
      intro he
      have := need_anchor J y he
      grind
    rw [bit,if_neg hnot]
  have he : visits (anchorOf J y) (bucket (anchorOf J y) vs qs) v =
      visits (anchorOf J y) (bucket (anchorOf J y) (here J y vs) qs) v +
      visits (anchorOf J y) (bucket (anchorOf J y) (later J y vs) qs) v :=
    bucket_split J y _ _ _ _
  rw [he,hz,Rat.add_zero] at hp
  grind

theorem first_in {α : Type} (f : α → Nat) {xs : List α} (hn : xs ≠ []) :
    ∃ v ∈ xs, ∀ u ∈ xs, f v ≤ f u := by
  cases he : lightest f xs with
  | none => exact (hn ((lightest_none _ _).mp he)).elim
  | some v => exact ⟨v, lightest_spec f he⟩

theorem layer_cuts (h : Pending J y qs vs R) :
    UnitCuts (here J y vs) (depots (here J y vs) R (level J y vs)) (level J y vs)
    (projectList (anchorOf J y) (here J y vs) (bucket (anchorOf J y) (here J y vs) qs)) := by
  intro X hn hsub hdep
  obtain ⟨v,hv,hfirst⟩ := first_in (rank J y) hn
  have hl := here_credit h (hsub v hv) (hdep v hv)
  have hu := anchor_cut J y (here J y vs) X (bucket (anchorOf J y) (here J y vs) qs)
    (fun _ hm => ((in_bucket _ _ _ _).mp hm).2) hv (hsub v hv) hfirst
  grind

omit [DecidableEq V] in
theorem here_nonempty (hn : vs ≠ []) (hp : ∀ v ∈ vs, 0 < need J y v) :
    here J y vs ≠ [] := by
  obtain ⟨v,hv,he⟩ := peak_mem (needInst J y) hn
  have heq : need J y v = level J y vs := he
  have := hp v hv
  have hm := (in_here J y vs v).mpr ⟨hv,by grind⟩
  intro h
  rw [h] at hm
  contradiction

theorem depot_nonempty (h : Pending J y qs vs R) (hn : vs ≠ [])
    (hp : ∀ v ∈ vs, 0 < need J y v) :
    depots (here J y vs) R (level J y vs) ≠ [] := by
  obtain ⟨v,hv,hfirst⟩ := first_in (rank J y) (here_nonempty hn hp)
  intro he
  have hn' : v ∉ depots (here J y vs) R (level J y vs) := by simp [he]
  have hl := here_credit h hv hn'
  have hz : visits (anchorOf J y) (bucket (anchorOf J y) (here J y vs) qs) v = 0 := by
    apply Eq.trans _ (total.zero (bucket (anchorOf J y) (here J y vs) qs))
    apply total.congr
    intro q hq
    rw [bit,if_neg]
    intro hmem
    have h1 := hfirst _ ((in_bucket _ _ _ _).mp hq).2
    have h2 := (earlier J y q hmem).2
    omega
  have := level_pos J y hn hp
  grind

theorem pending_later (h : Pending J y qs vs R) (hg : Grows R S)
    (hfresh : ∀ v, 2 * hits S v < level J y vs →
      hits R v + 32 * visits (anchorOf J y) (bucket (anchorOf J y) (here J y vs) qs) v ≤ hits S v) :
    Pending J y qs (later J y vs) S := by
  intro v hv hl
  have hd := level_drop J y vs
  have := hg v
  have hh := (in_later J y vs v).mp hv
  have hpos := need_nonneg J y v
  have hlow : 2 * hits S v < level J y vs := by grind
  have hrem := h v hh.1 (by grind)
  have he : visits (anchorOf J y) (bucket (anchorOf J y) vs qs) v =
      visits (anchorOf J y) (bucket (anchorOf J y) (here J y vs) qs) v +
      visits (anchorOf J y) (bucket (anchorOf J y) (later J y vs) qs) v :=
    bucket_split J y _ _ _ _
  have := hfresh v hlow
  rw [he] at hrem
  grind

end DirectedOP
