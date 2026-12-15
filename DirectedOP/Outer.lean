import DirectedOP.Anchor
namespace DirectedOP
open Scale

structure Trial (V : Type) where
  y : Vec V
  samples : List (Decomp V)

variable {V : Type} [DecidableEq V] (J : Instance V) (a b : V) (H : Rat)

def Trial.Valid (t : Trial V) :=
  Box 1 t.y ∧ Covered J a b H (anchorOf J t.y) t.y t.samples

/-- The iterate is represented on the scale D = n T². A failed trial
subtracts unscaled integer prices. A successful trial increases in the
direction of prizes, ignoring vertices that cannot occur. -/
def trials (X : Vec V) : Nat → List (Trial V)
  | 0 => []
  | k+1 =>
    let y := dense J (unitVec J X)
    match check J a b H (anchorOf J y) y with
    | .inl q => trials (dense J (step J X (asRat q))) k
    | .inr zs => ⟨y,zs⟩ :: trials (dense J (step J X (ascent J b H))) k

theorem trials_valid (hb : J.d a b ≤ H) (X : Vec V) (k : Nat) (hx : Box (span J) X) :
    (trials J a b H X k).length ≤ k ∧
    ∀ t ∈ trials J a b H X k, Trial.Valid J a b H t := by
  induction k generalizing X with
  | zero => simp [trials]
  | succ k ih =>
    let y := unitVec J X
    have hy := unit_box J a hx
    have h := check_spec J a b H (anchorOf J y) y (anchor_valid _ _) hb hy
    simp only [trials,dense_eq]
    cases he : check J a b H (anchorOf J y) y with
    | inl q =>
      rw [he] at h
      obtain ⟨hl,hv⟩ := ih _ (step_box J X (asRat q))
      exact ⟨Nat.le.step hl,hv⟩
    | inr zs =>
      rw [he] at h
      obtain ⟨hl,hv⟩ := ih _ (step_box J X (ascent J b H))
      refine ⟨Nat.succ_le_succ hl,?_⟩
      intro t ht
      rcases List.mem_cons.mp ht with rfl|h'
      · exact ⟨hy,h⟩
      · exact hv _ h'

omit [DecidableEq V] in
theorem step_count {X g u : Vec V} {k : Nat}
    (he : potential J (step J X g) u + span J ≤ potential J X u)
    (hi : (k : Rat) * span J ≤ potential J (step J X g) u) :
    ((k+1 : Nat) : Rat) * span J ≤ potential J X u := by
  rw [Rat.natCast_add,Rat.add_mul]
  change _ + 1 * _ ≤ _
  rw [Rat.one_mul]
  grind

theorem trials_progress (hb : J.d a b ≤ H) {o : List V}
    (ho : length J a b o ≤ H)
    (X : Vec V) (k : Nat) (hx : Box (span J) X)
    (hbad : ∀ t ∈ trials J a b H X k, ¬ Enough J b H t.y o) :
    (k : Rat) * span J ≤ potential J X (bit o) := by
  induction k generalizing X with
  | zero =>
    change 0 * _ ≤ _
    rw [Rat.zero_mul]
    exact energy_nonneg _ _
  | succ k ih =>
    let y := unitVec J X
    have hu : Box 1 (bit o) := bit_bounds o
    have hy := unit_box J a hx
    have h := check_spec J a b H (anchorOf J y) y (anchor_valid _ _) hb hy
    simp only [trials,dense_eq] at hbad
    cases he : check J a b H (anchorOf J y) y with
    | inl q =>
      rw [he,CheckSpec] at h
      have hq : ∀ v, -(count J : Rat) ≤ asRat q v ∧ asRat q v ≤ count J := by
        intro v
        have hn : 0 ≤ asRat q v := Rat.natCast_nonneg
        have hh : asRat q v ≤ count J := Rat.natCast_le_natCast.mpr (h.1 v)
        grind
      have dec := step_decrease J a X (asRat q) (bit o) hu hq (h.2 o ho)
      apply step_count J dec
      apply ih _ (step_box J X (asRat q))
      change ∀ t ∈ (match check J a b H (anchorOf J y) y with
        | .inl d => trials J a b H (step J X (asRat d)) k
        | .inr zs => (Trial.mk y zs)::trials J a b H (step J X (ascent J b H)) k),
          ¬ Enough J b H t.y o at hbad
      rw [he] at hbad
      exact hbad
    | inr zs =>
      change ∀ t ∈ (match check J a b H (anchorOf J y) y with
        | .inl d => trials J a b H (step J X (asRat d)) k
        | .inr zs => (Trial.mk y zs)::trials J a b H (step J X (ascent J b H)) k),
          ¬ Enough J b H t.y o at hbad
      rw [he] at hbad
      have low : ¬ Enough J b H y o := hbad ⟨y,zs⟩ (.head _)
      have hgap := ascent_gap J b H a hy (eligible_of_length J _ _ ho) low
      have dec := step_decrease J a X _ _ hu (ascent_bounds J b H) hgap
      exact step_count J dec (ih _ (step_box J X _) (fun t ht => hbad t (.tail _ ht)))

def history := trials J a b H (fun _ => 0) (rounds J)

theorem history_good (hb : J.d a b ≤ H) {o : List V} (ho : length J a b o ≤ H) :
    ∃ t ∈ history J a b H, Enough J b H t.y o := by
  apply Classical.byContradiction
  intro hn
  have hi : Box (span J) (fun _ : V => 0) := fun _ => ⟨Rat.le_refl,span_nonneg J⟩
  have h1 := trials_progress J a b H hb ho _ (rounds J) hi
    (fun t ht hg => hn ⟨t,ht,hg⟩)
  have h2 := rounds_exceed J a (u:=bit o) (bit_bounds o)
  grind



def chooseTrial (ts : List (Trial V)) :=
  (minimumBy (fun t => -merit J t.y) ts).getD ⟨fun _ => 0,[]⟩

def chosen := chooseTrial J (history J a b H)

theorem choose_mem {α : Type} (f : α → Rat) (xs : List α) (d : α)
    {x : α} (hx : x ∈ xs) :
    let u := (minimumBy f xs).getD d
    u ∈ xs ∧ ∀ y ∈ xs, f u ≤ f y := by
  obtain ⟨u,hu,_⟩ := min_exists f hx
  rw [hu]
  exact minimum_spec f hu

theorem enough_mono {p x y g : Rat} (h : 100 * g ≤ 100 * x + 3*p)
    (h1 : -y ≤ -x) : 100 * g ≤ 100 * y + 3*p := by grind

theorem choose_aux (hb : J.d a b ≤ H) (ts : List (Trial V))
    (hv : ∀ t ∈ ts, Trial.Valid J a b H t)
    (hgood : ∀ o, length J a b o ≤ H → ∃ t ∈ ts, Enough J b H t.y o) :
    Trial.Valid J a b H (chooseTrial J ts) ∧
      ∀ o, length J a b o ≤ H → Enough J b H (chooseTrial J ts).y o := by
  obtain ⟨t,ht,_⟩ := hgood [] hb
  have hh := choose_mem (fun t : Trial V => -merit J t.y) ts ⟨fun _ => 0,[]⟩ ht
  refine ⟨hv _ hh.1,?_⟩
  intro o ho
  obtain ⟨s,hs,hg⟩ := hgood o ho
  exact enough_mono hg (hh.2 s hs)

theorem chosen_best (hb : J.d a b ≤ H) :
    Trial.Valid J a b H (chosen J a b H) ∧
      ∀ o, length J a b o ≤ H → Enough J b H (chosen J a b H).y o := by
  have hi : Box (span J) (fun _ : V => 0) := fun _ => ⟨Rat.le_refl,span_nonneg J⟩
  exact choose_aux J a b H hb (history J a b H)
    (trials_valid J a b H hb _ (rounds J) hi).2
    (fun _ ho => history_good J a b H hb ho)

theorem top_attained (hb : J.d a b ≤ H) (ha : ∀ v, J.d a v = 0) :
    ∃ o, length J a b o ≤ H ∧ value J o = topPrize J b H ∨
      topPrize J b H = 0 ∧ length J a b o ≤ H := by
  by_cases h : eligibleList J b H = []
  · exact ⟨[],.inr ⟨by rw [topPrize,h,peak],hb⟩⟩
  obtain ⟨v,hv,he⟩ := peak_mem J h
  have hv' := of_decide_eq_true (List.mem_filter.mp hv).2
  -- The free-start property is needed for a singleton.
  exact ⟨[v],.inl ⟨by rw [length,length,ha]; grind,by rw [value_one];exact he⟩⟩

theorem chosen_spec (hb : J.d a b ≤ H) (ha : ∀ v, J.d a v = 0) :
    let t := chosen J a b H
    Trial.Valid J a b H t ∧
      ∀ o, length J a b o ≤ H → 97 * value J o ≤ 100 * merit J t.y := by
  obtain ⟨hv,hg⟩ := chosen_best J a b H hb
  refine ⟨hv,?_⟩
  have ht : 97 * topPrize J b H ≤ 100 * merit J (chosen J a b H).y := by
    obtain ⟨p,⟨hp,he⟩|⟨hz,_⟩⟩ := top_attained J a b H hb ha
    · have := hg p hp
      unfold Enough at this
      grind
    · have := merit_nonneg J a hv.1
      grind
  intro o ho
  have := hg o ho
  unfold Enough at this
  grind

end DirectedOP
