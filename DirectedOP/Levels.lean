import DirectedOP.Batch

namespace DirectedOP
open Scale Row
variable {V : Type} (J : Instance V) (y : Vec V)

def need (v : V) := demand J y v * (count J : Rat)

theorem need_nonneg (v : V) : 0 ≤ need J y v := by
  have hn : 0 ≤ demand J y v := by unfold demand rect; split <;> grind
  exact Rat.mul_nonneg hn Rat.natCast_nonneg

theorem need_anchor [DecidableEq V] {q : Circle V} {v : V} (hv : v ∈ tailSet (anchorOf J y) q) :
    need J y v ≤ need J y (anchorOf J y q) :=
  Rat.mul_le_mul_of_nonneg_right (earlier J y q hv).1 Rat.natCast_nonneg

def needInst : Instance V := {J with w := need J y, positive := need_nonneg J y}
def active := J.vertices.filter (fun v => decide (0 < need J y v))
def level (vs : List V) := peak (needInst J y) vs
def here (vs : List V) :=
  let t := level J y vs
  vs.filter (fun v => decide (t < 2 * need J y v))
def later (vs : List V) :=
  let t := level J y vs
  vs.filter (fun v => decide (2 * need J y v ≤ t))

theorem in_active (v : V) : v ∈ active J y ↔ 0 < need J y v := by
  simp [active,J.complete]

theorem in_here (vs : List V) (v : V) :
    v ∈ here J y vs ↔ v ∈ vs ∧ level J y vs < 2 * need J y v := by simp [here]

theorem in_later (vs : List V) (v : V) :
    v ∈ later J y vs ↔ v ∈ vs ∧ 2 * need J y v ≤ level J y vs := by simp [later]

theorem level_upper {vs : List V} {v : V} (h : v ∈ vs) :
    need J y v ≤ level J y vs := le_peak (needInst J y) h

theorem level_drop (vs : List V) : 2 * level J y (later J y vs) ≤ level J y vs := by
  by_cases he : later J y vs = []
  · rw [he]
    have h : level J y [] = 0 := rfl
    rw [h]
    have : 0 ≤ level J y vs := peak_nonneg _ _
    grind
  obtain ⟨v,hv,he⟩ := peak_mem (needInst J y) he
  have heq : need J y v = level J y (later J y vs) := he
  rw [← heq]
  exact ((in_later J y vs v).mp hv).2

theorem level_pos {vs : List V} (hn : vs ≠ []) (hp : ∀ v ∈ vs, 0 < need J y v) :
    0 < level J y vs := by
  obtain ⟨v,hv,he⟩ := peak_mem (needInst J y) hn
  have : need J y v = level J y vs := he
  rw [← this]
  exact hp v hv

theorem filter_short {α : Type} (xs : List α) (p : α → Bool) {v : α} (hv : v ∈ xs)
    (h : p v = false) : (xs.filter p).length < xs.length := by
  obtain ⟨l,r,rfl⟩ := List.mem_iff_append.mp hv
  rw [List.filter_append,List.filter_cons_of_neg (by simp [h])]
  have h1 := List.length_filter_le p l
  have h2 := List.length_filter_le p r
  simp only [List.length_append,List.length_cons]
  omega

theorem shrink {vs : List V} (hn : vs ≠ []) (hp : ∀ v ∈ vs, 0 < need J y v) :
    (later J y vs).length < vs.length := by
  obtain ⟨v,hv,he⟩ := peak_mem (needInst J y) hn
  have : need J y v = level J y vs := he
  apply filter_short vs _ hv
  have := hp v hv
  simp only [decide_eq_false_iff_not]
  grind

variable [DecidableEq V]

def bucket (A : Anchor V) (vs : List V) (qs : List (Circle V)) :=
  qs.filter fun q => decide (A q ∈ vs)

theorem in_bucket (A : Anchor V) (vs : List V) (qs : List (Circle V)) (q : Circle V) :
    q ∈ bucket A vs qs ↔ q ∈ qs ∧ A q ∈ vs := by simp [bucket]

theorem bucket_split (A : Anchor V) (vs : List V) (qs : List (Circle V)) (g : Circle V → Rat) :
    total g (bucket A vs qs) =
      total g (bucket A (here J y vs) qs) + total g (bucket A (later J y vs) qs) := by
  induction qs with
  | nil => change 0 = (0 : Rat) + 0; grind
  | cons q qs ih =>
    unfold bucket at *
    simp only [in_here,in_later] at ih
    by_cases hm : A q ∈ vs
    · by_cases hh : level J y vs < 2 * need J y (A q)
      · have hn : ¬ 2 * need J y (A q) ≤ level J y vs := by grind
        simp only [List.filter_cons,decide_eq_true_eq,in_here,in_later,hm,hh,hn,true_and,if_true,if_false,total]
        grind
      · have hn : 2 * need J y (A q) ≤ level J y vs := by grind
        simp only [List.filter_cons,decide_eq_true_eq,in_here,in_later,hm,hh,hn,true_and,if_true,if_false,total]
        grind
    · simp only [List.filter_cons,decide_eq_true_eq,in_here,in_later,hm,false_and,if_false]
      exact ih

def toursCost (J : Instance V) (qs : List (Circle V)) := total (Circle.cost J) qs

omit [DecidableEq V] in
theorem tours_nonneg (qs : List (Circle V)) : 0 ≤ toursCost J qs :=
  total.nonneg (fun q _ => Circle.nonneg J q)

theorem sum_filter_le {α : Type} (xs : List α) (p : α → Bool) (g : α → Rat)
    (hg : ∀ x, 0 ≤ g x) : total g (xs.filter p) ≤ total g xs := by
  induction xs with
  | nil => exact Rat.le_refl
  | cons x xs ih =>
    have := hg x
    rw [List.filter_cons,total]
    split
    · rw [total];grind
    · grind

theorem bucket_le (A : Anchor V) (vs : List V) (qs : List (Circle V)) :
    toursCost J (bucket A vs qs) ≤ toursCost J qs :=
  sum_filter_le _ _ _ (Circle.nonneg J)

end DirectedOP
