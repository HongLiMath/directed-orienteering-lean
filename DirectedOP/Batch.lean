import DirectedOP.Share
namespace DirectedOP
open Row
variable {V : Type} [DecidableEq V]

abbrev Reducer (V : Type) := Instance V → List (Row V) → List (Row V)
def Preserves (f : Reducer V) :=
  ∀ (J : Instance V) (a b : V) (H : Rat) (R : List (Row V)),
    Row.Proper J a b H R → Row.Proper J a b H (f J R) ∧ Same (f J R) R

theorem identity_preserves : Preserves (V:=V) (fun _ R => R) :=
  fun _ _ _ _ R h => ⟨h,same_refl R⟩

theorem grows_refl (R : List (Row V)) : Grows R R := fun _ => Rat.le_refl

theorem grows_trans {R S U : List (Row V)} (h : Grows R S) (h' : Grows S U) :
    Grows R U := fun x => Rat.le_trans (h x) (h' x)

structure Action (V : Type) where
  atLabel : V
  walk : Circle V

def sendOne (f : Reducer V) (J : Instance V) (p t : Rat)
    (R : List (Row V)) (u : Action V) :=
  f J (send J u.walk u.atLabel p R t)

def batch (f : Reducer V) (J : Instance V) (p t : Rat)
    (R : List (Row V)) : List (Action V) → List (Row V)
  | [] => R
  | u::us => batch f J p t (sendOne f J p t R u) us

def Ready (J : Instance V) (b : V) (H t : Rat) (R : List (Row V)) (u : Action V) :=
  u.atLabel ∈ u.walk.labels ∧ t ≤ hits R u.atLabel ∧ Eligible J b H u.walk.labels

variable {f : Reducer V} {J : Instance V} {a b : V} {H t p : Rat} {R : List (Row V)}

theorem sendOne_spec (hf : Preserves f) (hr : Row.Proper J a b H R)
    (ht : 0 ≤ t) (h1 : 0 ≤ p) (h2 : p ≤ 1) {u : Action V} (hu : Ready J b H t R u) :
    let S := sendOne f J p t R u
    Row.Proper J a b H S ∧ mass S = mass R ∧
    expense S = expense R + p * t * u.walk.cost J ∧ Grows R S ∧
    ∀ v ∈ u.walk.labels, hits R v + p * (t-hits R v) ≤ hits S v := by
  obtain ⟨hs,hm,he,hg,hh,_⟩ := send_spec J u.walk u.atLabel p R t hr ht h1 h2 hu.1 hu.2.1 hu.2.2
  obtain ⟨hs',hm',he',hv⟩ := hf J a b H _ hs
  exact ⟨hs',hm'.trans hm,he'.trans he,fun v => by
    unfold sendOne; rw [hv]; exact hg v,
    fun v h => by unfold sendOne;rw [hv];exact hh v h⟩

theorem ready_grows {S : List (Row V)} {u : Action V}
    (h : Ready J b H t R u) (hg : Grows R S) :
    Ready J b H t S u := ⟨h.1,Rat.le_trans h.2.1 (hg _),h.2.2⟩

def actionCost (J : Instance V) (us : List (Action V)) :=
  total (fun u => u.walk.cost J) us

theorem batch_spec (hf : Preserves f) (hr : Row.Proper J a b H R)
    (ht : 0 ≤ t) (h1 : 0 ≤ p) (h2 : p ≤ 1) {us : List (Action V)}
    (hu : ∀ u ∈ us, Ready J b H t R u) :
    let S := batch f J p t R us
    Row.Proper J a b H S ∧ mass S = mass R ∧
    expense S = expense R + p * t * actionCost J us ∧ Grows R S ∧
    ∀ u ∈ us, ∀ v ∈ u.walk.labels, p * t ≤ hits S v := by
  induction us generalizing R with
  | nil =>
    rw [batch]
    exact ⟨hr,rfl,by rw [actionCost,total,Rat.mul_zero,Rat.add_zero],
      grows_refl _,by simp⟩
  | cons u us ih =>
    obtain ⟨hs,hm,he,hg,hh⟩ := sendOne_spec hf hr ht h1 h2 (hu u (.head _))
    obtain ⟨h0,hM,hE,hG,hW⟩ := ih hs (fun w hw => ready_grows (hu w (.tail _ hw)) hg)
    rw [batch]
    refine ⟨h0,hM.trans hm,?_,grows_trans hg hG,?_⟩
    · rw [hE,he]
      unfold actionCost
      rw [total,Rat.mul_add]
      grind
    intro w hw v hv
    rcases List.mem_cons.mp hw with rfl|hw
    · apply Rat.le_trans _ (hG v)
      apply Rat.le_trans _ (hh v hv)
      have hi := Rat.mul_le_mul_of_nonneg_right h2 (hit_box hr v).1
      rw [Rat.one_mul] at hi
      rw [mul_sub]
      grind
    · exact hW w hw v hv

def portion (t : Rat) := if t ≤ 64 then (1 : Rat) else 64/t

theorem portion_spec (ht : 0 < t) :
    0 ≤ portion t ∧ portion t ≤ 1 ∧ portion t * t ≤ 64 ∧
    (portion t = 1 ∨ portion t * t = 64) := by
  unfold portion
  split
  · rw [Rat.one_mul];grind
  · have he : 64/t * t = 64 := Rat.div_mul_cancel (by grind)
    have h1 : 0 ≤ 64/t := by
      apply Rat.le_of_mul_le_mul_right _ ht
      rw [Rat.zero_mul,he];decide
    have h2 : 64/t ≤ 1 := by
      apply Rat.le_of_mul_le_mul_right _ ht
      rw [Rat.one_mul,he];grind
    grind

def outgoing (A : Anchor V) (qs : List (Circle V)) : List (Action V) :=
  qs.map fun q => ⟨A q,q⟩

def visits (A : Anchor V) (qs : List (Circle V)) (v : V) :=
  total (fun q => bit (tailSet A q) v) qs

theorem batch_fresh (hf : Preserves f) (hr : Row.Proper J a b H R) (ht : 0 < t)
    {A : Anchor V} {qs : List (Circle V)} (hu : ∀ u ∈ outgoing A qs, Ready J b H t R u)
    (v : V) (hlow : 2 * hits (batch f J (portion t) t R (outgoing A qs)) v < t) :
    hits R v + 32 * visits A qs v ≤
      hits (batch f J (portion t) t R (outgoing A qs)) v := by
  obtain ⟨h1,h2,_,hcase⟩ := portion_spec ht
  induction qs generalizing R with
  | nil =>
    simp only [visits,total,outgoing,List.map_nil,batch]
    grind
  | cons q qs ih =>
    let u : Action V := ⟨A q,q⟩
    let S := sendOne f J (portion t) t R u
    have hu' : ∀ w ∈ u :: outgoing A qs, Ready J b H t R w := hu
    obtain ⟨hs,_,_,hg,hh⟩ := sendOne_spec hf hr (Rat.le_of_lt ht) h1 h2 (hu' _ (.head _))
    have hv : ∀ w ∈ outgoing A qs, Ready J b H t S w :=
      fun w hw => ready_grows (hu' w (.tail _ hw)) hg
    have hend := (batch_spec hf hs (Rat.le_of_lt ht) h1 h2 hv).2.2.2.1 v
    let U := batch f J (portion t) t S (outgoing A qs)
    change 2 * hits U v < t at hlow
    change hits S v ≤ hits U v at hend
    have hnext : hits S v + 32 * visits A qs v ≤ hits U v := ih hs hv hlow
    have hbase : hits R v ≤ hits S v := hg v
    have hinc : hits R v + 32 * bit (tailSet A q) v ≤ hits S v := by
      rw [bit]
      split
      · rename_i hmem
        have hc : hits R v + portion t * (t - hits R v) ≤ hits S v :=
          hh v ((mem_tail _ _ _).mp hmem).1
        rcases hcase with he|he
        · rw [he,Rat.one_mul] at hc
          grind
        · have hm := Rat.mul_le_mul_of_nonneg_left (show 2 * hits R v ≤ t by grind) h1
          have hx : portion t * (2 * hits R v) = 2*(portion t * hits R v) := by grind
          rw [hx,he] at hm
          rw [mul_sub,he] at hc
          grind
      · grind
    change hits R v + 32 * (bit (tailSet A q) v + visits A qs v) ≤ hits U v
    grind

end DirectedOP
