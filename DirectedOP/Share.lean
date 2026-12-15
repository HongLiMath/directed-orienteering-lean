import DirectedOP.Allocate
namespace DirectedOP.Row
variable {V : Type} [DecidableEq V]

def keep (p : Rat) (r : Row V) := r.weightAs ((1-p)*r.weight)
def addTour (J : Instance V) (q : Circle V) (x : V) (p : Rat) (r : Row V) : Row V :=
  ⟨q.insert x r.path,p*r.weight,r.extra + q.cost J,[]⟩
def share (J : Instance V) (q : Circle V) (x : V) (p : Rat) (R : List (Row V)) :=
  R.map (keep p) ++ R.map (addTour J q x p)

variable (J : Instance V) (q : Circle V) (x : V) (p : Rat) (R : List (Row V))
    {a b : V} {H : Rat}

theorem share_proper (hr : Proper J a b H R) (h1 : 0 ≤ p) (h2 : p ≤ 1)
    (hx : x ∈ q.labels) (hxr : ∀ r ∈ R, x ∈ r.path) (he : Eligible J b H q.labels) :
    Proper J a b H (share J q x p R) := by
  apply proper_append.mpr
  constructor
  · intro w hw
    obtain ⟨r,hm,rfl⟩ := List.mem_map.mp hw
    exact sound_reweight (hr r hm) (Rat.mul_nonneg (by grind) (hr r hm).1)
  · intro w hw
    obtain ⟨r,hm,rfl⟩ := List.mem_map.mp hw
    obtain ⟨hw,hex,hel,hc⟩ := hr r hm
    refine ⟨Rat.mul_nonneg h1 hw, Rat.add_nonneg hex (q.nonneg J),?_,?_⟩
    · intro v hv
      rcases (q.insert_mem x _ hx (hxr r hm) v).mp hv with h|h
      · exact hel v h
      · exact he v h
    · change length J a b (q.insert x r.path) ≤ H + (r.extra+q.cost J)
      rw [q.insert_cost J a b x _ hx (hxr r hm)]
      grind

theorem share_mass : mass (share J q x p R) = mass R := by
  unfold mass share
  rw [total.append,total.map,total.map]
  change total (fun r => (1-p)*r.weight) R + total (fun r => p*r.weight) R = _
  rw [total.scale,total.scale]
  grind

theorem share_expense :
    expense (share J q x p R) = expense R + p * mass R * q.cost J := by
  unfold expense share
  rw [total.append,total.map,total.map]
  simp only [keep,weightAs,addTour,Rat.mul_add,Rat.mul_assoc]
  rw [total.scale,total.add,total.scale,total.scale,total.scaleR]
  unfold mass
  grind

theorem share_hit (hx : x ∈ q.labels) (hxr : ∀ r ∈ R, x ∈ r.path) (v : V) :
    hits (share J q x p R) v =
      hits R v + p * (mass R - hits R v) * bit q.labels v := by
  unfold hits share
  rw [total.append,total.map,total.map, ← total.add]
  unfold mass
  rw [← total.sub, ← total.scale, ← total.scaleR, ← total.add]
  apply total.congr
  intro r hr
  simp only [keep,weightAs,addTour,bit,q.insert_mem x _ hx (hxr r hr)]
  by_cases h : v ∈ r.path <;> by_cases h' : v ∈ q.labels <;>
    simp only [h,h',if_true,if_false,or_true,true_or,false_or] <;> grind

def send (t : Rat) :=
  let u := allocate x t R
  share J q x p u.1 ++ u.2

def Grows (R S : List (Row V)) := ∀ v, hits R v ≤ hits S v

omit [DecidableEq V] in
theorem mass_append (R S : List (Row V)) : mass (R++S) = mass R + mass S :=
  total.append _ _ _

omit [DecidableEq V] in
theorem expense_append (R S : List (Row V)) : expense (R++S) = expense R + expense S :=
  total.append _ _ _

theorem hits_append (R S : List (Row V)) (v : V) :
    hits (R++S) v = hits R v + hits S v := total.append _ _ _

theorem send_spec (t : Rat) (hr : Proper J a b H R) (ht : 0 ≤ t)
    (h1 : 0 ≤ p) (h2 : p ≤ 1) (hx : x ∈ q.labels) (hxr : t ≤ hits R x)
    (he : Eligible J b H q.labels) :
    let S := send J q x p R t
    Proper J a b H S ∧ mass S = mass R ∧
    expense S = expense R + p * t * q.cost J ∧ Grows R S ∧
    (∀ v ∈ q.labels, hits R v + p * (t - hits R v) ≤ hits S v) ∧
    S.length ≤ 2*(R.length+1) := by
  obtain ⟨hl,hr',hm,hv,⟨hmm,hee,hhh⟩,hsize⟩ := allocate_spec x t hr ht hxr
  let L := (allocate x t R).1
  let U := (allocate x t R).2
  change Proper J a b H L at hl
  change Proper J a b H U at hr'
  change mass L = t at hm
  change ∀ r ∈ L, x ∈ r.path at hv
  rw [mass_append] at hmm
  rw [expense_append] at hee
  have hitEq (v : V) : hits (share J q x p L ++ U) v =
      hits R v + (p * (t - hits L v)) * bit q.labels v := by
    have hv' : hits (L++U) v = hits R v := hhh v
    rw [hits_append] at hv'
    rw [hits_append,share_hit J q x p L hx hv v,hm]
    grind
  unfold send
  dsimp only
  refine ⟨proper_append.mpr ⟨share_proper J q x p L hl h1 h2 hx hv he,hr'⟩,?_,?_,?_,?_,?_⟩
  · rw [mass_append,share_mass]
    exact hmm
  · change expense (share J q x p L ++ U) = _
    change expense L + expense U = expense R at hee
    rw [expense_append,share_expense,hm]
    grind
  · intro v
    have hi := (hit_box hl v).2
    have hn := Rat.mul_nonneg (Rat.mul_nonneg h1 (show 0 ≤ t - hits L v by grind))
      (bit_bounds q.labels v).1
    change _ ≤ hits (share J q x p L ++ U) v
    rw [hitEq]
    grind
  · intro v h
    have hv' : hits (L++U) v = hits R v := hhh v
    rw [hits_append] at hv'
    have := (hit_box hr' v).1
    have hh := Rat.mul_le_mul_of_nonneg_left
      (show t - hits R v ≤ t - hits L v by grind) h1
    change _ ≤ hits (share J q x p L ++ U) v
    rw [hitEq,bit,if_pos h,Rat.mul_one]
    grind
  · simp only [share,List.length_append,List.length_map]
    omega

end DirectedOP.Row
