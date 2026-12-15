import DirectedOP.Splice

namespace DirectedOP.Row
variable {V : Type} [DecidableEq V]

/-- Before normalizing the table, extra costs are in the original length units.
All masses have been multiplied by the number of samples. -/
def Sound (J : Instance V) (a b : V) (H : Rat) (r : Row V) :=
  0 ≤ r.weight ∧ 0 ≤ r.extra ∧ Eligible J b H r.path ∧ length J a b r.path ≤ H+r.extra

def Proper (J : Instance V) (a b : V) (H : Rat) (R : List (Row V)) :=
  ∀ r ∈ R, Sound J a b H r

def Same (R S : List (Row V)) :=
  mass R = mass S ∧ expense R = expense S ∧ ∀ v, hits R v = hits S v

def weightAs (r : Row V) (u : Rat) := {r with weight := u}

variable {J : Instance V} {a b : V} {H : Rat} {R S : List (Row V)}

omit [DecidableEq V] in
theorem sound_reweight {r : Row V} (hr : Sound J a b H r) {u : Rat} (hu : 0 ≤ u) :
    Sound J a b H (weightAs r u) := ⟨hu,hr.2⟩

omit [DecidableEq V] in
theorem proper_cons {r : Row V} :
    Proper J a b H (r::R) ↔ Sound J a b H r ∧ Proper J a b H R := by
  simp only [Proper,List.mem_cons]
  grind

omit [DecidableEq V] in
theorem proper_append :
    Proper J a b H (R++S) ↔ Proper J a b H R ∧ Proper J a b H S := by
  simp only [Proper,List.mem_append]
  grind

theorem hit_box (hr : Proper J a b H R) (v : V) :
    0 ≤ hits R v ∧ hits R v ≤ mass R := by
  constructor
  · exact total.nonneg (fun r h => Rat.mul_nonneg (hr r h).1 (bit_bounds _ _).1)
  · apply total.mono
    intro r h
    have := Rat.mul_le_mul_of_nonneg_left (bit_bounds r.path v).2 (hr r h).1
    rwa [Rat.mul_one] at this

omit [DecidableEq V] in
theorem mass_nonneg (hr : Proper J a b H R) : 0 ≤ mass R :=
  total.nonneg (fun r h => (hr r h).1)

omit [DecidableEq V] in
theorem expense_nonneg (hr : Proper J a b H R) : 0 ≤ expense R :=
  total.nonneg (fun r h => Rat.mul_nonneg (hr r h).1 (hr r h).2.1)

theorem same_refl (R : List (Row V)) : Same R R := ⟨rfl,rfl,fun _ => rfl⟩

theorem same_cons (r : Row V) (h : Same R S) : Same (r::R) (r::S) := by
  obtain ⟨hm,he,hh⟩ := h
  refine ⟨congrArg (r.weight + ·) hm,congrArg (r.weight*r.extra + ·) he,?_⟩
  exact fun v => congrArg (r.weight * bit r.path v + ·) (hh v)

theorem same_skip (r : Row V) (U : List (Row V)) (h : Same (R++S) U) :
    Same (R++r::S) (r::U) := by
  obtain ⟨hm,he,hh⟩ := h
  unfold hits at hh
  unfold mass at hm
  unfold expense at he
  refine ⟨?_,?_,?_⟩
  · unfold mass
    rw [total.append,total,total]
    rw [total.append] at hm
    grind
  · unfold expense
    rw [total.append,total,total]
    rw [total.append] at he
    grind
  · intro v
    specialize hh v
    rw [total.append] at hh
    unfold hits
    rw [total.append,total,total]
    grind

theorem same_split (r : Row V) (t : Rat) (R : List (Row V)) :
    Same (weightAs r t :: weightAs r (r.weight-t) :: R) (r::R) := by
  refine ⟨?_,?_,?_⟩
  · simp only [mass,weightAs,total];grind
  · simp only [expense,weightAs,total,mul_sub_left];grind
  · intro v
    simp only [hits,weightAs,total,mul_sub_left];grind

/-- Choose exactly t mass among the rows containing x, splitting one row
at the boundary. The second component is the unused part of the table. -/
def allocate (x : V) (t : Rat) : List (Row V) → List (Row V) × List (Row V)
  | [] => ([],[])
  | r::rs =>
    if x ∈ r.path then
      if t ≤ r.weight then ([weightAs r t],weightAs r (r.weight-t) :: rs)
      else
        let p := allocate x (t-r.weight) rs
        (r::p.1,p.2)
    else
      let p := allocate x t rs
      (p.1,r::p.2)

theorem allocate_spec (x : V) (t : Rat) (hr : Proper J a b H R) (ht : 0 ≤ t)
    (hh : t ≤ hits R x) :
    let p := allocate x t R
    Proper J a b H p.1 ∧ Proper J a b H p.2 ∧
    mass p.1 = t ∧ (∀ r ∈ p.1, x ∈ r.path) ∧ Same (p.1++p.2) R ∧
    p.1.length + p.2.length ≤ R.length + 1 := by
  induction R generalizing t with
  | nil =>
    change t ≤ 0 at hh
    exact ⟨hr,hr, Rat.le_antisymm ht hh, by simp [allocate],same_refl [],by simp [allocate]⟩
  | cons r rs ih =>
    obtain ⟨hs,hrest⟩ := proper_cons.mp hr
    rw [allocate]
    change t ≤ r.weight * bit r.path x + hits rs x at hh
    rw [bit] at hh
    split
    · rename_i hx
      rw [if_pos hx,Rat.mul_one] at hh
      split
      · rename_i hw
        have h0 := sound_reweight hs ht
        have h1 := sound_reweight hs (show 0 ≤ r.weight-t by grind)
        refine ⟨proper_cons.mpr ⟨h0,by simp [Proper]⟩,proper_cons.mpr ⟨h1,hrest⟩,
          ?_,?_,same_split r t rs,?_⟩
        · change t + 0 = t;grind
        · simpa [weightAs] using hx
        · simp; omega
      · rename_i hw
        obtain ⟨hL,hR,hm,hv,hc,hl⟩ := ih (t-r.weight) hrest (by grind) (by grind)
        refine ⟨proper_cons.mpr ⟨hs,hL⟩,hR,?_,?_,same_cons r hc,?_⟩
        · change r.weight + mass (allocate x (t-r.weight) rs).1 = t
          rw [hm];grind
        · intro u hu
          rcases List.mem_cons.mp hu with rfl|hu
          · exact hx
          · exact hv u hu
        · simp only [List.length_cons]; omega
    · rename_i hx
      rw [if_neg hx,Rat.mul_zero,Rat.zero_add] at hh
      obtain ⟨hL,hR,hm,hv,hc,hl⟩ := ih t hrest ht hh
      refine ⟨hL,proper_cons.mpr ⟨hs,hR⟩,hm,hv,same_skip r rs hc,?_⟩
      simp only [List.length_cons];omega

end DirectedOP.Row
