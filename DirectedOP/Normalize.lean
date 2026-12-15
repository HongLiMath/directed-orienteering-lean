import DirectedOP.Start

namespace DirectedOP
open Row Scale
variable {V : Type} [DecidableEq V]

theorem div_eq_of_mul {x y z : Rat} (hz : z ≠ 0) (h : x*z = y) : y/z = x := by
  rw [← h,Rat.mul_div_cancel hz]

theorem quotient_eq {x z : Rat} (hz : 0 < z) : x/z*z = x :=
  Rat.div_mul_cancel (by grind)

theorem quotient_nonneg {x z : Rat} (hx : 0 ≤ x) (hz : 0 < z) : 0 ≤ x/z := by
  apply Rat.le_of_mul_le_mul_right _ hz
  rw [Rat.zero_mul,quotient_eq hz]
  exact hx

namespace Row
def unitCost (H : Rat) := if H = 0 then (1 : Rat) else H
def rescale (T H : Rat) (r : Row V) : Row V :=
  ⟨r.path,r.weight/T,r.extra/unitCost H,[]⟩

def live (R : List (Row V)) := R.filter fun r => decide (0 < r.weight)

def normalize (T H : Rat) (R : List (Row V)) := (live R).map (rescale T H)

variable {J : Instance V} {a b : V} {H T : Rat} {R : List (Row V)}

theorem unit_pos (hh : 0 ≤ H) : 0 < unitCost H := by unfold unitCost; split <;> grind

omit [DecidableEq V] in
theorem live_totals (hr : Row.Proper J a b H R) (g : Row V → Rat) :
    total (fun r => r.weight * g r) (live R) = total (fun r => r.weight * g r) R := by
  induction R with
  | nil => rfl
  | cons r rs ih =>
    obtain ⟨hs,ht⟩ := proper_cons.mp hr
    have he := ih ht
    unfold live at *
    rw [List.filter_cons,total]
    split
    · rw [total,he]
    · rename_i h
      have h0 := hs.1
      have hz : r.weight = 0 := by rw [decide_eq_true_eq] at h; grind
      rw [hz,Rat.zero_mul,Rat.zero_add,he]

omit [DecidableEq V] in
theorem renorm_mass (hr : Row.Proper J a b H R) (ht : 0 < T) :
    mass (normalize T H R) * T = mass R := by
  unfold mass normalize
  rw [total.map,← total.scaleR]
  have h := live_totals hr (fun _ => 1)
  simp only [Rat.mul_one] at h
  apply Eq.trans _ h
  apply total.congr
  intro r _
  exact quotient_eq ht

theorem renorm_hits (hr : Row.Proper J a b H R) (ht : 0 < T) (v : V) :
    hits (normalize T H R) v * T = hits R v := by
  unfold hits normalize
  rw [total.map,← total.scaleR]
  apply Eq.trans _ (live_totals hr (fun r => bit r.path v))
  apply total.congr
  intro r _
  change r.weight / T * bit r.path v * T = r.weight * bit r.path v
  rw [Rat.mul_assoc,Rat.mul_comm (bit r.path v),← Rat.mul_assoc, quotient_eq ht]

omit [DecidableEq V] in
theorem renorm_cost (hr : Row.Proper J a b H R) (hh : 0 ≤ H) (ht : 0 < T) :
    expense (normalize T H R) * T * unitCost H = expense R := by
  unfold expense normalize
  rw [total.map,← total.scaleR,← total.scaleR]
  apply Eq.trans _ (live_totals hr extra)
  apply total.congr
  intro r _
  change r.weight/T * (r.extra/unitCost H) * T * unitCost H = _
  rw [Rat.mul_assoc (r.weight/T),Rat.mul_comm (r.extra/unitCost H) T,
    ← Rat.mul_assoc (r.weight/T), quotient_eq ht, Rat.mul_assoc, quotient_eq (unit_pos hh)]

omit [DecidableEq V] in
theorem renorm_valid (hr : Row.Proper J a b H R) (hh : 0 ≤ H) (ht : 0 < T)
    (he : expense R ≤ 544*(T*H)) :
    ∀ r ∈ normalize T H R, Valid J a b H r := by
  intro s hs
  obtain ⟨r,hmem,rfl⟩ := List.mem_map.mp hs
  obtain ⟨hm,hp⟩ := List.mem_filter.mp hmem
  have hw : 0 < r.weight := of_decide_eq_true hp
  obtain ⟨hw',hx,hel,hc⟩ := hr _ hm
  refine ⟨quotient_nonneg hw' ht,quotient_nonneg hx (unit_pos hh),hel,?_,by simp [rescale]⟩
  change length J a b r.path ≤ (1+r.extra/unitCost H)*H
  rw [Rat.add_mul,Rat.one_mul]
  by_cases hz : H = 0
  · have ht' : r.weight * r.extra ≤ expense R := total.term
      (f:=fun s => s.weight*s.extra) (fun w h => Rat.mul_nonneg (hr w h).1 (hr w h).2.1) _ hm
    rw [hz,Rat.mul_zero,Rat.mul_zero] at he
    have hx' : r.extra ≤ 0 := by
      apply Rat.le_of_mul_le_mul_left _ hw
      rw [Rat.mul_zero]
      exact Rat.le_trans ht' he
    rw [hz,Rat.mul_zero]
    grind
  · rw [unitCost,if_neg hz,Rat.div_mul_cancel hz]
    exact hc

theorem normalize_spec (hr : Row.Proper J a b H R) (hh : 0 ≤ H) (ht : 0 < T)
    (hm : mass R = T*16) (he : expense R ≤ 544*(T*H)) {d : Vec V}
    (hv : ∀ v, d v*T ≤ hits R v) :
    (∀ r ∈ normalize T H R, Valid J a b H r) ∧ mass (normalize T H R) = 16 ∧
    expense (normalize T H R) ≤ 544 ∧ ∀ v, d v ≤ hits (normalize T H R) v := by
  refine ⟨renorm_valid hr hh ht he,?_,?_,?_⟩
  · have h := renorm_mass hr ht
    rw [hm, Rat.mul_comm T] at h
    exact Rat.le_antisymm (Rat.le_of_mul_le_mul_right (by rw [h];exact Rat.le_refl) ht)
      (Rat.le_of_mul_le_mul_right (by rw [h];exact Rat.le_refl) ht)
  · apply Rat.le_of_mul_le_mul_right _ ht
    apply Rat.le_of_mul_le_mul_right _ (unit_pos hh)
    rw [renorm_cost hr hh ht,Rat.mul_assoc]
    apply Rat.le_trans he
    apply Rat.mul_le_mul_of_nonneg_left _ (by decide)
    apply Rat.mul_le_mul_of_nonneg_left _ (Rat.le_of_lt ht)
    unfold unitCost
    split <;> grind
  · intro v
    apply Rat.le_of_mul_le_mul_right _ ht
    rw [renorm_hits hr ht]
    exact hv v

end Row
end DirectedOP
