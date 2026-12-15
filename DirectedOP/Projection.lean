import DirectedOP.Inner

namespace DirectedOP
open Scale

def clamp (D x : Rat) := if x < 0 then 0 else if D < x then D else x

theorem clamp_box {D : Rat} (hd : 0 ≤ D) (x : Rat) :
    0 ≤ clamp D x ∧ clamp D x ≤ D := by
  unfold clamp
  split
  · exact ⟨Rat.le_refl,hd⟩
  · split <;> grind

theorem clamp_sq (D x u : Rat) (hu : 0 ≤ u ∧ u ≤ D) :
    sq (clamp D x - u) ≤ sq (x-u) := by
  unfold clamp
  split
  · have h := sq_le (x:=0-u) (k:=u-x) (by grind) (by grind)
    have heq : sq (u-x) = sq (x-u) := by unfold sq; grind
    rwa [heq] at h
  · split
    · exact sq_le (by grind) (by grind)
    · exact Rat.le_refl

theorem project_bound {D x y u g t : Rat}
    (hx : y * D = x) (hu : 0 ≤ u*D ∧ u*D ≤ D)
    (h1 : -t ≤ g) (h2 : g ≤ t) :
    sq (clamp D (x-g) - u*D) ≤ sq (x-u*D) - 2*D*(g*(y-u)) + sq t := by
  have he : sq (x-g-u*D) = sq (x-u*D) - 2*D*(g*(y-u)) + sq g := by
    subst x
    unfold sq
    grind
  apply Rat.le_trans (clamp_sq D (x-g) (u*D) hu)
  rw [he]
  have := sq_le h1 h2
  grind

variable {V : Type} (J : Instance V)

def span : Rat := (outerScale J : Rat)
def unitVec (X : Vec V) (v : V) := X v / span J
def step (X g : Vec V) (v : V) := clamp (span J) (X v - g v)
def potential (X u : Vec V) := energy J.vertices (fun v => X v - u v * span J)

theorem span_pos (a : V) : 0 < span J := positive (scale_pos J a)
theorem span_nonneg : 0 ≤ span J := Rat.natCast_nonneg

theorem unit_eq (a : V) (X : Vec V) (v : V) :
    unitVec J X v * span J = X v :=
  Rat.div_mul_cancel (by have := span_pos J a; grind)

theorem unit_box (a : V) {X : Vec V} (hx : Box (span J) X) :
    Box 1 (unitVec J X) := by
  intro v
  have := hx v
  have h := unit_eq J a X v
  have hd := span_pos J a
  constructor
  · apply Rat.le_of_mul_le_mul_right _ hd
    rw [Rat.zero_mul,h]
    exact this.1
  · apply Rat.le_of_mul_le_mul_right _ hd
    rw [Rat.one_mul,h]
    exact this.2

theorem step_box (X g : Vec V) : Box (span J) (step J X g) :=
  fun _ => clamp_box (span_nonneg J) _

theorem scale_unit {u D : Rat} (hd : 0 ≤ D) (hu : 0 ≤ u ∧ u ≤ 1) :
    0 ≤ u*D ∧ u*D ≤ D := by
  have hm := Rat.mul_le_mul_of_nonneg_right hu.2 hd
  rw [Rat.one_mul] at hm
  exact ⟨Rat.mul_nonneg hu.1 hd,hm⟩

theorem initial_potential {u : Vec V} (hu : Box 1 u) :
    potential J (fun _ => 0) u ≤ (n J : Rat) * sq (span J) := by
  have he : (n J : Rat) * sq (span J) =
      total (fun _ => sq (span J)) J.vertices := (total.constant _ _).symm
  rw [he]
  apply total.mono
  intro v _
  have := scale_unit (span_nonneg J) (hu v)
  have := span_nonneg J
  apply sq_le <;> grind

theorem step_decrease (a : V) (X g u : Vec V) (hu : Box 1 u)
    (hg : ∀ v, -(count J : Rat) ≤ g v ∧ g v ≤ (count J : Rat))
    (hsep : 1 ≤ gap J.vertices g (unitVec J X) u) :
    potential J (step J X g) u + span J ≤ potential J X u := by
  let D := span J
  have h : potential J (step J X g) u ≤
      total (fun v => sq (X v - u v * D) -
        2*D*(g v*(unitVec J X v-u v)) + sq (count J : Rat)) J.vertices := by
    apply total.mono
    intro v _
    exact project_bound (unit_eq J a X v) (scale_unit (span_nonneg J) (hu v)) (hg v).1 (hg v).2
  rw [total.add,total.sub,total.scale,total.constant] at h
  change potential J (step J X g) u ≤ potential J X u -
    2*span J * gap J.vertices g (unitVec J X) u + (n J : Rat)*sq (count J : Rat) at h
  have he : (n J : Rat)*sq (count J : Rat) = span J := (scale_eq J).symm
  rw [he] at h
  have hd := span_nonneg J
  have hm := Rat.mul_le_mul_of_nonneg_left hsep (show 0 ≤ 2 * span J by grind)
  rw [Rat.mul_one] at hm
  grind

theorem rounds_exceed (a : V) {u : Vec V} (hu : Box 1 u) :
    potential J (fun _ => 0) u < (rounds J : Rat) * span J := by
  have h := initial_potential J hu
  have hp := span_pos J a
  rw [rounds_eq,Rat.add_mul,Rat.one_mul,Rat.mul_assoc]
  change _ < (n J : Rat) * sq (span J) + _
  grind

end DirectedOP
