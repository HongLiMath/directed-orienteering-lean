import DirectedOP.Energy

namespace DirectedOP
namespace Scale
variable {V : Type} (J : Instance V)
def n := J.vertices.length
def width := 100*n J
def stepCost := n J * ((capacity J+1)*(capacity J+1))
def count := stepCost J * width J * width J
def outerScale := n J * (count J * count J)
def rounds := n J * outerScale J + 1

def limit : Rat := 2 * (stepCost J : Rat) * (width J : Rat)
def margin : Rat := limit J / (count J : Rat)

theorem atLeast {k : Nat} (h : 1 ≤ k) : (1 : Rat) ≤ ↑k :=
  Rat.natCast_le_natCast.mpr h

theorem positive {k : Nat} (h : 0 < k) : (0 : Rat) < ↑k :=
  Rat.natCast_lt_natCast.mpr h

theorem n_pos (a : V) : 0 < n J := List.length_pos_of_mem (J.complete a)
theorem width_pos (a : V) : 0 < width J := Nat.mul_pos (by decide) (n_pos J a)
theorem step_pos (a : V) : 0 < stepCost J :=
  Nat.mul_pos (n_pos J a) (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))
theorem count_pos (a : V) : 0 < count J :=
  Nat.mul_pos (Nat.mul_pos (step_pos J a) (width_pos J a)) (width_pos J a)
theorem scale_pos (a : V) : 0 < outerScale J :=
  Nat.mul_pos (n_pos J a) (Nat.mul_pos (count_pos J a) (count_pos J a))

theorem count_hundred (a : V) : (100 : Rat) ≤ count J := by
  have h1 := n_pos J a
  have h2 : 100 ≤ width J := by unfold width; omega
  have h3 := Nat.le_mul_of_pos_left (width J) (step_pos J a)
  have h4 := Nat.le_mul_of_pos_right (stepCost J * width J) (width_pos J a)
  have h5 : 100 ≤ count J := Nat.le_trans h2 (Nat.le_trans h3 h4)
  exact Rat.natCast_le_natCast.mpr h5

theorem width_eq : (width J : Rat) = 100 * (n J : Rat) := by
  unfold width
  rw [Rat.natCast_mul]
  rfl

theorem step_eq : (stepCost J : Rat) = (n J : Rat) * sq ((capacity J : Rat)+1) := by
  unfold stepCost sq
  simp only [Rat.natCast_mul,Rat.natCast_add]
  rfl

theorem count_eq :
    (count J : Rat) = (stepCost J : Rat) * (width J : Rat) * (width J : Rat) := by
  unfold count
  simp only [Rat.natCast_mul]

theorem scale_eq :
    (outerScale J : Rat) = (n J : Rat) * sq (count J : Rat) := by
  unfold outerScale sq
  simp only [Rat.natCast_mul]

theorem rounds_eq : (rounds J : Rat) = (n J : Rat) * (outerScale J : Rat) + 1 := by
  unfold rounds
  rw [Rat.natCast_add,Rat.natCast_mul]
  rfl

theorem margin_eq (a : V) : margin J * (count J : Rat) = limit J :=
  Rat.div_mul_cancel (by have := positive (count_pos J a); grind)

theorem margin_nonneg (a : V) : 0 ≤ margin J := by
  have ht := positive (count_pos J a)
  apply Rat.le_of_mul_le_mul_right _ ht
  rw [Rat.zero_mul,margin_eq J a,limit]
  exact Rat.mul_nonneg (Rat.mul_nonneg (by decide) Rat.natCast_nonneg) Rat.natCast_nonneg

theorem margin_loss (a : V) : 100 * (n J : Rat) * margin J = 2 := by
  rw [← width_eq]
  have ht := positive (count_pos J a)
  have he : (width J : Rat) * margin J * (count J : Rat) = 2 * (count J : Rat) := by
    rw [Rat.mul_assoc, margin_eq J a, limit,count_eq]
    grind
  exact Rat.le_antisymm (Rat.le_of_mul_le_mul_right (by rw [he];exact Rat.le_refl) ht)
    (Rat.le_of_mul_le_mul_right (by rw [he];exact Rat.le_refl) ht)

theorem end_bound (h : V → Rat)
    (he : energy J.vertices h ≤ (count J : Rat) * (3 * (stepCost J : Rat))) (v : V) :
    h v ≤ limit J := by
  have hp : 0 ≤ (stepCost J : Rat) := Rat.natCast_nonneg
  have hw : 0 ≤ (width J : Rat) := Rat.natCast_nonneg
  apply le_of_sq_le (show 0 ≤ limit J from
    Rat.mul_nonneg (Rat.mul_nonneg (by decide) hp) hw)
  apply Rat.le_trans (energy_term J h v)
  apply Rat.le_trans he
  have h4 : sq (limit J) = 4 * ((count J : Rat) * (stepCost J : Rat)) := by
    rw [sq,limit,count_eq]
    grind
  rw [h4]
  have := Rat.mul_nonneg (show 0 ≤ (count J : Rat) from Rat.natCast_nonneg) hp
  have heq : (count J : Rat) * (3 * (stepCost J : Rat)) =
      3*((count J : Rat)*(stepCost J : Rat)) := by grind
  grind

end Scale
end DirectedOP
