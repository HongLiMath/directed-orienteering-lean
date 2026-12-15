import DirectedOP.Response
namespace DirectedOP

variable {V : Type}

/-- Extensional functions are materialized before reuse. -/
def readVec [DecidableEq V] (x : V) : List (V × Rat) → Rat
  | [] => 0
  | (v,r)::xs => if x = v then r else readVec x xs

def dense [DecidableEq V] (J : Instance V) (f : V → Rat) : V → Rat :=
  let table := J.vertices.map fun v => (v,f v)
  fun x => readVec x table

@[simp] theorem dense_eq [DecidableEq V] (J : Instance V) (f : V → Rat) : dense J f = f := by
  funext x
  suffices ∀ vs : List V, x ∈ vs → readVec x (vs.map fun v => (v,f v)) = f x from
    this _ (J.complete x)
  intro vs hx
  induction vs with
  | nil => contradiction
  | cons v vs ih =>
    rw [List.map_cons,readVec]
    split
    · grind
    · apply ih; grind

def rect (x : Rat) := if x ≤ 0 then 0 else x

@[grind =] theorem rect_eq (x : Rat) : rect x = if x ≤ 0 then 0 else x := rfl

def sq (x : Rat) := x*x
def energy (vs : List V) (h : V → Rat) := total (fun v => sq (h v)) vs

theorem sq_nonneg (x : Rat) : 0 ≤ sq x := by
  by_cases hx : 0 ≤ x
  · exact Rat.mul_nonneg hx hx
  · have h := Rat.mul_nonneg (show 0 ≤ -x by grind) (show 0 ≤ -x by grind)
    unfold sq
    rw [Rat.neg_mul,Rat.mul_neg] at h
    grind

theorem mul_sub_left (a b c : Rat) : (a-b)*c = a*c-b*c := by grind

theorem sq_le {x k : Rat} (h1 : -k ≤ x) (h2 : x ≤ k) : sq x ≤ sq k := by
  have h := Rat.mul_nonneg (show 0 ≤ k-x by grind) (show 0 ≤ k+x by grind)
  rw [mul_sub_left, Rat.mul_add, Rat.mul_add, Rat.mul_comm x k] at h
  unfold sq
  grind

theorem le_of_sq_le {x k : Rat} (hk : 0 ≤ k) (h : sq x ≤ sq k) : x ≤ k := by
  apply Classical.byContradiction
  intro hh
  have h1 := Rat.mul_lt_mul_of_pos_right (show k < x by grind) (show 0 < x by grind)
  have h2 := Rat.mul_le_mul_of_nonneg_left (show k ≤ x by grind) hk
  unfold sq at h
  grind

theorem energy_nonneg (vs : List V) (h : V → Rat) : 0 ≤ energy vs h :=
  total.nonneg fun _ _ => sq_nonneg _

theorem energy_zero (vs : List V) : energy vs (fun _ => 0) = 0 := by
  simp [energy, sq,total.zero]

theorem energy_term (J : Instance V) (h : V → Rat) (x : V) :
    sq (h x) ≤ energy J.vertices h :=
  total.term (f:=fun v => sq (h v)) (fun _ _ => sq_nonneg _) _ (J.complete x)

def Box (D : Rat) (h : V → Rat) := ∀ x, 0 ≤ h x ∧ h x ≤ D

def prices (h : V → Rat) (v : V) := (h v).floor.toNat

theorem price_nat {x : Rat} (hx : 0 ≤ x) :
    (x.floor.toNat : Rat) ≤ x ∧ x ≤ (x.floor.toNat : Rat)+1 := by
  have hh : (0 : Int) ≤ x.floor := Rat.le_floor_iff.mpr hx
  rw [← Rat.intCast_natCast, Int.toNat_of_nonneg hh]
  have hu := Rat.lt_floor_add_one x
  rw [Rat.intCast_add] at hu
  exact ⟨Rat.floor_le x,Rat.le_of_lt hu⟩

theorem prices_le {h : V → Rat} {T : Nat} (hh : Box (T : Rat) h) (v : V) :
    prices h v ≤ T :=
  Rat.natCast_le_natCast.mp (Rat.le_trans (price_nat (hh v).1).1 (hh v).2)

theorem square_step {h q y z K : Rat}
    (hy : 0 ≤ y ∧ y ≤ 1) (hz : 0 ≤ z ∧ z ≤ K)
    (hk : 1 ≤ K) (hprice : q ≤ h ∧ h ≤ q+1) :
    sq (rect (h+(y-z))) ≤ sq h + 2 * (q*(y-z)) + sq (K+1) := by
  have hsq := sq_le (x:=y-z) (k:=K) (by grind) (by grind)
  have hr : (h-q)*(y-z) ≤ K := by
    have hm := Rat.mul_le_mul_of_nonneg_left (show y-z ≤ K by grind) (show 0 ≤ h-q by grind)
    have hu := Rat.mul_le_mul_of_nonneg_right (show h-q ≤ 1 by grind) (show 0 ≤ K by grind)
    rw [Rat.one_mul] at hu
    exact Rat.le_trans hm hu
  have hrect : sq (rect (h+(y-z))) ≤ sq (h+(y-z)) := by
    unfold rect
    split
    · have := sq_nonneg (h+(y-z)); simp only [sq,Rat.mul_zero] at *; grind
    · exact Rat.le_refl
  have heq : sq (h+(y-z)) = sq h + 2 * (q*(y-z)) + 2*((h-q)*(y-z)) + sq (y-z) := by
    unfold sq
    grind
  have heq' : sq (K+1) = sq K + 2*K + 1 := by unfold sq; grind
  grind

end DirectedOP
