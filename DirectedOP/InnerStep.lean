import DirectedOP.Scale

namespace DirectedOP
open Scale
variable {V : Type}

def gap (vs : List V) (q y c : V → Rat) := dot q (fun x => y x - c x) vs
def raise (h y c : V → Rat) (x : V) := rect (h x + (y x - c x))
def asRat (q : V → Nat) (v : V) : Rat := ↑(q v)

theorem raise_box {h y c : V → Rat} {k : Nat} (hy : Box 1 y)
    (hh : Box (k : Rat) h) (hc : ∀ v, 0 ≤ c v) :
    Box ((k+1 : Nat) : Rat) (raise h y c) := by
  intro v
  rw [Rat.natCast_add]
  change 0 ≤ _ ∧ _ ≤ (k : Rat) + 1
  have := hy v
  have := hh v
  have := hc v
  have hk : 0 ≤ (k : Rat) := Rat.natCast_nonneg
  unfold raise rect
  split <;> grind

theorem raise_energy (J : Instance V) {h y c : V → Rat} (hy : Box 1 y)
    (hh : ∀ v, 0 ≤ h v) (hc : Box (capacity J : Rat) c)
    (hg : gap J.vertices (asRat (prices h)) y c ≤ (stepCost J : Rat)) :
    energy J.vertices (raise h y c) ≤ energy J.vertices h + 3 * (stepCost J : Rat) := by
  let k : Rat := capacity J
  let q := asRat (prices h)
  have hk : 1 ≤ k := atLeast (k:=capacity J) (by unfold capacity;omega)
  have ht : energy J.vertices (raise h y c) ≤
      total (fun v => sq (h v) + 2 * (q v * (y v-c v)) + sq (k+1)) J.vertices := by
    apply total.mono
    intro v _
    exact square_step (hy v) (hc v) hk (price_nat (hh v))
  rw [total.add,total.add,total.scale,total.constant] at ht
  change energy J.vertices (raise h y c) ≤ energy J.vertices h +
    2 * gap J.vertices (asRat (prices h)) y c + (n J : Rat)*sq ((capacity J : Rat)+1) at ht
  rw [← step_eq] at ht
  grind

def demand (J : Instance V) (y : V → Rat) (v : V) := rect (y v - margin J)

theorem demand_bounds (J : Instance V) (a : V) {y : V → Rat} (hy : Box 1 y) (v : V) :
    0 ≤ demand J y v ∧ demand J y v ≤ y v ∧ y v ≤ demand J y v + margin J := by
  have := hy v
  have := margin_nonneg J a
  unfold demand rect
  split <;> grind

theorem demand_mono (J : Instance V) {y : V → Rat} {u v : V} (h : y v ≤ y u) :
    demand J y v ≤ demand J y u := by
  unfold demand rect
  split <;> split <;> grind

variable [DecidableEq V] (J : Instance V) (a b : V) (H : Rat) (A : Anchor V)

def ValidResponse (z : Decomp V) :=
  Decomp.cost J a b z ≤ H ∧ z.size ≤ J.vertices.length ∧
    (∀ v, z.covered v → J.d v b ≤ H)

def Separates (y : V → Rat) (q : V → Nat) :=
  (∀ v, q v ≤ count J) ∧
  ∀ o, length J a b o ≤ H → 1 ≤ gap J.vertices (asRat q) y (bit o)

theorem valid_credit {z : Decomp V} (hz : ValidResponse J a b H z) :
    Box (capacity J : Rat) (Decomp.credit A z) := by
  intro v
  obtain ⟨h0,hu⟩ := Decomp.credit_bounds A z v
  have h := Rat.natCast_le_natCast.mpr hz.2.1
  unfold capacity
  rw [Rat.natCast_add,Rat.natCast_mul]
  change _ ∧ _ ≤ 2 + 8 * (J.vertices.length : Rat)
  grind

theorem separator (ha : IsAnchor A) (hb : J.d a b ≤ H)
    {y : V → Rat} {q : V → Nat} (hq : ∀ v, q v ≤ count J)
    (hg : (stepCost J : Rat) <
      gap J.vertices (asRat q) y (Decomp.credit A (DP.response J q (count J) a b H))) :
    Separates J a b H y q := by
  refine ⟨hq,?_⟩
  intro o ho
  have hp := (response_theorem A J ha a b H hq hb).2.2.2.2 o ho
  have hs := atLeast (step_pos J a)
  unfold gap asRat at hg ⊢
  rw [dot_sub] at hg ⊢
  grind

end DirectedOP
