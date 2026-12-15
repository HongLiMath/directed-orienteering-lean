import DirectedOP.DPBest

namespace DirectedOP

variable {V : Type}
abbrev Vec (V : Type) := V → Rat
abbrev Anchor (V : Type) := Circle V → V
def IsAnchor (A : Anchor V) := ∀ q, A q ∈ q.labels

theorem dot_add (u v w : V → Rat) (xs : List V) :
    dot u (fun x => v x + w x) xs = dot u v xs + dot u w xs := by
  simp only [dot,Rat.mul_add,total.add]

theorem mul_sub (x y z : Rat) : x * (y-z) = x*y-x*z := by grind

theorem dot_sub (u v w : V → Rat) (xs : List V) :
    dot u (fun x => v x - w x) xs = dot u v xs - dot u w xs := by
  simp only [dot,mul_sub,total.sub]

theorem dot_scale (u v : V → Rat) (c : Rat) (xs : List V) :
    dot u (fun x => c * v x) xs = c * dot u v xs := by
  unfold dot
  rw [← total.scale]
  apply total.congr
  intro x _
  rw [← Rat.mul_assoc,Rat.mul_comm (u x),Rat.mul_assoc]

theorem dot_comm (u v : V → Rat) (xs : List V) : dot u v xs = dot v u xs := by
  unfold dot
  apply total.congr
  intro x _
  rw [Rat.mul_comm]

theorem dot_total {α : Type} (u : V → Rat) (f : α → V → Rat)
    (xs : List V) (ys : List α) :
    dot u (fun x => total (fun y => f y x) ys) xs =
      total (fun y => dot u (f y) xs) ys := by
  unfold dot
  rw [← total.swap (fun x y => u x * f y x)]
  apply total.congr
  intro x _
  rw [total.scale]

theorem dot_mono {u v w : V → Rat} {xs : List V} (h : ∀ x ∈ xs, 0 ≤ u x)
    (hv : ∀ x ∈ xs, v x ≤ w x) : dot u v xs ≤ dot u w xs :=
  total.mono (fun _ hx => Rat.mul_le_mul_of_nonneg_left (hv _ hx) (h _ hx))

variable [DecidableEq V] (I : Instance V) (A : Anchor V)

def tailSet (q : Circle V) := q.labels.filter (fun v => decide (v ≠ A q))

theorem mem_tail (q : Circle V) (x : V) :
    x ∈ tailSet A q ↔ x ∈ q.labels ∧ x ≠ A q := by
  simp [tailSet]

theorem net_le_tail (ha : IsAnchor A) (q : Circle V) :
    Block.net I q.labels ≤ value I (tailSet A q) := by
  have h : value I q.labels ≤ value I (tailSet A q) + value I [A q] := by
    apply value_cover
    intro v hv
    by_cases he : v = A q
    · exact .inr (by simp [he])
    · exact .inl ((mem_tail A q v).mpr ⟨hv,he⟩)
  rw [value_one] at h
  have := le_peak I (ha q)
  unfold Block.net
  grind

namespace Decomp

def credit (z : Decomp V) (v : V) :=
  2 * bit z.seed v + 8 * total (fun q => bit (tailSet A q) v) z.circles

theorem credit_value (z : Decomp V) (ha : IsAnchor A) :
    price I z ≤ dot I.w (credit A z) I.vertices := by
  unfold price credit
  rw [dot_add,dot_scale,dot_scale,dot_total I.w (fun q => bit (tailSet A q)),← value_dot]
  have h : total (fun q => Block.net I q.labels) z.circles ≤
      total (fun q => dot I.w (bit (tailSet A q)) I.vertices) z.circles := by
    apply total.mono
    intro q _
    rw [← value_dot]
    exact net_le_tail I A ha q
  grind

omit [DecidableEq V] in
theorem count_le_size (z : Decomp V) : z.circles.length ≤ z.size := by
  suffices ∀ qs : List (Circle V), qs.length ≤ (qs.map (fun q => q.labels.length)).sum from
    Nat.le_trans (this _) (Nat.le_add_left _ _)
  intro qs
  induction qs with
  | nil => simp
  | cons q qs ih =>
    rw [List.length_cons,List.map_cons,List.sum_cons]
    have h : 0 < q.labels.length := Nat.zero_lt_succ _
    omega

theorem credit_bounds (z : Decomp V) (v : V) :
    0 ≤ credit A z v ∧ credit A z v ≤ 2 + 8 * (z.size : Rat) := by
  have h1 := bit_bounds z.seed v
  have h2 : 0 ≤ total (fun q => bit (tailSet A q) v) z.circles :=
    total.nonneg (fun q _ => (bit_bounds _ _).1)
  have h3 : total (fun q => bit (tailSet A q) v) z.circles ≤ total (fun _ => 1) z.circles :=
    total.mono (fun q _ => (bit_bounds _ _).2)
  rw [total.constant,Rat.mul_one] at h3
  have h4 : (z.circles.length : Rat) ≤ z.size := Rat.natCast_le_natCast.mpr (count_le_size z)
  unfold credit
  grind

theorem credit_eligible {J : Instance V} {b : V} {H : Rat} {z : Decomp V}
    (h : ∀ v, z.covered v → J.d v b ≤ H) (v : V) (hv : H < J.d v b) :
    credit A z v = 0 := by
  have hn : v ∉ z.seed := fun he => (Rat.not_le.mpr hv) (h v (.inl he))
  have h0 : total (fun q => bit (tailSet A q) v) z.circles = 0 := by
    apply Eq.trans _ (total.zero z.circles)
    apply total.congr
    intro q hq
    have ht : v ∉ tailSet A q :=
      fun he => (Rat.not_le.mpr hv) (h v (.inr ⟨q,hq,((mem_tail _ _ _).mp he).1⟩))
    simp [bit,ht]
  rw [credit,h0,bit,if_neg hn]
  grind

end Decomp

def capacity (J : Instance V) := 2 + 8 * J.vertices.length

theorem response_theorem (J : Instance V) {q : V → Nat} {T : Nat} (ha : IsAnchor A)
    (a b : V) (H : Rat) (hq : ∀ x, q x ≤ T) (hb : J.d a b ≤ H) :
    let z := DP.response J q T a b H
    Decomp.cost J a b z ≤ H ∧ z.size ≤ J.vertices.length ∧
    (∀ v, z.covered v → J.d v b ≤ H) ∧
    (∀ v, 0 ≤ Decomp.credit A z v ∧ Decomp.credit A z v ≤ (capacity J : Rat)) ∧
    ∀ xs, length J a b xs ≤ H →
      dot (fun v => ↑(q v)) (bit xs) J.vertices ≤
        dot (fun v => ↑(q v)) (Decomp.credit A z) J.vertices := by
  obtain ⟨hc,hl,he,hp⟩ := DP.response_spec J q T a b H hq hb
  refine ⟨hc,hl,he,?_,?_⟩
  · intro v
    obtain ⟨hn,hu⟩ := Decomp.credit_bounds A (DP.response J q T a b H) v
    have h := Rat.natCast_le_natCast.mpr hl
    unfold capacity
    rw [Rat.natCast_add,Rat.natCast_mul]
    change _ ∧ _ ≤ 2 + 8 * (J.vertices.length : Rat)
    grind
  · intro xs hx
    have h := hp xs hx
    rw [value_dot] at h
    exact Rat.le_trans h (Decomp.credit_value _ A _ ha)

end DirectedOP
