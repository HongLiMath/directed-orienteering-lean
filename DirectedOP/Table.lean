import DirectedOP.Sum

namespace DirectedOP

structure Row (V : Type) where
  path : List V
  weight : Rat
  extra : Rat
  marks : List V

namespace Row
variable {V : Type} [DecidableEq V]

def hits (R : List (Row V)) (v : V) :=
  total (fun r => r.weight * bit r.path v) R

def flags (R : List (Row V)) (v : V) :=
  total (fun r => r.weight * bit r.marks v) R

def mass (R : List (Row V)) := total weight R

def expense (R : List (Row V)) := total (fun r => r.weight * r.extra) R

def Valid (I : Instance V) (a b : V) (H : Rat) (r : Row V) : Prop :=
  0 ≤ r.weight ∧ 0 ≤ r.extra ∧
  Eligible I b H r.path ∧ length I a b r.path ≤ (1+r.extra)*H ∧
  ∀ v ∈ r.marks, v ∈ r.path

theorem flags_le {I : Instance V} {a b : V} {H : Rat}
    {R : List (Row V)} (hr : ∀ r ∈ R, Valid I a b H r) (x : V) :
    flags R x ≤ hits R x := by
  apply total.mono
  intro r h
  apply Rat.mul_le_mul_of_nonneg_left _ (hr r h).1
  have he := (hr r h).2.2.2.2 x
  unfold bit
  split <;> split <;> grind

theorem hits_value (I : Instance V) (R : List (Row V)) :
    dot I.w (hits R) I.vertices = total (fun r => r.weight * value I r.path) R := by
  unfold dot hits
  calc
    _ = total (fun v => total (fun r => I.w v * (r.weight * bit r.path v)) R) I.vertices := by
      apply total.congr
      intro v _
      rw [total.scale]
    _ = _ := by
      rw [total.swap (fun v (r : Row V) => I.w v * (r.weight * bit r.path v))]
      apply total.congr
      intro r _
      rw [value_dot, dot, ← total.scale]
      apply total.congr
      intro v _
      rw [← Rat.mul_assoc, Rat.mul_comm (I.w v), Rat.mul_assoc]

theorem upper (I : Instance V) (R : List (Row V)) {A : Rat}
    (h : ∀ r ∈ R, 0 ≤ r.weight ∧ value I r.path ≤ (1+r.extra)*A) :
    dot I.w (hits R) I.vertices ≤ (mass R + expense R)*A := by
  rw [hits_value, mass, expense, ← total.add, ← total.scaleR]
  apply total.mono
  intro r hr
  have hm := Rat.mul_le_mul_of_nonneg_left (h r hr).2 (h r hr).1
  rw [← Rat.mul_assoc, Rat.mul_add, Rat.mul_one] at hm
  exact hm

end Row

variable {V : Type} [DecidableEq V] (I : Instance V)

/-- Choose using the internal-label reward, excluding the sentinels. -/
def select (a b : V) (H : Rat) : List (List V) → List V
  | [] => []
  | x::xs =>
    let old := select a b H xs
    if length I a b x ≤ 2*H ∧ value I old < value I x then x else old

theorem select_spec (a b : V) (H : Rat) (hb : I.d a b ≤ 2*H)
    (xs : List (List V)) :
    length I a b (select I a b H xs) ≤ 2*H ∧
    ∀ x ∈ xs, length I a b x ≤ 2*H → value I x ≤ value I (select I a b H xs) := by
  induction xs with
  | nil => exact ⟨hb,by simp⟩
  | cons x xs ih =>
    obtain ⟨h0,h1⟩ := ih
    simp only [select]
    split
    · rename_i h
      refine ⟨h.1,?_⟩
      intro y hy hcost
      rcases List.mem_cons.mp hy with rfl|hy
      · exact Rat.le_refl
      · exact Rat.le_trans (h1 y hy hcost) (Rat.le_of_lt h.2)
    · refine ⟨h0,?_⟩
      intro y hy hcost
      rcases List.mem_cons.mp hy with rfl|hy
      · grind
      · exact h1 y hy hcost

abbrev TableSolver (V : Type) := Instance V → V → V → Rat → List (Row V)

def TableCorrect (g : TableSolver V) : Prop :=
  ∀ (J : Instance V) (a b : V) (H : Rat), 0 ≤ H → (∀ v, J.d a v = 0) →
    let R := g J a b H
    (∀ r ∈ R, Row.Valid J a b H r) ∧ Row.mass R = 16 ∧ Row.expense R ≤ 544 ∧
    ∀ o, length J a b o ≤ H → 97 * value J o ≤ 100 * dot J.w (Row.hits R) J.vertices

def extract (g : TableSolver V) (J : Instance V) (a b : V) (H : Rat) :=
  select J a b H ((g J a b H).flatMap (fun r => pieces r.path))

theorem extract_correct {g : TableSolver V} (hg : TableCorrect g) :
    SideCorrect (extract g) := by
  intro J a b H hH ha
  let R := g J a b H
  let z := extract g J a b H
  obtain ⟨hr,hm,he,hcov⟩ := hg J a b H hH ha
  obtain ⟨hc,hmax⟩ := select_spec J a b H (by rw [ha]; grind)
    (R.flatMap (fun r => pieces r.path))
  refine ⟨hc,?_⟩
  intro o ho
  have hA := value_nonneg J z
  have hup : dot J.w (Row.hits R) J.vertices ≤ (Row.mass R + Row.expense R)*value J z := by
    apply Row.upper
    intro r h
    obtain ⟨hw,hen,hel,hlen,_⟩ := hr r h
    exact ⟨hw, pieces_bound J a b hH ha hen hel hlen hA
      (fun p hp => hmax p (List.mem_flatMap.mpr ⟨r,h,hp⟩))⟩
  have hbudget : Row.mass R + Row.expense R ≤ 560 := by
    change Row.mass R = 16 at hm
    change Row.expense R ≤ 544 at he
    grind
  have hu := Rat.mul_le_mul_of_nonneg_right hbudget hA
  have hlow : 97 * value J o ≤ 100 * dot J.w (Row.hits R) J.vertices := hcov o ho
  change value J o ≤ 600 * value J z
  grind

end DirectedOP
