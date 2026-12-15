import DirectedOP.Sum

namespace DirectedOP

variable {V : Type}

theorem total_singleton {vs : List V} [DecidableEq V] {x : V} (h : x ∈ vs)
    (hn : vs.Nodup) (f : V → Rat) :
    total (fun v => if v = x then f v else 0) vs = f x := by
  induction vs with
  | nil => contradiction
  | cons y ys ih =>
    rw [List.nodup_cons] at hn
    rw [total]
    by_cases he : y = x
    · subst y
      have hz : total (fun v => if v = x then f v else 0) ys = 0 := by
        apply Eq.trans _ (total.zero ys)
        apply total.congr
        intro v hv
        rw [if_neg (show v ≠ x by grind)]
      rw [if_pos rfl,hz]
      grind
    · rw [if_neg he,ih (by grind) hn.2]
      grind

variable (I : Instance V)

def qmax (a b : Rat) : Rat := if a ≤ b then b else a

@[grind =] theorem qmax_eq (a b : Rat) : qmax a b = if a ≤ b then b else a := rfl

def peak : List V → Rat
  | [] => 0
  | v::vs => qmax (I.w v) (peak vs)

theorem peak_nonneg (xs : List V) : 0 ≤ peak I xs := by
  cases xs with
  | nil => exact Rat.le_refl
  | cons v vs =>
    rw [peak]
    have := I.positive v
    grind

theorem le_peak {xs : List V} {v : V} (hv : v ∈ xs) : I.w v ≤ peak I xs := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    rw [peak]
    rcases List.mem_cons.mp hv with rfl|h
    · grind
    · have := ih h
      grind

theorem peak_le {xs : List V} {m : Rat} (hm : 0 ≤ m)
    (h : ∀ v ∈ xs, I.w v ≤ m) : peak I xs ≤ m := by
  induction xs with
  | nil => exact hm
  | cons x xs ih =>
    rw [peak]
    have := h x (.head _)
    have := ih (fun y hy => h y (.tail _ hy))
    grind

theorem peak_mem {xs : List V} (h : xs ≠ []) : ∃ z ∈ xs, I.w z = peak I xs := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    by_cases hx : peak I xs ≤ I.w x
    · exact ⟨x, .head _, by rw [peak]; grind⟩
    · have hn : xs ≠ [] := by
        intro he
        subst xs
        exact hx (I.positive x)
      obtain ⟨v,hv,he⟩ := ih hn
      exact ⟨v, .tail _ hv, by rw [peak]; grind⟩

theorem peak_sub {l r : List V} (h : ∀ x ∈ l, x ∈ r) :
    peak I l ≤ peak I r :=
  peak_le I (peak_nonneg I r) (fun x hx => le_peak I (h x hx))

theorem peak_append (l r : List V) : peak I (l ++ r) = qmax (peak I l) (peak I r) := by
  have h0 := peak_nonneg I l
  have h1 := peak_sub I (l:=l) (r:=l++r) (fun x h => List.mem_append_left _ h)
  have h2 := peak_sub I (l:=r) (r:=l++r) (fun x h => List.mem_append_right _ h)
  have h3 : peak I (l++r) ≤ qmax (peak I l) (peak I r) := by
    apply peak_le I (by grind)
    intro x hx
    rcases List.mem_append.mp hx with hl|hr
    · have := le_peak I hl; grind
    · have := le_peak I hr; grind
  grind

variable [DecidableEq V]

theorem value_empty : value I [] = 0 := by
  rw [value_dot,dot]
  simp [bit,total.zero]

theorem value_one (x : V) : value I [x] = I.w x := by
  rw [value_dot,dot,← total_singleton (I.complete x) I.once I.w]
  apply total.congr
  intro v _
  simp [bit]
  split <;> simp

theorem value_same {l r : List V} (h : ∀ x, x ∈ l ↔ x ∈ r) :
    value I l = value I r := by
  rw [value_dot,value_dot,dot,dot]
  apply total.congr
  intro x _
  simp only [bit,h x]

theorem value_disjoint (l r : List V) (h : ∀ v ∈ l, v ∉ r) :
    value I (l ++ r) = value I l + value I r := by
  rw [value_dot,value_dot,value_dot,dot,dot,dot, ← total.add]
  apply total.congr
  intro x _
  have := h x
  simp only [bit, List.mem_append]
  split <;> split <;> split <;> grind

theorem value_add (x : V) (xs : List V) (hx : x ∉ xs) :
    value I (x::xs) = I.w x + value I xs := by
  have h := value_disjoint I [x] xs (by simpa using hx)
  rw [value_one] at h
  exact h

theorem value_split (l r : List V) :
    value I (l++r) ≤ value I l + value I r :=
  value_cover I (fun _ h => List.mem_append.mp h)

theorem value_peak (xs : List V) : peak I xs ≤ value I xs := by
  apply peak_le I (value_nonneg I xs)
  intro v hv
  rw [← value_one I v]
  apply value_mono
  simpa using hv

omit [DecidableEq V] in
theorem total_w_nonneg (xs : List V) : 0 ≤ total I.w xs :=
  total.nonneg (fun x _ => I.positive x)

theorem total_w_eq {xs : List V} (h : xs.Nodup) : total I.w xs = value I xs := by
  induction xs with
  | nil => exact (value_empty I).symm
  | cons x xs ih =>
    rw [List.nodup_cons] at h
    rw [total,ih h.2,value_add _ _ _ h.1]

end DirectedOP
