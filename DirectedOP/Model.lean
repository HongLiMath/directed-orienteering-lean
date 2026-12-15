import Std

/-!
Walks in a finite directed rational distance space. The endpoints are arguments.
Only the internal vertex list is stored. Repeated visits are allowed.
-/
namespace DirectedOP

structure Instance (V : Type) where
  vertices : List V
  once : vertices.Nodup
  complete : ∀ x, x ∈ vertices
  d : V → V → Rat
  diag : ∀ x, d x x = 0
  nonneg : ∀ x y, 0 ≤ d x y
  triangle : ∀ x y z, d x z ≤ d x y + d y z
  w : V → Rat
  positive : ∀ x, 0 ≤ w x

variable {V : Type} (I : Instance V)

def route (s t : V) (xs : List V) := s :: (xs ++ [t])

def length (s t : V) : List V → Rat
  | [] => I.d s t
  | x :: xs => I.d s x + length x t xs

def excess (s t : V) (xs : List V) := length I s t xs - I.d s t

theorem join_length (s u t : V) (xs ys : List V) :
    length I s t (xs ++ u :: ys) = length I s u xs + length I u t ys := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih => simp only [List.cons_append, length, ih, Rat.add_assoc]

theorem hop (s u t : V) (xs : List V) :
    length I s t xs ≤ I.d s u + length I u t xs := by
  cases xs with
  | nil => exact I.triangle s u t
  | cons x xs =>
    simp only [length]
    have := I.triangle s u x
    grind

theorem shortcut_length (s t : V) {xs ys : List V} (h : xs.Sublist ys) :
    length I s t xs ≤ length I s t ys := by
  induction h generalizing s with
  | slnil => exact Rat.le_refl
  | @cons xs ys u h ih =>
    exact Rat.le_trans (ih s) (hop I s u t ys)
  | cons₂ u h ih =>
    simp only [length]
    have := ih u
    grind

theorem direct_le (s t : V) (xs : List V) : I.d s t ≤ length I s t xs :=
  shortcut_length I s t (List.nil_sublist xs)

variable [DecidableEq V]

/-- Sum over the instance enumeration. Each vertex contributes at most once. -/
def collect (visits : List V) : List V → Rat
  | [] => 0
  | v :: vs => (if v ∈ visits then I.w v else 0) + collect visits vs

def value (visits : List V) := collect I visits I.vertices
def reward (s t : V) (xs : List V) := value I (route s t xs)

theorem value_mono {xs ys : List V} (h : ∀ v, v ∈ xs → v ∈ ys) :
    value I xs ≤ value I ys := by
  unfold value
  generalize I.vertices = vs
  induction vs with
  | nil => exact Rat.le_refl
  | cons v vs ih =>
    simp only [collect]
    have := I.positive v
    specialize h v
    split <;> split <;> grind

theorem value_cover {xs ys zs : List V} (h : ∀ v, v ∈ xs → v ∈ ys ∨ v ∈ zs) :
    value I xs ≤ value I ys + value I zs := by
  unfold value
  generalize I.vertices = vs
  induction vs with
  | nil => simp only [collect]; grind
  | cons v vs ih =>
    simp only [collect]
    have := I.positive v
    specialize h v
    split <;> split <;> split <;> grind

/-- A normalized walk allows the prescribed endpoints to coincide. -/
def Proper (s t : V) (xs : List V) : Prop := xs.Nodup ∧ s ∉ xs ∧ t ∉ xs

/-- Keep the last occurrence of every internal vertex other than the endpoints. -/
def tidy (s t : V) : List V → List V
  | [] => []
  | x :: xs =>
    if x = s ∨ x = t ∨ x ∈ xs then tidy s t xs else x :: tidy s t xs

theorem tidy_sublist (s t : V) (xs : List V) : (tidy s t xs).Sublist xs := by
  induction xs with
  | nil => exact .slnil
  | cons x xs ih =>
    rw [tidy]
    split
    · exact .cons x ih
    · exact .cons₂ x ih

theorem mem_tidy (s t v : V) (xs : List V) :
    v ∈ tidy s t xs ↔ v ∈ xs ∧ v ≠ s ∧ v ≠ t := by
  induction xs with
  | nil => simp [tidy]
  | cons x xs ih =>
    rw [tidy]
    split <;> simp only [List.mem_cons, ih] <;> grind

theorem tidy_proper (s t : V) (xs : List V) : Proper s t (tidy s t xs) := by
  refine ⟨?_, by simp [mem_tidy], by simp [mem_tidy]⟩
  induction xs with
  | nil => simp [tidy]
  | cons x xs ih =>
    rw [tidy]
    split
    · exact ih
    · rw [List.nodup_cons, mem_tidy]
      grind

omit [DecidableEq V] in
theorem proper_path {s t : V} {xs : List V} (hne : s ≠ t) (h : Proper s t xs) :
    (route s t xs).Nodup := by
  obtain ⟨hnd, hs, ht⟩ := h
  simp only [route, List.nodup_cons, List.mem_append, List.nodup_append, List.mem_singleton]
  exact ⟨by grind, hnd, by simp, by grind⟩

theorem tidy_reward (s t : V) (xs : List V) :
    reward I s t xs ≤ reward I s t (tidy s t xs) := by
  apply value_mono
  intro v
  simp only [route, List.mem_cons, List.mem_append, mem_tidy]
  grind

theorem append_reward (s u t : V) (xs : List V) :
    reward I s u xs ≤ reward I s t (xs ++ [u]) := by
  apply value_mono
  intro v
  simp only [route, List.mem_cons, List.mem_append]
  grind

theorem prepend_reward (s u t : V) (xs : List V) :
    reward I u t xs ≤ reward I s t (u :: xs) := by
  apply value_mono
  intro v
  simp only [route, List.mem_cons, List.mem_append, List.cons_append]
  grind

end DirectedOP
