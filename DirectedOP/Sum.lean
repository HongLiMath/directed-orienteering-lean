import DirectedOP.Pieces
namespace DirectedOP

/-- Sums over lists retain multiplicity. All sums use exact rationals. -/
def total {α : Type} (f : α → Rat) : List α → Rat
  | [] => 0
  | x :: xs => f x + total f xs

namespace total
variable {α β : Type}

theorem congr {f g : α → Rat} {xs : List α} (h : ∀ x ∈ xs, f x = g x) :
    total f xs = total g xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [total,total,h x (.head _),ih (fun y hy => h y (.tail _ hy))]

theorem mono {f g : α → Rat} {xs : List α} (h : ∀ x ∈ xs, f x ≤ g x) :
    total f xs ≤ total g xs := by
  induction xs with
  | nil => exact Rat.le_refl
  | cons x xs ih =>
    rw [total,total]
    have := h x (.head _)
    have := ih (fun y hy => h y (.tail _ hy))
    grind

theorem nonneg {f : α → Rat} {xs : List α} (h : ∀ x ∈ xs, 0 ≤ f x) :
    0 ≤ total f xs := by
  induction xs with
  | nil => exact Rat.le_refl
  | cons x xs ih =>
    rw [total]
    have := h x (.head _)
    have := ih (fun y hy => h y (.tail _ hy))
    grind

theorem term {f : α → Rat} {xs : List α} (h : ∀ x ∈ xs, 0 ≤ f x) (x : α)
    (hx : x ∈ xs) : f x ≤ total f xs := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    rw [total]
    have := h y (.head _)
    have ht := fun z hz => h z (.tail _ hz)
    rcases List.mem_cons.mp hx with rfl|h'
    · have := nonneg ht
      grind
    · have := ih ht h'
      grind

theorem zero (xs : List α) : total (fun _ => 0) xs = 0 := by
  induction xs <;> simp [total, *] <;> grind

theorem add (f g : α → Rat) (xs : List α) :
    total (fun x => f x + g x) xs = total f xs + total g xs := by
  induction xs with
  | nil => simp [total] <;> grind
  | cons x xs ih => simp only [total,ih]; grind

theorem sub (f g : α → Rat) (xs : List α) :
    total (fun x => f x - g x) xs = total f xs - total g xs := by
  induction xs with
  | nil => simp [total] <;> grind
  | cons x xs ih => simp only [total,ih]; grind

theorem scale (c : Rat) (f : α → Rat) (xs : List α) :
    total (fun x => c * f x) xs = c * total f xs := by
  induction xs with
  | nil => simp [total] <;> grind
  | cons x xs ih => simp only [total,ih,Rat.mul_add]

theorem scaleR (f : α → Rat) (c : Rat) (xs : List α) :
    total (fun x => f x * c) xs = total f xs * c := by
  induction xs with
  | nil => simp [total] <;> grind
  | cons x xs ih => simp only [total,ih,Rat.add_mul]

theorem append (f : α → Rat) (xs ys : List α) :
    total f (xs ++ ys) = total f xs + total f ys := by
  induction xs with
  | nil => simp [total] <;> grind
  | cons x xs ih => simp only [List.cons_append,total,ih,Rat.add_assoc]

theorem map (f : β → Rat) (g : α → β) (xs : List α) :
    total f (xs.map g) = total (fun x => f (g x)) xs := by
  induction xs <;> simp [total, *]

theorem flatMap (f : β → Rat) (g : α → List β) (xs : List α) :
    total f (xs.flatMap g) = total (fun x => total f (g x)) xs := by
  induction xs <;> simp [total,append, *]

theorem swap (f : α → β → Rat) (xs : List α) (ys : List β) :
    total (fun x => total (f x) ys) xs =
      total (fun y => total (fun x => f x y) xs) ys := by
  induction xs with
  | nil => simp [total,zero]
  | cons x xs ih =>
    simp only [total,ih]
    rw [add]

theorem constant (c : Rat) (xs : List α) :
    total (fun _ => c) xs = (xs.length : Rat) * c := by
  induction xs with
  | nil => simp [total] <;> grind
  | cons x xs ih =>
    rw [total,ih,List.length_cons]
    rw [Rat.natCast_add,Rat.add_mul]
    grind

end total

variable {V : Type} (I : Instance V)

def dot (u v : V → Rat) (xs : List V) := total (fun x => u x * v x) xs
def bit [DecidableEq V] (xs : List V) (v : V) : Rat := if v ∈ xs then 1 else 0

theorem bit_bounds [DecidableEq V] (xs : List V) (v : V) :
    0 ≤ bit xs v ∧ bit xs v ≤ 1 := by
  unfold bit
  split <;> decide

theorem value_dot [DecidableEq V] (xs : List V) :
    value I xs = dot I.w (bit xs) I.vertices := by
  suffices ∀ vs : List V, collect I xs vs = dot I.w (bit xs) vs from this _
  intro vs
  unfold dot
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    rw [collect,total,ih]
    unfold bit
    split <;> simp_all

end DirectedOP
