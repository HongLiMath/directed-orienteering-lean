import DirectedOP.Reduction

namespace DirectedOP

/-- A finite directed network. A missing arc is distinct from an arc of
length zero. Waiting at a vertex is allowed without using an arc. -/
structure Graph (V : Type) where
  vertices : List V
  once : vertices.Nodup
  complete : ∀ x, x ∈ vertices
  arc : V → V → Option Rat
  valid : ∀ x y r, arc x y = some r → 0 ≤ r
  w : V → Rat
  positive : ∀ x, 0 ≤ w x

namespace Graph
variable {V : Type} [DecidableEq V] (G : Graph V)

/-- Base weights with a caller-supplied charge for missing arcs. -/
def weight (m : Rat) (x y : V) : Rat :=
  if x = y then 0 else (G.arc x y).getD m

def legalStep (x y : V) : Prop := x = y ∨ (G.arc x y).isSome

def legal (s t : V) : List V → Prop
  | [] => G.legalStep s t
  | x::xs => G.legalStep s x ∧ legal x t xs

def cost (m : Rat) (s t : V) : List V → Rat
  | [] => G.weight m s t
  | x::xs => G.weight m s x + cost m x t xs

/-- Missing arcs have no semantic cost because legality is imposed separately. -/
def feasible (s t : V) (B : Rat) (xs : List V) : Prop :=
  G.legal s t xs ∧ G.cost 0 s t xs ≤ B

theorem weight_nonneg {m : Rat} (hm : 0 ≤ m) (s t : V) : 0 ≤ G.weight m s t := by
  unfold weight
  split
  · exact Rat.le_refl
  · cases ha : G.arc s t with
    | none => exact hm
    | some r => exact G.valid _ _ _ ha

theorem cost_nonneg {m : Rat} (hm : 0 ≤ m) (s t : V) (xs : List V) :
    0 ≤ G.cost m s t xs := by
  induction xs generalizing s with
  | nil => exact G.weight_nonneg hm s t
  | cons x xs ih =>
    rw [cost]
    have := G.weight_nonneg hm s x
    have := ih x
    grind

theorem step_cost (m : Rat) {s t : V} (h : G.legalStep s t) :
    G.weight m s t = G.weight 0 s t := by
  unfold legalStep at h
  unfold weight
  cases h' : G.arc s t <;> simp_all

theorem legal_cost (m : Rat) {s t : V} {xs : List V} (h : G.legal s t xs) :
    G.cost m s t xs = G.cost 0 s t xs := by
  induction xs generalizing s with
  | nil => exact G.step_cost m h
  | cons x xs ih =>
    rw [legal] at h
    rw [cost, cost, G.step_cost m h.1, ih h.2]

theorem step_of_lt {m : Rat} {s t : V} (h : G.weight m s t < m) :
    G.legalStep s t := by
  unfold weight at h
  unfold legalStep
  split at h
  · exact .inl (by assumption)
  · cases h' : G.arc s t with
    | some r => exact .inr rfl
    | none => simp [h'] at h

theorem legal_of_lt {m : Rat} (hm : 0 ≤ m) {s t : V} {xs : List V}
    (h : G.cost m s t xs < m) : G.legal s t xs := by
  induction xs generalizing s with
  | nil => exact G.step_of_lt h
  | cons x xs ih =>
    rw [cost] at h
    have := G.weight_nonneg hm s x
    have := G.cost_nonneg hm x t xs
    exact ⟨G.step_of_lt (m:=m) (by grind), ih (by grind)⟩

theorem feasible_iff {B : Rat} (hB : 0 ≤ B) {s t : V} {xs : List V} :
    G.feasible s t B xs ↔ G.cost (B+1) s t xs ≤ B := by
  constructor
  · rintro ⟨h,hl⟩
    rwa [G.legal_cost _ h]
  · intro hl
    have h := G.legal_of_lt (m:=B+1) (s:=s) (t:=t) (xs:=xs) (by grind) (by grind)
    exact ⟨h, by rwa [← G.legal_cost (B+1) h]⟩

theorem join (m : Rat) (s u t : V) (xs ys : List V) :
    G.cost m s t (xs ++ u::ys) = G.cost m s u xs + G.cost m u t ys := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih => simp only [List.cons_append, cost, ih, Rat.add_assoc]

theorem simple_cost {m : Rat} (hm : 0 ≤ m) (s t : V) (xs : List V) :
    ∃ ys, ys.Nodup ∧ G.cost m s t ys ≤ G.cost m s t xs := by
  induction xs generalizing s with
  | nil => exact ⟨[], .nil, Rat.le_refl⟩
  | cons x xs ih =>
    obtain ⟨ys, hn, h⟩ := ih x
    rw [cost]
    by_cases hx : x ∈ ys
    · obtain ⟨l,r,rfl⟩ := List.mem_iff_append.mp hx
      rw [G.join] at h
      have hp := G.cost_nonneg hm x x l
      have hs : (x::r).Sublist (l ++ x::r) := List.sublist_append_right _ _
      refine ⟨x::r, hn.sublist hs, ?_⟩
      rw [cost]
      grind
    · refine ⟨x::ys, List.nodup_cons.mpr ⟨hx, hn⟩, ?_⟩
      rw [cost]
      grind

end Graph
end DirectedOP
