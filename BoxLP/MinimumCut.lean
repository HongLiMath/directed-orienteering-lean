import BoxLP.Cap
import BoxLP.Order

/-! Directed minimum entering cuts via a polynomial-size order program. -/
open Finset
open scoped Classical
noncomputable section
namespace Multi
open PathTSP LP
variable {V : Type} [Fintype V] [DecidableEq V]

abbrev Node (V : Type) := V ⊕ Edge V
def implications (V : Type) [Fintype V] [DecidableEq V] : Finset (Node V × Node V) :=
  (univ.image fun e : Edge V => (Sum.inr e, Sum.inl e.1)) ∪
  (univ.image fun e : Edge V => (Sum.inr e, Sum.inl e.2))

def fixedOut (U : Finset V) : Finset (Node V) := Uᶜ.image Sum.inl
def order (U : Finset V) (a : V) := orderRows (implications V) {Sum.inl a} (fixedOut U)
def property (U : Finset V) (a : V) := OrderLP (implications V) {Sum.inl a} (fixedOut U)

def price (x : Weights V) : Node V → ℝ :=
  Sum.elim (fun v => ∑ e : Edge V, if e.2 = v then x e else 0) (fun e => -x e)

theorem price_cost (x : Weights V) (z : Node V → ℝ) :
    cost (price x) z = ∑ e, x e * (z (Sum.inl e.2) - z (Sum.inr e)) := by
  rw [cost,Fintype.sum_sum_type]
  simp only [price,Sum.elim_inl,Sum.elim_inr,sum_mul,ite_mul,zero_mul,neg_mul,sum_neg_distrib]
  rw [sum_comm]
  simp only [sum_ite_eq,mem_univ,if_true,mul_sub,sum_sub_distrib]
  rw [sub_eq_add_neg]

def indicate (S : Finset V) : Node V → ℝ :=
  Sum.elim (fun v => if v ∈ S then 1 else 0)
    (fun e => if e.1 ∈ S ∧ e.2 ∈ S then 1 else 0)

variable {S U : Finset V} {a : V} {z : Node V → ℝ} {x : Weights V}

theorem indicate_valid (ha : a ∈ S) (hs : S ⊆ U) : property U a (indicate S) := by
  constructor
  · rintro (v|e) <;> simp [indicate] <;> split <;> simp
  · intro i hi
    rw [mem_singleton.mp hi]
    simp [indicate,ha]
  · intro i hi
    obtain ⟨v,h,rfl⟩ := mem_image.mp hi
    exact if_neg (fun hv => mem_compl.mp h (hs hv))
  intro m h
  rcases mem_union.mp h with t|t <;> obtain ⟨e,_,rfl⟩ := mem_image.mp t <;>
    by_cases h : e.1 ∈ S <;> by_cases k : e.2 ∈ S <;> simp [indicate,h,k]

theorem indicate_cost (x : Weights V) (S : Finset V) :
    cost (price x) (indicate S) = cap x S := by
  rw [price_cost,cap,cutIn,sum_filter]
  apply sum_congr rfl
  intro e _
  by_cases h : e.1 ∈ S <;> by_cases k : e.2 ∈ S <;> simp [indicate,h,k,cross]

def nodes (z : Node V → ℝ) := univ.filter fun v => z (Sum.inl v) = 1

theorem decode_cost (p : ∀ e, 0 ≤ x e) (h : property U a z) (i : ∀ j, z j = 0 ∨ z j = 1) :
    cap x (nodes z) ≤ cost (price x) z := by
  rw [price_cost,cap,cutIn,sum_filter]
  apply sum_le_sum
  intro e _
  have f (v : V) : v ∈ nodes z ↔ z (Sum.inl v) = 1 := by simp [nodes]
  have l : z (Sum.inr e) ≤ z (Sum.inl e.1) :=
    h.arcs _ (mem_union_left _ (mem_image_of_mem _ (mem_univ e)))
  have r : z (Sum.inr e) ≤ z (Sum.inl e.2) :=
    h.arcs _ (mem_union_right _ (mem_image_of_mem _ (mem_univ e)))
  split
  · rename_i g
    have q := (i (Sum.inl e.1)).resolve_right (mt (f _).mpr g.1)
    have zz := le_antisymm (l.trans_eq q) (h.box _).1
    simp [(f _).mp g.2,zz]
  exact mul_nonneg (p e) (sub_nonneg.mpr r)

def best (U : Finset V) (a : V) (x : Weights V) :=
  nodes ((ideal (order U a) (price x)).getD 0)

structure IsLeastCut (U : Finset V) (a : V) (x : Weights V) (S : Finset V) : Prop where
  anchor : a ∈ S
  sub : S ⊆ U
  least : ∀ T, a ∈ T → T ⊆ U → cap x S ≤ cap x T

theorem best_cut (ha : a ∈ U) (p : ∀ e, 0 ≤ x e) :
    IsLeastCut U a x (best U a x) := by
  have h := ideal_ok (order U a) (price x)
  rw [show Feas (order U a) = property U a from order_eq ..] at h
  unfold best
  cases eq : ideal (order U a) (price x) with
  | none =>
    rw [eq] at h
    exact False.elim (h ⟨indicate U,indicate_valid ha (Subset.refl U)⟩)
  | some z =>
    rw [eq] at h
    change Opt.LexMin (property U a) _ z at h
    have k := h.minimum.valid
    change IsLeastCut U a x (nodes z)
    refine ⟨mem_filter.mpr ⟨mem_univ a,k.pins _ (mem_singleton_self _)⟩,?_,?_⟩
    · intro v m
      by_contra n
      have zero := k.zeros _ (mem_image_of_mem Sum.inl (mem_compl.mpr n))
      exact zero_ne_one (zero.symm.trans (mem_filter.mp m).2)
    intro T aT t
    exact (decode_cost p k (order_integral h)).trans
      ((h.minimum.le _ (indicate_valid aT t)).trans_eq (indicate_cost _ _))

end Multi
