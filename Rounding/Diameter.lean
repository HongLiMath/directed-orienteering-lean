import Rounding.Fare
open Finset
open scoped Classical
noncomputable section
namespace Multi
open PathTSP.Exact

variable {V : Type} [Fintype V] [DecidableEq V]
  {U W S B : Finset V} {q : Edge V → ℚ} {y : Finset V → ℚ}
  {L : Finset (Finset V)} {s t : V} {z : Copies V}

theorem cap_complement {x : Weights V} (c : circ x) (S : Finset V) :
    cap x (univ \ S) = cap x S := by
  rw [cut_balance c S,cap]
  have e : cutIn (univ \ S) = cutOut S := by
    ext e; simp [cutIn,cutOut,cross,and_comm]
  rw [e]

theorem hits_complement (c : circ (liftNat z)) (S : Finset V) :
    hits z (univ \ S) = hits z S := cap_complement c S

def Joins (B : Finset V) (z : Copies V) :=
  ∀ S : Finset V, (B \ S).Nonempty → (B ∩ S).Nonempty → 1 ≤ hits z S

namespace Nice
open PathTSP.Scan
def far (q : Edge V → ℚ) (L : Finset (Finset V)) (y : Finset V → ℚ)
    {W : Finset V} (h : W.Nonempty) :=
  PathTSP.Scan.best (h.product h) fun e => -score q L y W e

def diam (q : Edge V → ℚ) (L : Finset (Finset V)) (y : Finset V → ℚ)
    (W : Finset V) : ℚ :=
  if h : W.Nonempty then score q L y W (far q L y h) else 0

theorem far_mem (q : Edge V → ℚ) (L : Finset (Finset V)) (y : Finset V → ℚ)
    (h : W.Nonempty) : (far q L y h).1 ∈ W ∧ (far q L y h).2 ∈ W :=
  mem_product.mp (best_spec (h.product h) fun e => -score q L y W e).1

theorem score_le (i : s ∈ W) (j : t ∈ W) (q : Edge V → ℚ) (L : Finset (Finset V))
    (y : Finset V → ℚ) : score q L y W (s,t) ≤ diam q L y W := by
  have h := show W.Nonempty from ⟨s,i⟩
  rw [diam,dif_pos h]
  exact neg_le_neg_iff.mp ((best_spec (h.product h) fun e => -score q L y W e).2
    (s,t) (mem_product.mpr ⟨i,j⟩))

theorem walk_cost (l : Laminar U q L y) (h : W ∈ L) (i : s ∈ W) (j : t ∈ W) :
    fare y (walk q L s t) + (depth L y W s:ℝ) ≤ (diam q L y W:ℝ) := by
  rw [score_eq l h i j]
  exact_mod_cast score_le i j q L y

theorem diam_bounds (l : Laminar U q L y) (W : Finset V) :
    0 ≤ diam q L y W ∧ diam q L y W ≤ mass y (inner L W) := by
  unfold diam
  split
  · exact ⟨mass_nn l _,mass_le l (filter_subset _ _)⟩
  exact ⟨le_rfl,mass_nn l _⟩

def spine (q : Edge V → ℚ) (L : Finset (Finset V)) (y : Finset V → ℚ) (W : Finset V) :=
  if h : W.Nonempty then
    let e := far q L y h
    visits q L e.1 e.2 ∪ visits q L e.2 e.1
  else ∅

def tour (q : Edge V → ℚ) (L : Finset (Finset V)) (y : Finset V → ℚ) (W : Finset V) :=
  if h : W.Nonempty then
    let e := far q L y h
    walk q L e.1 e.2 + walk q L e.2 e.1
  else 0

theorem before_return (q : Edge V → ℚ) (L : Finset (Finset V)) (i : s ∉ S)
    (m : ((visits q L s t ∪ visits q L t s) ∩ S).Nonempty) :
    1 ≤ hits (walk q L s t + walk q L t s) S := by
  rw [hits_add]
  have f (v) (a : v ∈ visits q L s t) (r : v ∈ S) :=
    (steps_hit i v a r).trans (le_add_of_nonneg_right (hits_nn (walk q L t s) S))
  by_cases b : t ∈ S
  · exact f t (by simp [visits,seen]) b
  obtain ⟨v,k⟩ := m
  obtain ⟨a,r⟩ := mem_inter.mp k
  rcases mem_union.mp a with p|p
  · exact f v p r
  exact (steps_hit b v p r).trans (le_add_of_nonneg_left (hits_nn _ _))

end Nice
end Multi
