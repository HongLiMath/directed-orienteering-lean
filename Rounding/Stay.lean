import Rounding.Nice
open Finset
open scoped Classical
noncomputable section
namespace Multi.Nice
variable {V : Type} [Fintype V] [DecidableEq V]
  {U W : Finset V} {q : Edge V → ℚ} {y : Finset V → ℚ}
  {L : Finset (Finset V)} {s t u a : V} {xs : List V}

def seen (s t : V) (xs : List V) := insert s (insert t xs.toFinset)

omit [Fintype V] in
theorem seen_cons (s t u : V) (xs : List V) :
    seen s t (u::xs) = insert s (seen u t xs) := by ext; simp [seen,or_left_comm]

def Short (q : Edge V → ℚ) (L : Finset (Finset V)) (s t : V) (xs : List V) :=
  (graph q L).cost (budget V+1) s t xs = (graph q L).dist (budget V) s t

def Aligned (q : Edge V → ℚ) (L : Finset (Finset V)) (a s t : V) (xs : List V) :=
  (graph q L).dist (budget V) a t =
    (graph q L).dist (budget V) a s + (graph q L).cost (budget V+1) s t xs

theorem Short.align (h : Short q L s t xs) : Aligned q L s s t xs := by
  unfold Aligned
  rw [DirectedOP.Graph.dist_diag _ (budget_nn _),zero_add,h]

theorem advance (h : Aligned q L a s t (u::xs)) :
    Aligned q L a u t xs ∧
    (graph q L).dist (budget V) a u =
      (graph q L).dist (budget V) a s + (graph q L).weight (budget V + 1) s u ∧
    Short q L u t xs := by
  let G := graph q L
  let d := G.dist (budget V)
  have b := budget_nn V
  have p : d a t ≤ d a u + d u t := G.dist_triangle b _ _ _
  have l : d a u ≤ d a s + G.weight (budget V+1) s u :=
    (G.dist_triangle b a s u).trans (add_le_add le_rfl (G.dist_min b _ _ []))
  have r : d u t ≤ G.cost (budget V+1) u t xs := G.dist_min b u t xs
  change d a t = d a s + (G.weight (budget V+1) s u + G.cost (budget V+1) u t xs) at h
  change d a t = d a u + G.cost (budget V+1) u t xs ∧
    d a u = d a s + G.weight (budget V+1) s u ∧ G.cost (budget V+1) u t xs = d u t
  exact ⟨by linarith,by linarith,by linarith⟩

theorem no_jump (l : Laminar U q L y) (h : W ∈ L) (i : a ∈ W) (o : s ∉ W)
    (eq : (graph q L).dist (budget V) a u = (graph q L).dist (budget V) a s +
      (graph q L).weight (budget V+1) s u) : u ∉ W := by
  intro b
  have z := reach_bound l h i b
  rw [eq] at z
  exact (not_le_of_gt z) ((enter_bound h o b q).trans
    (le_add_of_nonneg_left ((graph q L).dist_nonneg (budget_nn _) _ _)))

theorem no_return (l : Laminar U q L y) (h : W ∈ L) (i : a ∈ W) (o : s ∉ W)
    (eq : Aligned q L a s t xs) : ∀ v ∈ seen s t xs, v ∉ W := by
  induction xs generalizing s with
  | nil =>
    have k : t ∉ W := no_jump l h i o eq
    simpa [seen] using (show s ∉ W ∧ t ∉ W from ⟨o,k⟩)
  | cons u xs ih =>
    obtain ⟨e,g,_⟩ := advance eq
    rw [seen_cons,forall_mem_insert]
    exact ⟨o,ih (no_jump l h i o g) e⟩

theorem stays (l : Laminar U q L y) (h : W ∈ L) (i : s ∈ W) (j : t ∈ W)
    (p : Short q L s t xs) : seen s t xs ⊆ W := by
  induction xs generalizing s with
  | nil => simp [seen,insert_subset_iff,i,j]
  | cons u xs ih =>
    obtain ⟨e,_,r⟩ := advance p.align
    have k : u ∈ W := by
      by_contra z
      exact no_return l h i z e t (by simp [seen]) j
    rw [seen_cons,insert_subset_iff]
    exact ⟨i,ih k r⟩

theorem legal (l : Laminar U q L y) (h : W ∈ L) (i : s ∈ W) (j : t ∈ W)
    (p : Short q L s t xs) : (graph q L).legal s t xs := by
  apply (graph q L).legal_of_lt (m:=budget V+1) (add_nonneg (budget_nn _) zero_le_one)
  refine lt_of_le_of_lt (le_of_eq p) ?_
  exact (reach_bound l h i j).trans_le ((pow_le_pow_right₀ (base_ge _) (card_le_univ W)).trans
    (le_add_of_nonneg_right zero_le_one))

theorem path_short (q : Edge V → ℚ) (L : Finset (Finset V)) (s t : V) :
    Short q L s t (path q L s t) := (graph q L).witness_cost _ _ _

end Multi.Nice
