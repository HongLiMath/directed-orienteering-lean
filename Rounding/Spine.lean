import Rounding.Diameter
open Finset
open scoped Classical
noncomputable section
namespace Multi.Nice
variable {V : Type} [Fintype V] [DecidableEq V]
  {U W S B : Finset V} {q : Edge V → ℚ} {y : Finset V → ℚ}
  {L : Finset (Finset V)} {s t : V}

theorem spine_spec (l : Laminar U q L y) (h : W ∈ L) :
    (spine q L y W).Nonempty ∧ spine q L y W ⊆ W ∧
    diam q L y W ≤ mass y (marked (inner L W) (spine q L y W)) := by
  have b := (l.active _ h).1.1
  obtain ⟨i,j⟩ := far_mem q L y b
  rw [spine,dif_pos b,diam,dif_pos b]
  dsimp only
  refine ⟨⟨(far q L y b).1,mem_union_left _ (by simp [visits,seen])⟩,
    union_subset (stays l h i j (path_short ..)) (stays l h j i (path_short ..)),?_⟩
  apply mass_le l
  intro S k
  obtain ⟨m,v,r⟩ := mem_filter.mp k
  exact mem_filter.mpr ⟨m,v,mem_inter.mpr
    ⟨mem_union_left _ (mem_inter.mp r).1,(mem_inter.mp r).2⟩⟩

theorem tour_spec (l : Laminar U q L y) (h : W ∈ L) :
    onSet W q (tour q L y W) ∧ circ (liftNat (tour q L y W)) ∧
    Joins (spine q L y W) (tour q L y W) ∧
    fare y (tour q L y W) ≤ 2 * (diam q L y W:ℝ) := by
  have b := (l.active _ h).1.1
  let s := (far q L y b).1
  let t := (far q L y b).2
  obtain ⟨i,j⟩ := far_mem q L y b
  rw [tour,dif_pos b,spine,dif_pos b]
  dsimp only
  have a := (nice_link l h i j).add (nice_link l h j i)
  refine ⟨a.used,a.closed,?_,?_⟩
  · intro S m k
    by_cases n : s ∈ S
    · rw [← hits_complement a.closed]
      obtain ⟨v,d⟩ := m
      exact before_return q L (s:=s) (by simp [n]) ⟨v,mem_inter.mpr
        ⟨(mem_sdiff.mp d).1,mem_sdiff.mpr ⟨mem_univ v,(mem_sdiff.mp d).2⟩⟩⟩
    exact before_return q L n k
  have single (u v) (p : u ∈ W) (k : v ∈ W) :
      fare y (walk q L u v) ≤ (diam q L y W:ℝ) := by
    refine (le_add_of_nonneg_right ?_).trans (walk_cost l h p k)
    exact_mod_cast (show 0 ≤ depth L y W u from mass_nn l _)
  rw [fare_add,two_mul]
  exact add_le_add (single s t i j) (single t s j i)

end Multi.Nice
