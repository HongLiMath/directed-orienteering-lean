import Rounding.Passage
/-! Charges for a nice path, including the credit at its first vertex. -/
open Finset
open scoped Classical
noncomputable section
namespace Multi
open PathTSP.Exact Farkas

variable {V : Type} [Fintype V] [DecidableEq V]
  {U W S B : Finset V} {q : Edge V → ℚ} {y : Finset V → ℚ}
  {L : Finset (Finset V)} {s t : V} {z : Copies V}

def inner (L : Finset (Finset V)) (W : Finset V) := L.filter fun S => S ⊂ W
def marked (F : Finset (Finset V)) (B : Finset V) := F.filter fun S => (B ∩ S).Nonempty
def mass (y : Finset V → ℚ) (F : Finset (Finset V)) : ℚ := ∑ S ∈ F, y S
def depth (L : Finset (Finset V)) (y : Finset V → ℚ) (W : Finset V) (s : V) :=
  mass y ((inner L W).filter fun S => s ∈ S)
def fare (y : Finset V → ℚ) (z : Copies V) := load z (toll (vector y))

theorem mass_nn (l : Laminar U q L y) (F : Finset (Finset V)) : 0 ≤ mass y F :=
  sum_nonneg fun i _ => l.nn i

theorem mass_le (l : Laminar U q L y) {F G : Finset (Finset V)} (a : F ⊆ G) :
    mass y F ≤ mass y G := sum_le_sum_of_subset_of_nonneg a (fun i _ _ => l.nn i)

theorem mass_eq (l : Laminar U q L y) : (mass y L:ℝ) = ∑ S, vector y S := by
  unfold mass
  push_cast
  apply sum_subset (subset_univ L)
  intro S _ a
  exact_mod_cast le_antisymm (not_lt.mp (mt (l.lists S).mpr a)) (l.nn S)

theorem fare_eq (l : Laminar U q L y) (z : Copies V) :
    fare y z = ∑ S ∈ L, (y S:ℝ) * hits z S := by
  unfold fare load hits
  simp only [mix,toll,← cap_eq,sum_mul,mul_sum,mul_assoc]
  rw [sum_comm]
  symm
  apply sum_subset (subset_univ L)
  intro S _ a
  have e := le_antisymm (not_lt.mp (mt (l.lists S).mpr a)) (l.nn S)
  simp [e]

omit [DecidableEq V] in
@[simp] theorem fare_add (y : Finset V → ℚ) (z r : Copies V) :
    fare y (z+r) = fare y z + fare y r := load_add ..
omit [DecidableEq V] in
@[simp] theorem fare_zero (y : Finset V → ℚ) : fare y 0 = 0 := load_zero ..

theorem enters_smaller (l : Laminar U q L y) (h : W ∈ L) (i : s ∈ W) (j : t ∈ W)
    (a : S ∈ L) (b : cross S (s,t)) : S ⊂ W := by
  have v : ¬W ⊆ S := fun f => b.1 (f i)
  exact ⟨(l.nested _ a _ h ⟨t,mem_inter.mpr ⟨b.2,j⟩⟩).resolve_right v,v⟩

theorem fare_inside (l : Laminar U q L y) (h : W ∈ L) (a : onSet W q z) :
    fare y z = ∑ S ∈ inner L W, (y S:ℝ) * hits z S := by
  rw [fare_eq l]
  symm
  apply sum_subset (filter_subset _ _)
  intro S i k
  apply mul_eq_zero_of_right
  apply sum_eq_zero
  intro e m
  have u : z e = 0 := by
    by_contra n
    obtain ⟨b,c,_⟩ := a e n
    exact k (mem_filter.mpr ⟨i,enters_smaller l h b c i (mem_filter.mp m).2⟩)
  simp [liftNat,u]

namespace Nice
def score (q : Edge V → ℚ) (L : Finset (Finset V)) (y : Finset V → ℚ)
    (W : Finset V) (e : Edge V) := mass y (marked (inner L W) (visits q L e.1 e.2))

theorem score_eq (l : Laminar U q L y) (h : W ∈ L) (i : s ∈ W) (j : t ∈ W) :
    fare y (walk q L s t) + (depth L y W s:ℝ) = (score q L y W (s,t):ℝ) := by
  rw [fare_inside l h (nice_link l h i j).used]
  simp only [score,marked,depth,mass,sum_filter]
  push_cast
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro S m
  have a := steps_count l (mem_filter.mp m).1 (path_short q L s t)
  have r := congrArg (fun c => (y S:ℝ)*c) a
  simpa [visits,walk,mul_add,mul_ite,apply_ite Rat.cast] using r

end Nice
end Multi
