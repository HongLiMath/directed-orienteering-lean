import Rounding.Fare

open Finset
open scoped Classical
noncomputable section
namespace Multi
variable {V I : Type} [Fintype V] [DecidableEq V]
  {q : Edge V → ℚ} {W T : Finset V} {z r : Copies V}

structure Network (q : Edge V → ℚ) (W : Finset V) (z : Copies V) : Prop where
  used : onSet W q z
  balanced : circ (liftNat z)

theorem Network.zero (q : Edge V → ℚ) (W : Finset V) : Network q W 0 :=
  ⟨by simp [onSet],fun v => net_zero v⟩

theorem Network.add (a : Network q W z) (b : Network q W r) : Network q W (z+r) := by
  refine ⟨a.used.add b.used,fun v => ?_⟩
  change net (z+r) v = 0
  rw [net_add,show net z v = 0 from a.balanced v,show net r v = 0 from b.balanced v,add_zero]

theorem Network.larger (a : Network q W z) (s : W ⊆ T) : Network q T z :=
  ⟨fun e k => ⟨s (a.used e k).1,s (a.used e k).2.1,(a.used e k).2.2⟩,a.balanced⟩

theorem Network.sum {F : Finset I} {f : I → Copies V} (h : ∀ i ∈ F, Network q W (f i)) :
    Network q W (∑ i ∈ F, f i) := by
  induction F using Finset.induction_on with
  | empty => simpa using Network.zero q W
  | @insert i F e ih =>
    rw [sum_insert e]
    exact (h i (mem_insert_self _ _)).add (ih (fun j m => h j (mem_insert_of_mem m)))

theorem fare_sum (y : Finset V → ℚ) (F : Finset I) (f : I → Copies V) :
    fare y (∑ i ∈ F, f i) = ∑ i ∈ F, fare y (f i) := by
  induction F using Finset.induction_on with
  | empty => simp
  | @insert i F e ih => rw [sum_insert e,sum_insert e,fare_add,ih]

omit [DecidableEq V] in
theorem hits_sum (T : Finset V) (F : Finset I) (f : I → Copies V) :
    hits (∑ i ∈ F, f i) T = ∑ i ∈ F, hits (f i) T := by
  induction F using Finset.induction_on with
  | empty => simp
  | @insert i F e ih => rw [sum_insert e,sum_insert e,hits_add,ih]

theorem hits_part {F : Finset I} (f : I → Copies V) {i : I} (h : i ∈ F) (T : Finset V) :
    hits (f i) T ≤ hits (∑ j ∈ F, f j) T := by
  rw [hits_sum]
  exact single_le_sum (fun j _ => hits_nn (f j) T) h

end Multi
