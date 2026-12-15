import Restore.Degree
open Finset
open scoped Classical
noncomputable section
namespace Multi
open PathTSP.Exact
variable {X I J : Type} [Fintype X] [DecidableEq X] [DecidableEq I]
  {C : Core X I} {q : Edge X → ℚ} {S T : Finset X} {s u v t : X}
  {z p r : Copies X} {e : Edge X}

namespace Core

theorem cost_unit (C : Core X I) (s t : X) : C.cost (unit s t) = C.tariff (s,t) := by
  rw [cost_tariff]
  by_cases n : s=t
  · simp [unit,n,tariff,cross]
  simp [unit,n,mul_ite]

theorem Sound.local_cost (h : C.Sound) (l : C.Local S) (b : onSet S C.flow z) :
    C.cost z = ∑ v ∈ S, C.weight v * (heads z v:ℚ) := by
  rw [cost_tariff]
  have d : ∑ v ∈ S, C.weight v * (heads z v:ℚ) =
      ∑ v, C.weight v * (heads z v:ℚ) := by
    apply sum_subset (subset_univ _)
    intro v _ k
    have a : heads z v = 0 := by
      apply sum_eq_zero
      intro e _
      split
      · next m =>
        by_contra g
        exact k (m ▸ (b e g).2.1)
      rfl
    rw [a,Nat.cast_zero,mul_zero]
  rw [d]
  simp only [heads,Track.number_cast]
  rw [atPoint_price]
  apply sum_congr rfl
  intro e _
  by_cases k : z e = 0
  · simp [k]
  obtain ⟨a,r,f⟩ := b e k
  have j : e.1 ≠ e.2 := by
    rcases e with ⟨x,y⟩
    change x ≠ y
    rintro rfl
    exact f.ne' (h.loopless x)
  rw [h.tariff_local l a r j]

theorem Sound.cost_bound (h : C.Sound) (l : C.Local S) (a : Link C.flow S s t z)
    (b : tails z t = 0) (k : ∀ v, tails z v ≤ 1) : C.cost z ≤ C.volume S := by
  rw [h.local_cost l a.used,volume]
  apply sum_le_sum
  intro v _
  exact mul_le_of_le_one_right (C.weight_nn h v) (by exact_mod_cast head_bound a b k v)

theorem Sound.cost_exact (h : C.Sound) (l : C.Local S) (a : Network C.flow S z)
    (k : ∀ v ∈ S, tails z v = 1) : C.cost z = C.volume S := by
  rw [h.local_cost l a.used,volume]
  apply sum_congr rfl
  intro v j
  rw [same_degree a.balanced,k v j,Nat.cast_one,mul_one]

end Core
end Multi
