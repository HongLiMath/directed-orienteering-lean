import Labeled.RoundFlow
/-! Disjoint zones in a rational circulation. -/
open Finset
open scoped Classical
noncomputable section
namespace Multi
open PathTSP.Exact
variable {V E J : Type} [Fintype V] [Fintype E] [Fintype J]
  [DecidableEq V] [DecidableEq E] [DecidableEq J]

namespace Track
variable {T : Track V E} {S : Finset V} {Z : J → Finset V}

def entry (T : Track V E) (S : Finset V) :=
  ∑ e, if cross S (T.ends e) then T.mass e else 0
def exit (T : Track V E) (S : Finset V) :=
  ∑ e, if cross S (T.ends e).swap then T.mass e else 0
def amount (T : Track V E) (Z : J → Finset V) (j : J) :=
  (1/2:ℚ) / T.entry (Z j)

theorem OK.cut (a : T.OK) (S : Finset V) : T.entry S = T.exit S := by
  have r := a.bal.price (fun v => if v ∈ S then 1 else 0)
  rw [← sub_eq_zero,← sum_sub_distrib] at r
  rw [← sub_eq_zero,entry,exit,← sum_sub_distrib]
  refine Eq.trans ?_ r
  apply sum_congr rfl
  intro e _
  by_cases i : (T.ends e).1 ∈ S <;> by_cases j : (T.ends e).2 ∈ S <;>
    simp [cross,i,j]

structure Zones (T : Track V E) (Z : J → Finset V) : Prop extends T.OK where
  sep : ∀ i j v, v ∈ Z i → v ∈ Z j → i = j
  big : ∀ j, 1/2 ≤ T.entry (Z j)

def displaced (T : Track V E) (Z : J → Finset V) (v : V) :=
  ∑ j, if v ∈ Z j then T.amount Z j else 0

def share (T : Track V E) (Z : J → Finset V) (v w : V) : V ⊕ J → ℚ
  | .inl u => if v = u then 1 - T.displaced Z v else 0
  | .inr j => if v ∈ Z j ∧ w ∉ Z j then T.amount Z j else 0

def common (T : Track V E) (Z : J → Finset V) (v w : V) :=
  1 - ∑ j, if v ∈ Z j ∧ w ∈ Z j then T.amount Z j else 0

namespace Zones
variable (a : T.Zones Z)
include a

theorem amount_bds (j) : 0 < T.amount Z j ∧ T.amount Z j ≤ 1 := by
  have p : 0 < T.entry (Z j) := lt_of_lt_of_le (by norm_num) (a.big j)
  exact ⟨div_pos (by norm_num) p,(div_le_one p).mpr (a.big _)⟩

theorem amount_eq (j) : T.amount Z j * T.entry (Z j) = 1/2 :=
  div_mul_cancel₀ _ (lt_of_lt_of_le (by norm_num : (0:ℚ) < 1/2) (a.big j)).ne'

theorem displaced_eq {v j} (k : v ∈ Z j) : T.displaced Z v = T.amount Z j := by
  rw [displaced,sum_eq_single_of_mem j (mem_univ j),if_pos k]
  intro i _ n
  exact if_neg fun h => n (a.sep i j v h k)

theorem displaced_bds (v : V) : 0 ≤ T.displaced Z v ∧ T.displaced Z v ≤ 1 := by
  by_cases b : ∃ j, v ∈ Z j
  · obtain ⟨j,k⟩ := b
    rw [a.displaced_eq k]
    exact ⟨(a.amount_bds _).1.le,(a.amount_bds _).2⟩
  push_neg at b
  simp [displaced,b]

theorem share_nn (v w n) : 0 ≤ T.share Z v w n := by
  rcases n with y|j <;> rw [share] <;> split
  · exact sub_nonneg.mpr (a.displaced_bds _).2
  · exact le_rfl
  · exact (a.amount_bds _).1.le
  exact le_rfl

theorem common_le (v w) : T.common Z v w ≤ 1 := by
  apply sub_le_self
  apply sum_nonneg
  intro j _
  split
  · exact (a.amount_bds _).1.le
  exact le_rfl

end Zones

theorem common_sym (T : Track V E) (Z : J → Finset V) (v w) :
    T.common Z v w = T.common Z w v := by
  simp only [common,and_comm]

theorem share_total (T : Track V E) (Z : J → Finset V) (v w) :
    ∑ n, T.share Z v w n = T.common Z v w := by
  rw [Fintype.sum_sum_type]
  simp only [share,sum_ite_eq,mem_univ,if_true,displaced,common]
  have t (x y z : ℚ) : x-y+z = x-(y-z) := by ring
  rw [t,← sum_sub_distrib]
  congr 1
  apply sum_congr rfl
  intro j _
  by_cases i : v ∈ Z j <;> by_cases k : w ∈ Z j <;> simp [i,k]

end Track
end Multi
