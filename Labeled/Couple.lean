import Labeled.Zones
/-! The two endpoints of a boundary arc can be diverted independently.
A zero denominator implies that both marginals vanish. -/
open Finset
open scoped Classical
noncomputable section
namespace Multi
open PathTSP.Exact
variable {V E J : Type} [Fintype V] [Fintype E] [Fintype J]
  [DecidableEq V] [DecidableEq E] [DecidableEq J]

namespace Track
variable {T : Track V E} {S : Finset V} {Z : J → Finset V}

abbrev ChoiceEdge (V E J : Type) := E × Edge (V ⊕ J)

def couple (T : Track V E) (Z : J → Finset V) (v w : V) (a b : V ⊕ J) :=
  T.share Z v w a * T.share Z w v b / T.common Z v w

def divert (T : Track V E) (Z : J → Finset V) : Track (V ⊕ J) (ChoiceEdge V E J) where
  ends := Prod.snd
  mass := fun x => T.mass x.1 *
    T.couple Z (T.ends x.1).1 (T.ends x.1).2 x.2.1 x.2.2
  fee := fun x => T.fee x.1

namespace Zones
variable (h : T.Zones Z)
include h

theorem common_nn (v w) : 0 ≤ T.common Z v w := by
  rw [← share_total]
  exact sum_nonneg fun n _ => h.share_nn v w n

theorem couple_nn (v w a b) : 0 ≤ T.couple Z v w a b :=
  div_nonneg (mul_nonneg (h.share_nn _ _ _) (h.share_nn _ _ _)) (h.common_nn _ _)

theorem couple_row (v w a) : ∑ b, T.couple Z v w a b = T.share Z v w a := by
  unfold couple
  rw [← sum_div,← mul_sum,share_total,T.common_sym Z w v]
  by_cases n : T.common Z v w = 0
  · have q : T.share Z v w a ≤ T.common Z v w := by
      rw [← share_total]
      exact single_le_sum (f:=T.share Z v w) (fun b _ => h.share_nn v w b) (mem_univ a)
    rw [le_antisymm (q.trans_eq n) (h.share_nn _ _ _),zero_mul,zero_div]
  exact mul_div_cancel_right₀ _ n

theorem couple_col (v w b) : ∑ a, T.couple Z v w a b = T.share Z w v b := by
  rw [← h.couple_row w v b]
  exact sum_congr rfl fun a _ => by rw [couple,couple,mul_comm,T.common_sym Z v w]

theorem couple_total (v w) :
    ∑ z : Edge (V ⊕ J), T.couple Z v w z.1 z.2 = T.common Z v w := by
  rw [Fintype.sum_prod_type]
  simp only [h.couple_row,T.share_total]

theorem cost_bound : (T.divert Z).total ≤ T.total := by
  unfold total
  rw [Fintype.sum_prod_type]
  apply sum_le_sum
  intro e _
  simp only [divert,← mul_sum,h.couple_total]
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (h.nn e)
    (h.common_le _ _)) (h.nonneg e)

theorem divert_nn (e : ChoiceEdge V E J) : 0 ≤ (T.divert Z).mass e :=
  mul_nonneg (h.nn _) (h.couple_nn _ _ _ _)

theorem margins {e : ChoiceEdge V E J} (p : 0 < (T.divert Z).mass e) :
    0 < T.mass e.1 ∧ 0 < T.share Z (T.ends e.1).1 (T.ends e.1).2 e.2.1 ∧
    0 < T.share Z (T.ends e.1).2 (T.ends e.1).1 e.2.2 := by
  simp only [divert,couple] at p
  refine ⟨(h.nn _).lt_of_ne ?_,(h.share_nn _ _ _).lt_of_ne ?_,(h.share_nn _ _ _).lt_of_ne ?_⟩
    <;> intro b <;> rw [← b] at p <;> simp at p

end Zones

theorem share_left {v w u : V} (p : 0 < T.share Z v w (.inl u)) : v = u := by
  by_contra n
  simp [share,n] at p

theorem share_right {v w : V} {j : J} (p : 0 < T.share Z v w (.inr j)) :
    v ∈ Z j ∧ w ∉ Z j := by
  by_contra n
  rw [share,if_neg n] at p
  exact lt_irrefl _ p

end Track
end Multi
