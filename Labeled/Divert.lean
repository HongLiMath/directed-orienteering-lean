import Labeled.Couple
open Finset
open scoped Classical
noncomputable section
namespace Multi
open PathTSP.Exact
variable {V E J : Type} [Fintype V] [Fintype E] [Fintype J]
  [DecidableEq V] [DecidableEq E] [DecidableEq J]

namespace Track
variable {T : Track V E} {S : Finset V} {Z : J → Finset V}

namespace Zones
variable (h : T.Zones Z)
include h

theorem incoming (n : V ⊕ J) :
    (T.divert Z).through n =
      ∑ e, T.mass e * T.share Z (T.ends e).2 (T.ends e).1 n := by
  rw [through,inflow,atPoint,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro e _
  rw [Fintype.sum_prod_type]
  simp only [divert,sum_ite_eq',mem_univ,if_true,← mul_sum,h.couple_col]

theorem outgoing (n : V ⊕ J) :
    outflow (T.divert Z).ends (T.divert Z).mass n =
      ∑ e, T.mass e * T.share Z (T.ends e).1 (T.ends e).2 n := by
  rw [outflow,atPoint,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro e _
  rw [Fintype.sum_prod_type,sum_comm]
  simp only [divert,sum_ite_eq',mem_univ,if_true,← mul_sum,h.couple_row]

theorem regular (v : V) : (T.divert Z).through (.inl v) =
    (1 - T.displaced Z v) * T.through v := by
  rw [h.incoming,through,inflow,atPoint,mul_sum]
  apply sum_congr rfl
  intro e _
  by_cases b : (T.ends e).2 = v <;> simp [share,b,mul_comm]

theorem regular_out (v : V) : outflow (T.divert Z).ends (T.divert Z).mass (.inl v) =
    (1 - T.displaced Z v) * T.through v := by
  rw [h.outgoing,through,h.toOK.bal v,outflow,atPoint,mul_sum]
  apply sum_congr rfl
  intro e _
  by_cases b : (T.ends e).1 = v <;> simp [share,b,mul_comm]

theorem portal (j) : (T.divert Z).through (.inr j) = 1/2 := by
  rw [h.incoming,← h.amount_eq j,entry,mul_sum]
  apply sum_congr rfl
  intro e _
  simp [share,cross,mul_ite,and_comm,mul_comm]

theorem portal_out (j) : outflow (T.divert Z).ends (T.divert Z).mass (.inr j) = 1/2 := by
  rw [h.outgoing,← h.amount_eq j,h.toOK.cut,exit,mul_sum]
  apply sum_congr rfl
  intro e _
  simp [share,cross,mul_ite,and_comm,mul_comm]

theorem divert_ok : (T.divert Z).OK := by
  refine ⟨h.divert_nn,fun e => h.toOK.nonneg _,fun n => ?_⟩
  change (T.divert Z).through n = _
  cases n
  · rw [h.regular,h.regular_out]
  rw [h.portal,h.portal_out]

theorem rounded : (T.divert Z).Rounded := (T.divert Z).round_spec h.divert_ok

theorem portal_count (j) : (T.divert Z).counts (.inr j) = 1 :=
  h.rounded.forced _ (by rw [h.portal];norm_num)

theorem regular_bound (v) : (T.divert Z).through (.inl v) ≤ T.through v := by
  rw [h.regular]
  exact mul_le_of_le_one_left (h.toOK.through v) (sub_le_self _ (h.displaced_bds v).1)

theorem amount_bound (j v) (m : v ∈ Z j) (k : T.entry (Z j) = T.through v) :
    (T.divert Z).through (.inl v) = T.through v - 1/2 := by
  rw [h.regular,h.displaced_eq m,sub_mul,one_mul,← k,h.amount_eq]

theorem total : ∑ e : ChoiceEdge V E J, T.fee e.1 * ((T.divert Z).copies e:ℚ) ≤ 2*T.total :=
  h.rounded.cost.trans (mul_le_mul_of_nonneg_left h.cost_bound (by norm_num))

end Zones
end Track
end Multi
