import Mathlib.Data.Real.Archimedean
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Finite alternatives by elimination, used only for existence of certificates. -/
open Finset
open scoped Classical
noncomputable section
namespace Multi.Farkas
variable {I K J : Type}

abbrev Pairs (K : Type) := K ⊕ K × K
def test (a : K → ℝ) : Pairs K → K → ℝ
  | .inl j => fun i => if a j = 0 ∧ j = i then 1 else 0
  | .inr (j,k) => fun i =>
    if 0 < a j ∧ a k < 0 then
      (if j = i then -a k else 0) + (if k = i then a j else 0)
    else 0

theorem test_nn (a : K → ℝ) (z : Pairs K) (i : K) : 0 ≤ test a z i := by
  rcases z with j|⟨j,k⟩
  · simp only [test]; split <;> simp
  simp only [test]
  split
  · rename_i h
    exact add_nonneg (by split; exact neg_nonneg.mpr h.2.le;exact le_rfl)
      (by split; exact h.1.le; exact le_rfl)
  exact le_rfl

variable [Fintype K]
def mix (q x : K → ℝ) := ∑ k, q k * x k

theorem single (a x : K → ℝ) (j : K) (e : a j = 0) :
    mix (test a (.inl j)) x = x j := by simp [mix,test,e,ite_mul]

theorem pair (a x : K → ℝ) (j k : K) (p : 0 < a j) (t : a k < 0) :
    mix (test a (.inr (j,k))) x = -a k * x j + a j * x k := by
  simp [mix,test,p,t,add_mul,sum_add_distrib,ite_mul]

theorem cancels (a : K → ℝ) (z : Pairs K) : mix (test a z) a = 0 := by
  rcases z with j|⟨j,k⟩
  · by_cases e : a j = 0
    · rw [single _ _ _ e,e]
    simp [mix,test,e]
  by_cases b : 0 < a j ∧ a k < 0
  · rw [pair a a j k b.1 b.2]
    ring
  simp [mix,test,b]

theorem scalar (a b : K → ℝ) (h : ∀ z, mix (test a z) b ≤ 0) :
    ∃ t : ℝ, ∀ k, b k ≤ a k * t := by
  let P := univ.filter fun k => 0 < a k
  let N := univ.filter fun k => a k < 0
  let f := fun k => b k / a k
  have mid : ∃ t : ℝ, (∀ j ∈ P, f j ≤ t) ∧ ∀ k ∈ N, t ≤ f k := by
    by_cases e : P.Nonempty
    · obtain ⟨j,u,g⟩ := exists_max_image P f e
      have p : 0 < a j := (mem_filter.mp u).2
      refine ⟨f j,g,fun k v => ?_⟩
      have t : a k < 0 := (mem_filter.mp v).2
      have z := h (.inr (j,k))
      rw [pair a b j k p t] at z
      unfold f
      rw [le_div_iff_of_neg t,div_mul_eq_mul_div,le_div_iff₀ p]
      linarith
    by_cases u : N.Nonempty
    · obtain ⟨k,_,g⟩ := exists_min_image N f u
      exact ⟨_,fun j v => (e ⟨j,v⟩).elim,g⟩
    exact ⟨0,fun j v => (e ⟨j,v⟩).elim,fun k w => (u ⟨k,w⟩).elim⟩
  obtain ⟨t,l,r⟩ := mid
  refine ⟨t,fun k => ?_⟩
  rw [mul_comm]
  rcases lt_trichotomy 0 (a k) with g|g|g
  · exact (div_le_iff₀ g).mp (l k (mem_filter.mpr ⟨mem_univ _,g⟩))
  · rw [← g,mul_zero,← single a b k g.symm]
    exact h _
  exact (le_div_iff_of_neg g).mp (r k (mem_filter.mpr ⟨mem_univ _,g⟩))

def compose [Fintype J] (r : J → K → ℝ) (u : J → ℝ) (k : K) := ∑ j, u j * r j k

theorem mix_compose [Fintype J] (r : J → K → ℝ) (u : J → ℝ) (x : K → ℝ) :
    mix (compose r u) x = mix u (fun j => mix (r j) x) := by
  simp only [mix,compose,sum_mul,mul_sum,mul_assoc]
  rw [sum_comm]

def Safe (S : Finset I) (A : I → K → ℝ) (b : K → ℝ) :=
  ∀ q : K → ℝ, (∀ k, 0 ≤ q k) → (∀ i ∈ S, mix q (A i) = 0) → mix q b ≤ 0

theorem alternative (S : Finset I) (A : I → K → ℝ) (b : K → ℝ) (h : Safe S A b) :
    ∃ y : I → ℝ, ∀ k, b k ≤ ∑ i ∈ S, A i k * y i := by
  induction S using Finset.induction_on generalizing K with
  | empty =>
    refine ⟨0,fun k => ?_⟩
    have t := h (test 0 (.inl k)) (test_nn _ _) (by simp)
    rw [single (0 : K → ℝ) b k rfl] at t
    simpa using t
  | @insert j S hj ih =>
    let r := test (A j)
    let L := fun i l => mix (r l) (A i)
    let c := fun l => mix (r l) b
    have g : Safe S L c := by
      intro q p d
      rw [show mix q c = mix (compose r q) b from (mix_compose r q b).symm]
      apply h (compose r q) (fun k => sum_nonneg fun l _ => mul_nonneg (p l) (test_nn (A j) l k))
      intro i m
      rw [mix_compose]
      rcases mem_insert.mp m with k|k
      · rw [k]
        have v : (fun l => mix (r l) (A j)) = 0 := funext (cancels _)
        rw [v]
        simp [mix]
      exact d i k
    obtain ⟨y,w⟩ := ih L c g
    let b' := fun k => b k - ∑ i ∈ S, A i k * y i
    have f (l) : mix (r l) b' ≤ 0 := by
      have e : mix (r l) b' = c l - ∑ i ∈ S, L i l * y i := by
        simp only [mix,c,L,b',mul_sub,sum_sub_distrib,sum_mul,mul_sum,mul_assoc]
        rw [sum_comm (s:=univ) (t:=S)]
      rw [e]
      exact sub_nonpos.mpr (w l)
    obtain ⟨t,m⟩ := scalar (A j) b' f
    refine ⟨Function.update y j t,fun k => ?_⟩
    rw [sum_insert hj,Function.update_self]
    have e : ∑ i ∈ S, A i k * Function.update y j t i = ∑ i ∈ S, A i k*y i :=
      sum_congr rfl (fun i u => by rw [Function.update_of_ne (show i ≠ j from
        fun eq => hj (eq ▸ u))])
    rw [e]
    exact sub_le_iff_le_add.mp (m k)

end Multi.Farkas
