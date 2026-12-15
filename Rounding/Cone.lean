import Rounding.Farkas
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Field

open Finset
open scoped Classical
noncomputable section
namespace Multi.Farkas
variable {K I : Type} [Fintype K] [Fintype I]

/-- A functional nonnegative on every feasible first-order direction
is a nonnegative combination of the row normals. -/
theorem cone (A : K → I → ℝ) (c : I → ℝ)
    (h : ∀ x : I → ℝ, (∀ k, mix (A k) x ≥ 0) → 0 ≤ mix c x) :
    ∃ q' : K → ℝ, (∀ k, 0 ≤ q' k) ∧ ∀ i, c i = ∑ k, q' k * A k i := by
  let B : I → Option K → ℝ := fun i k => k.elim (-c i) fun j => A j i
  let b : Option K → ℝ := fun k => k.elim 1 fun _ => 0
  have no : ¬Safe univ B b := by
    intro s
    obtain ⟨x,v⟩ := alternative univ B b s
    have g (k) : mix (A k) x ≥ 0 := v (some k)
    have t : 1 ≤ -mix c x := by
      simpa [B,b,mix,neg_mul,sum_neg_distrib] using v none
    linarith [h x g]
  unfold Safe at no
  push_neg at no
  obtain ⟨q,p,u,m⟩ := no
  have t : 0 < q none := by simpa [mix,b,Fintype.sum_option] using m
  refine ⟨fun k => q (some k) / q none,fun k => div_nonneg (p _) t.le,fun i => ?_⟩
  have z := u i (mem_univ _)
  simp [mix,B,Fintype.sum_option] at z
  simp only [div_mul_eq_mul_div,← sum_div]
  rw [eq_div_iff t.ne']
  linarith

theorem radius {K : Type} [Fintype K] (f g : K → ℝ)
    (p : ∀ k, 0 ≤ f k) (z : ∀ k, f k = 0 → 0 ≤ g k) :
    ∃ t : ℝ, 0 < t ∧ ∀ k, 0 ≤ f k + t * g k := by
  let S := univ.filter fun k => g k < 0
  by_cases e : S.Nonempty
  · obtain ⟨j,m,b⟩ := exists_min_image S (fun k => f k / -g k) e
    have n : g j < 0 := (mem_filter.mp m).2
    have r : 0 < f j := (p j).lt_of_ne fun a => n.not_ge (z j a.symm)
    have w := div_pos r (neg_pos.mpr n)
    refine ⟨_,w,fun k => ?_⟩
    rcases lt_or_ge (g k) 0 with l|l
    · have a := (le_div_iff₀ (neg_pos.mpr l)).mp (b k (mem_filter.mpr ⟨mem_univ _,l⟩))
      linarith
    exact add_nonneg (p k) (mul_nonneg w.le l)
  exact ⟨1,one_pos,fun k => add_nonneg (p k) (mul_nonneg zero_le_one
    (le_of_not_gt fun t => e ⟨k,mem_filter.mpr ⟨mem_univ _,t⟩⟩))⟩

end Multi.Farkas
