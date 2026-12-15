import Rounding.Core
/-! Polynomially bounded restarts. We keep the pure increment term
of the binomial lower bound, so zero initial slacks need no separate case. -/
open Finset
open scoped Classical
noncomputable section
namespace Multi.Progress
variable {I : Type} {a b m t : ℚ}

theorem lower (ha : 0 ≤ a) (hb : 0 ≤ b) (n : ℕ) :
    a ^ (n+2) + ((n:ℚ)+2) * a ^ (n+1) * b + b ^ (n+2) ≤ (a+b) ^ (n+2) := by
  induction n with
  | zero => norm_num; exact le_of_eq (by ring)
  | succ n ih =>
    have k : 0 ≤ ((n:ℚ)+2) * a ^ (n+1) * b := by positivity
    have j : a^(n+2) + b^(n+2) ≤ (a+b)^(n+2) := by linarith
    have u := mul_le_mul_of_nonneg_right ih ha
    have v := mul_le_mul_of_nonneg_right j hb
    have w := mul_nonneg (pow_nonneg hb (n+2)) ha
    simp only [pow_succ,Nat.cast_succ] at u v w ⊢
    linarith only [u,v,w]

theorem gain (F : Finset I) (s : I → ℚ)
    (hm : 0 ≤ m) (ha : 0 ≤ a) (p : ∀ i ∈ F, 0 ≤ s i ∧ s i ≤ a)
    (g : a + (m + ∑ i ∈ F, s i) / 50 < t) :
    a^50 + (∑ i ∈ F, (s i)^50) + (m/50)^50 < t^50 := by
  let b := (m + ∑ i ∈ F, s i)/50
  have z : 0 ≤ ∑ i ∈ F, s i := sum_nonneg fun i h => (p i h).1
  have r : m / 50 ≤ b := by unfold b; linarith
  have d : 0 ≤ b := (by positivity : (0:ℚ) ≤ m / 50).trans r
  have e : (∑ i ∈ F, (s i)^50) ≤ 50 * a^49 * b := by
    have w : (∑ i ∈ F, (s i)^50) ≤ a^49 * ∑ i ∈ F, s i := by
      rw [mul_sum]
      apply sum_le_sum
      intro i k
      rw [pow_succ]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (p i k).1 (p i k).2 _) (p i k).1
    refine w.trans ?_
    have y : (∑ i ∈ F, s i) ≤ 50*b := by unfold b;linarith
    calc
      _ ≤ a^49 * (50*b) := mul_le_mul_of_nonneg_left y (by positivity)
      _ = _ := by ring
  have j : (m/50)^50 ≤ b^50 := pow_le_pow_left₀ (by positivity) r _
  have k : a^50 + 50 * a^49 * b + b^50 ≤ (a+b)^50 := by
    simpa only [Nat.cast_ofNat,show (48:ℚ)+2 = 50 from by norm_num] using lower ha d 48
  exact lt_of_le_of_lt ((add_le_add (add_le_add le_rfl e) j).trans k)
    (pow_lt_pow_left₀ g (add_nonneg ha d) (by decide))

end Multi.Progress
