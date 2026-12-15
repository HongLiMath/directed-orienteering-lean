import Labeled.Model
/-! First-order directions for lower and upper arc bounds. -/
open Finset
open scoped Classical
noncomputable section
namespace Multi.Lab
open PathTSP Exact Farkas

variable {E V : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {P : Lab V E} {x d : E → ℝ}

structure Tangent (P : Lab V E) (x d : E → ℝ) : Prop where
  balanced : P.even d
  inc : ∀ e, x e = (P.lo e:ℝ) → 0 ≤ d e
  dec : ∀ e, x e = (P.hi e:ℝ) → d e ≤ 0

theorem perturb (f : P.Feasible x) (p : P.Tangent x d) :
    ∃ t : ℝ, 0 < t ∧ P.Feasible (fun e => x e + t*d e) := by
  let a : E ⊕ E → ℝ := Sum.elim (fun e => x e - P.lo e) (fun e => P.hi e - x e)
  let b : E ⊕ E → ℝ := Sum.elim d (fun e => -d e)
  have k (i) : 0 ≤ a i := by
    cases i with
    | inl e => exact sub_nonneg.mpr (f.lo _)
    | inr e => exact sub_nonneg.mpr (f.hi _)
  have g (i) (j : a i = 0) : 0 ≤ b i := by
    cases i with
    | inl e => exact p.inc _ (sub_eq_zero.mp j)
    | inr e => exact neg_nonneg.mpr (p.dec _ (sub_eq_zero.mp j).symm)
  obtain ⟨t,u,r⟩ := radius a b k g
  refine ⟨t,u,?_,?_,f.balanced.plus (p.balanced.slope _)⟩
  · intro e
    have h : 0 ≤ x e - P.lo e + t*d e := r (.inl e)
    linarith
  intro e
  have h : 0 ≤ P.hi e - x e + t * (-d e) := r (.inr e)
  linarith

omit [DecidableEq E] in
theorem linear (c x d : E → ℝ) (t : ℝ) :
    cost c (fun e => x e + t*d e) = cost c x + t * cost c d := by
  simp only [cost,mul_add,sum_add_distrib,mul_sum]
  congr 1
  apply sum_congr rfl; intro i _; ring

theorem Matched.direction (h : P.Matched x) (p : P.Tangent x d) :
    0 ≤ cost (vector P.price) d := by
  obtain ⟨t,k,j⟩ := perturb h.minimum.valid p
  have g := h.minimum.le _ j
  rw [linear] at g
  by_contra! n
  linarith [mul_neg_of_pos_of_neg k n]

theorem Matched.rigid (h : P.Matched x) (p : P.Tangent x d)
    (q : P.Tangent x (fun e => -d e)) : ∀ i, d i = 0 := by
  have a := h.direction p
  have b := h.direction q
  simp only [cost,mul_neg,sum_neg_distrib] at b
  have e : cost (vector P.price) d = 0 := le_antisymm (neg_nonneg.mp b) a
  have en : cost (vector P.price) (fun i => -d i) = 0 := by
    simp [cost,mul_neg,sum_neg_distrib] at e ⊢
    exact e
  obtain ⟨t,i,k⟩ := perturb h.minimum.valid p
  obtain ⟨s,j,l⟩ := perturb h.minimum.valid q
  obtain ⟨w,f⟩ := h.first
  have m (n : ℕ) : ∀ u, w u = n → d u = 0 := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro u r
      have smaller (v) (m : w v < w u) := ih _ (m.trans_eq r) v rfl
      have g := f u _ k (by rw [linear,e,mul_zero,add_zero])
        (fun v m => by simp [smaller v m])
      have y := f u _ l (by rw [linear,en,mul_zero,add_zero])
        (fun v m => by simp [smaller v m])
      rcases lt_trichotomy (d u) 0 with h|h|h
      · linarith [mul_neg_of_pos_of_neg i h]
      · exact h
      linarith [mul_pos j h]
  exact fun u => m _ u rfl

end Multi.Lab
