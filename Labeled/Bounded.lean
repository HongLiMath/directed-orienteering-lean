import Labeled.Duality
open Finset
open scoped Classical
noncomputable section
namespace Multi.Lab
open PathTSP Exact Farkas

variable {E V : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {P : Lab V E} {x d : E → ℝ}

/-- For nonnegative prices a lexicographic minimum has no nonzero
nonpositive feasible direction. -/
theorem Matched.no_drop (h : P.Matched x) (c : ∀ e, 0 ≤ P.price e)
    (a : P.Tangent x d) (n : ∀ e, d e ≤ 0) : ∀ e, d e = 0 := by
  obtain ⟨t,r,m⟩ := perturb h.minimum.valid a
  have z : cost (vector P.price) d = 0 := by
    refine le_antisymm (sum_nonpos fun i _ => mul_nonpos_of_nonneg_of_nonpos ?_ (n i))
      (h.direction a)
    exact (show (0:ℝ) ≤ P.price i by exact_mod_cast c i)
  have e := linear (vector P.price) x d t
  rw [z,mul_zero,add_zero] at e
  obtain ⟨w,g⟩ := h.first
  have k (j : ℕ) : ∀ i, w i = j → d i = 0 := by
    induction j using Nat.strong_induction_on with
    | h j ih =>
      intro i y
      have l := g i _ m e (fun v b => by simp [ih _ (b.trans_eq y) v rfl])
      exact le_antisymm (n i) (by
        by_contra! o
        linarith [mul_neg_of_pos_of_neg r o])
  exact fun i => k _ i rfl

theorem Matched.rises (h : P.Matched x) (c : ∀ e, 0 ≤ P.price e) :
    ∃ p : V → ℝ, ∀ e, (P.lo e:ℝ) < x e → 0 < diff p (P.atEdge e) := by
  obtain ⟨p,g⟩ := P.prices (fun e => x e = (P.lo e:ℝ)) (fun _ => True) (fun _ => 1)
    (by
      intro d a b u
      have n := fun i => u i trivial
      have z := h.no_drop c ⟨a,b,fun i _ => n i⟩ n
      simp [mix,z])
  exact ⟨p,fun i l => zero_lt_one.trans_le ((g i).2 l.ne')⟩

/-- A bound on the number of copies that does not depend on upper
capacities. Only the sum of the lower requirements matters. -/
theorem Matched.cap (h : P.Matched x) (a : P.Sane) (c : ∀ e, 0 ≤ P.price e) (i : E) :
    x i ≤ ∑ e, (P.lo e:ℝ) := by
  have f := h.minimum.valid
  have k (e) : (0:ℝ) ≤ P.lo e := by exact_mod_cast a.nn e
  rcases (f.lo i).eq_or_lt with r|r
  · rw [← r]
    exact single_le_sum (f:=fun e => (P.lo e:ℝ)) (fun e _ => k e) (mem_univ _)
  obtain ⟨p,g⟩ := h.rises c
  let S := above p (p (P.atEdge i).1)
  have j : cross S (P.atEdge i) := enters (g i r)
  apply le_trans (b:=P.inMass x S)
  · unfold inMass
    apply le_trans (b:=if cross S (P.atEdge i) then x i else 0)
    · rw [if_pos j]
    apply single_le_sum (f:=fun e => if cross S (P.atEdge e) then x e else 0) _ (mem_univ i)
    intro e _
    dsimp only
    split
    · exact a.nonnegative f _
    exact le_rfl
  rw [f.balanced.cuts,outMass]
  apply sum_le_sum
  intro e _
  split
  · next q => exact le_of_not_gt fun l => (descend q).not_ge (g e l).le
  exact k e

end Multi.Lab
