import Labeled.Rows
open Finset
open scoped Classical
noncomputable section
namespace Multi.Lab
open PathTSP LP Exact
variable {E V : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {P : Lab V E} {x z : E → ℝ}

def restore (P : Lab V E) (z : E → ℝ) (e : E) : ℝ := (P.limit:ℝ) * z e
def shrink (P : Lab V E) (x : E → ℝ) (e : E) : ℝ := x e / P.limit

theorem pos (P : Lab V E) : 0 < (P.limit:ℝ) := by exact_mod_cast P.limit_pos

theorem left (P : Lab V E) (x : E → ℝ) : P.restore (P.shrink x) = x :=
  funext fun _ => mul_div_cancel₀ _ P.pos.ne'

theorem decode (h : Feas P.constraints z) : P.Feasible (P.restore z) := by
  have m := ((P.test z).mp h).2
  constructor
  · intro e
    have a := m (.inr (.inr (.inl e)))
    rw [rhs,eval_lo,Rat.cast_neg,neg_le_neg_iff,Rat.cast_div,div_le_iff₀ P.pos,mul_comm] at a
    exact a
  · intro e
    have a := m (.inr (.inr (.inr e)))
    rw [rhs,eval_hi,Rat.cast_div,le_div_iff₀ P.pos,mul_comm] at a
    exact a
  have k : P.even z := by
    intro v
    have a : P.flux z v ≤ ((0:ℚ):ℝ) := m (.inl v)
    have b := m (.inr (.inl v))
    rw [rhs,eval_rev,Rat.cast_zero,neg_nonpos] at b
    exact le_antisymm (by simpa using a) b
  exact k.slope _

theorem encode (p : P.Sane) (f : P.Feasible x) : Feas P.constraints (P.shrink x) := by
  have b : P.even (P.shrink x) := by
    simpa [shrink,div_eq_mul_inv,mul_comm] using f.balanced.slope (P.limit:ℝ)⁻¹
  rw [P.test]
  constructor
  · intro e
    refine ⟨div_nonneg (p.nonnegative f e) P.pos.le,
      (div_le_one P.pos).mpr ((f.hi e).trans ?_)⟩
    exact_mod_cast P.upper e
  intro i
  rcases i with v|v|e|e
  · change P.flux (P.shrink x) v ≤ ((0:ℚ):ℝ)
    rw [b v,Rat.cast_zero]
  · rw [rhs,eval_rev,b v,Rat.cast_zero,neg_zero]
  · rw [rhs,eval_lo,Rat.cast_neg,neg_le_neg_iff,Rat.cast_div]
    exact div_le_div_of_nonneg_right (f.lo e) P.pos.le
  rw [rhs,eval_hi,Rat.cast_div]
  exact div_le_div_of_nonneg_right (f.hi e) P.pos.le

omit [Fintype V] [DecidableEq V] [DecidableEq E] in
theorem restores (P : Lab V E) (z : E → ℝ) :
    PathTSP.cost (vector P.price) (P.restore z) =
      P.limit * PathTSP.cost (vector P.price) z := by
  simp only [PathTSP.cost,restore,mul_sum]
  apply sum_congr rfl;intro e _;ring

theorem recover (p : P.Sane) (h : Opt.LexMin (Feas P.constraints) (vector P.price) z) :
    P.Matched (P.restore z) := by
  have f := decode h.minimum.valid
  have k (x) : PathTSP.cost (vector P.price) x =
      P.limit * PathTSP.cost (vector P.price) (P.shrink x) := by rw [← restores,left]
  refine ⟨⟨f,?_⟩,?_⟩
  · intro y m
    rw [P.restores,k y]
    exact mul_le_mul_of_nonneg_left (h.minimum.le _ (encode p m)) P.pos.le
  obtain ⟨r,b⟩ := h.first
  refine ⟨r,?_⟩
  intro i y m a u
  rw [k y,P.restores] at a
  have g := b i _ (encode p m) (mul_left_cancel₀ P.pos.ne' a)
    (fun j d => by rw [shrink,u j d,restore,mul_div_cancel_left₀ _ P.pos.ne'])
  rw [shrink,le_div_iff₀ P.pos,mul_comm] at g
  exact g

theorem solve_ok (p : P.Sane) (a : ∃ x, P.Feasible x) : P.Matched (vector P.solve) := by
  have j := ideal_ok P.constraints (vector P.price)
  rw [← P.program_spec.1] at j
  have e : vector P.solve = P.restore (vector P.raw) := by
    funext i
    simp [vector,solve,restore]
  rw [e,raw]
  cases k : P.program.1 with
  | none =>
    rw [k] at j
    obtain ⟨x,b⟩ := a
    exact False.elim (j ⟨P.shrink x,encode p b⟩)
  | some y =>
    rw [k] at j
    exact recover p (show Opt.LexMin _ _ (vector y) from j)

end Multi.Lab
