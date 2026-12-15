import Labeled.Duality
open Finset
open scoped Classical
noncomputable section
namespace Multi.Lab
open PathTSP Exact Farkas

variable {E V : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {P : Lab V E} {x d : E → ℝ}

/-- Integral bounds, allowing zero-width intervals. -/
structure Whole (P : Lab V E) : Prop where
  bottom : ∀ i, ∃ n : ℕ, P.lo i = (n:ℚ)
  top : ∀ i, ∃ n : ℕ, P.hi i = (n:ℚ)

omit [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] in
theorem Whole.pinned (w : P.Whole) (e : E) (h : ¬ P.Free x e) :
    ∃ n : ℕ, x e = (n:ℝ) := by
  by_cases l : x e = (P.lo e:ℝ)
  · obtain ⟨n,q⟩ := w.bottom e
    exact ⟨n,by rw [l,q,Rat.cast_natCast]⟩
  have m : x e = (P.hi e:ℝ) := Classical.byContradiction fun k => h ⟨l,k⟩
  obtain ⟨n,q⟩ := w.top e
  exact ⟨n,by rw [m,q,Rat.cast_natCast]⟩

omit [DecidableEq E] in
theorem natSum (f : E → ℝ) (g : ∀ e, ∃ n : ℕ, f e = (n:ℝ)) :
    ∃ m : ℕ, ∑ e, f e = (m:ℝ) := by
  choose a b using g
  exact ⟨∑ e, a e,by simp [b]⟩

theorem Matched.integral (h : P.Matched x) (a : P.Sane) (w : P.Whole) (i : E) :
    ∃ n : ℕ, x i = (n:ℝ) := by
  by_cases f : P.Free x i
  swap
  · exact w.pinned i f
  obtain ⟨p,b⟩ := h.separate i
  let S := above p (p (P.atEdge i).1)
  have r : cross S (P.atEdge i) := enters (p:=p) (by rw [b i f,if_pos rfl];norm_num)
  obtain ⟨m,g⟩ := natSum (fun e =>
      if cross S (P.atEdge e) ∧ e ≠ i then x e else 0) (by
    intro e
    dsimp only
    split
    · next k =>
      apply w.pinned
      intro u
      have c := ascend k.1
      rw [b e u,if_neg k.2] at c
      exact lt_irrefl _ c
    exact ⟨0,by simp⟩)
  obtain ⟨n,j⟩ := natSum (fun e =>
      if cross S (P.atEdge e).swap then x e else 0) (by
    intro e
    dsimp only
    split
    · next k =>
      apply w.pinned
      intro u
      have c := descend k
      rw [b e u] at c
      split at c <;> norm_num at c
    exact ⟨0,by simp⟩)
  have t : x i + (m:ℝ) = (n:ℝ) := by
    rw [← g,← j]
    change _ = P.outMass x S
    rw [← h.minimum.valid.balanced.cuts,inMass]
    have one : x i = ∑ e, if e=i then x e else 0 := by simp
    rw [one]
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro e _
    by_cases q : e=i
    · simp [q,r]
    simp [q]
  have pos := a.nonnegative h.minimum.valid i
  have mn : m ≤ n := by exact_mod_cast (show (m:ℝ) ≤ n by linarith)
  exact ⟨n-m,by rw [Nat.cast_sub mn];linarith⟩

def natural (P : Lab V E) (i : E) := ⌊P.solve i⌋₊

theorem natural_exact (h : P.Matched (vector P.solve)) (a : P.Sane) (w : P.Whole) :
    (fun i => (P.natural i:ℝ)) = vector P.solve := by
  funext i
  obtain ⟨n,b⟩ := h.integral a w i
  have t : P.solve i = (n:ℚ) := by exact_mod_cast (show (P.solve i:ℝ) = n from b)
  rw [natural,t,Nat.floor_natCast,b]

end Multi.Lab
