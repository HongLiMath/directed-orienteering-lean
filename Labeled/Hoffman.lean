import Labeled.Duality
/-! Feasibility from all cut inequalities, proved by charging reverse arcs. -/
open Finset
open scoped Classical
noncomputable section
namespace Multi.Lab
open PathTSP Exact Farkas

variable {E V : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {P : Lab V E} {x d : E → ℝ}

def aux (P : Lab V E) : Lab V (E ⊕ E) where
  atEdge := Sum.elim P.atEdge fun e => (P.atEdge e).swap
  lo := Sum.elim P.lo fun _ => 0
  hi := Sum.elim P.hi P.lo
  price := Sum.elim (fun _ => 0) fun _ => 1

omit [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] in
theorem Sane.aux (a : P.Sane) : P.aux.Sane := by
  constructor <;> rintro (e|e)
  · exact a.nn e
  · exact le_rfl
  · exact a.order e
  exact a.nn e

omit [Fintype V] [DecidableEq E] in
theorem aux_bal (z : E ⊕ E → ℝ) :
    P.aux.even z ↔ P.even (fun e => z (.inl e) - z (.inr e)) := by
  unfold even flux
  have flip (v : V) (e : E) : P.aux.incidence v (.inr e) = -P.incidence v e := by
    simp [incidence,sign,aux]
  have same (v : V) (e : E) : P.aux.incidence v (.inl e) = P.incidence v e := rfl
  simp only [Fintype.sum_sum_type,flip,same,Int.cast_neg,neg_mul,sum_neg_distrib,
    mul_add,mul_neg,sum_add_distrib,sub_eq_add_neg]

theorem Sane.aux_feas (a : P.Sane) : ∃ z, P.aux.Feasible z := by
  refine ⟨Sum.elim (vector P.lo) (vector P.lo),?_,?_,?_⟩
  · rintro (e|e)
    · exact le_rfl
    change ((0:ℚ):ℝ) ≤ (P.lo e:ℝ)
    exact_mod_cast a.nn e
  · rintro (e|e)
    · exact Rat.cast_le.mpr (a.order e)
    exact le_rfl
  rw [aux_bal]
  intro v
  simp [flux]

omit [DecidableEq E] in
theorem cut_ok.rev (h : P.cut_ok) (S : Finset V) :
    P.outMass (vector P.lo) S ≤ P.inMass (vector P.hi) S := by
  have a (e : Edge V) : cross Sᶜ e ↔ cross S e.swap := by
    simp [cross,and_comm]
  simpa only [inMass,outMass,a,Prod.swap_swap] using h Sᶜ

theorem cut_ok.no_reverse (h : P.cut_ok) {z : E ⊕ E → ℝ}
    (f : P.aux.Feasible z) {p : V → ℝ} (g : P.aux.Potential z p) :
    ∀ i, z (.inr i) = 0 := by
  have m (e : E) : 0 ≤ z (.inr e) := by simpa [aux] using f.lo (.inr e)
  have t (e : E) (r : 0 < z (.inr e)) : 0 < diff p (P.atEdge e).swap := by
    have l := g.right (.inr e) (by simpa [aux] using r)
    simp only [aux,Sum.elim_inr,Rat.cast_one] at l
    exact zero_lt_one.trans_le l
  intro i
  by_contra n
  have j := lt_of_le_of_ne (m i) (Ne.symm n)
  let S := above p (p (P.atEdge i).2)
  have k : cross S (P.atEdge i).swap := enters (t i j)
  let y := fun e => z (.inl e) - z (.inr e)
  have b : P.even y := (aux_bal z).mp f.balanced
  have u : P.inMass (vector P.hi) S ≤ P.inMass y S := by
    apply sum_le_sum
    intro e _
    split
    · next c =>
      have v : z (.inr e) ≤ 0 := by
        by_contra! l
        exact (descend (e:=(P.atEdge e).swap) (by simpa using c)).not_ge (t _ l).le
      apply le_trans (b:=z (.inl e)) _ (by unfold y;linarith)
      by_contra! l
      have d := g.left (.inl e) l
      have o : diff p (P.atEdge e) ≤ 0 := by simpa [aux] using d
      exact (ascend c).not_ge o
    exact le_rfl
  have l : P.outMass y S < P.outMass (vector P.lo) S := by
    have w (e : E) (c : cross S (P.atEdge e).swap) : z (.inl e) ≤ vector P.lo e := by
      by_contra! r
      have d := g.right (.inl e) r
      have o : 0 ≤ diff p (P.atEdge e) := by simpa [aux] using d
      exact (descend c).not_ge o
    apply sum_lt_sum
    · intro e _
      split
      · next c => exact (sub_le_self _ (m e)).trans (w e c)
      exact le_rfl
    refine ⟨i,mem_univ i,?_⟩
    rw [if_pos k,if_pos k]
    exact (sub_lt_self _ j).trans_le (w i k)
  exact l.not_ge ((h.rev S).trans (u.trans_eq (b.cuts S)))

theorem hoffman (a : P.Sane) (h : P.cut_ok) : ∃ x, P.Feasible x := by
  obtain ⟨z,f⟩ := (show ∃ z, P.aux.Matched z from ⟨_,solve_ok a.aux a.aux_feas⟩)
  obtain ⟨p,g⟩ := f.dual
  have b := f.minimum.valid
  have k := h.no_reverse b g
  refine ⟨fun e => z (.inl e),fun e => b.lo (.inl e),fun e => b.hi (.inl e),?_⟩
  simpa [k] using (aux_bal z).mp b.balanced

end Multi.Lab
