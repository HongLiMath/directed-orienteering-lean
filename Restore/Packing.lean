import Restore.Peel
import Restore.ExtractCycle
open Finset
open scoped Classical
noncomputable section
namespace Multi
open PathTSP.Exact
variable {X I J : Type} [Fintype X] [DecidableEq X] [DecidableEq I]
  {C : Core X I} {q : Edge X → ℚ} {S T : Finset X} {s u v t : X}
  {z p r : Copies X} {e : Edge X}

namespace Circuitry

variable {F : Finset (Block X)}

structure Pack (C : Core X I) (z : Copies X) (F : Finset (Block X)) : Prop where
  good : ∀ D ∈ F, C.Circuit D
  charge : ∑ D ∈ F, C.cost D.arcs ≤ C.cost z
  use : ∀ v, ∑ D ∈ F, (if v ∈ D.nodes then (1:ℕ) else 0) ≤ tails z v
  both : ∀ e, 0 < z e → ∃ D ∈ F, e.1 ∈ D.nodes ∧ e.2 ∈ D.nodes

theorem Pack.of_empty (h : C.Sound) (b : support z = ∅) : Pack C z ∅ := by
  refine ⟨by simp,by simpa using C.cost_nn h z,by simp,fun e p => ?_⟩
  have n := active_iff.mpr p
  rw [b] at n
  exact False.elim (notMem_empty _ n)

theorem Input.removes (i : Input C z) (h : C.Sound) (k : 0 < z e) :
    Removes z (around z e) :=
  ⟨⟨e,active_iff.mpr (last z (i.distinct h k))⟩,sub_around i.net.balanced k,
    fun d => (tails_le _ d).trans (once i.net.balanced k _)⟩

theorem Input.rest (i : Input C z) (h : C.Sound) (k : 0 < z e) :
    Input C (peel z (around z e)) := by
  have j := i.removes h k
  have m (d) (b : peel z (around z e) d ≠ 0) : z d ≠ 0 :=
    ((Nat.pos_of_ne_zero b).trans_le (j.leftover d)).ne'
  exact ⟨⟨fun d b => i.net.used _ (m d b),
    j.balance i.net.balanced (circ_around i.net.balanced k)⟩,fun d b => i.flat _ (m d b)⟩

theorem Input.combine (i : Input C z) (h : C.Sound) (k : 0 < z e)
    (a : Pack C (peel z (around z e)) F) :
    Pack C z (insert (piece z e) F) := by
  have j := i.removes h k
  have c := i.circuit h k
  obtain ⟨r,b⟩ := j.retain
  have d : C.cost (around z e) + C.cost (peel z (around z e)) ≤ C.cost z := by
    have y := congrArg C.cost b
    rw [Core.cost_add,Core.cost_add] at y
    exact (le_add_of_nonneg_right (C.cost_nn h r)).trans_eq y.symm
  refine ⟨?_,?_,fun v => ?_,fun l m => ?_⟩
  · intro D g
    rcases mem_insert.mp g with rfl|p
    · exact c
    exact a.good _ p
  · apply le_trans _ (le_trans (add_le_add le_rfl a.charge) d)
    by_cases q : piece z e ∈ F
    · rw [insert_eq_of_mem q]
      exact le_add_of_nonneg_left (C.cost_nn h _)
    rw [sum_insert q]
    exact le_rfl
  · have y := congrArg (fun z => tails z v) b
    dsimp only at y
    rw [tails_add,tails_add] at y
    have f : tails (around z e) v + tails (peel z (around z e)) v ≤ tails z v :=
      (Nat.le_add_right _ _).trans_eq y.symm
    apply le_trans _ (le_trans (Nat.add_le_add le_rfl (a.use v)) f)
    by_cases q : piece z e ∈ F
    · rw [insert_eq_of_mem q]
      exact Nat.le_add_left _ _
    rw [sum_insert q]
    apply Nat.add_le_add_right
    split
    · next g => exact Nat.succ_le_of_lt (vertex_iff.mp g)
    exact Nat.zero_le _
  rcases j.keeps l m with y|y
  · exact ⟨_,mem_insert_self ..,boundary (circ_around i.net.balanced k) y⟩
  obtain ⟨D,g,f⟩ := a.both l y
  exact ⟨D,mem_insert_of_mem g,f⟩

def decompose : ℕ → Copies X → Finset (Block X)
  | 0,_ => ∅
  | n+1,z =>
    match takeOne (support z) with
    | none => ∅
    | some e => insert (piece z e) (decompose n (peel z (around z e)))

theorem decompose_ok (h : C.Sound) (i : Input C z) {n : ℕ}
    (m : (support z).card ≤ n) : Pack C z (decompose n z) := by
  induction n generalizing z with
  | zero => exact Pack.of_empty h (card_eq_zero.mp (Nat.eq_zero_of_le_zero m))
  | succ n ih =>
    rw [decompose]
    cases u : takeOne (support z) with
    | none => exact Pack.of_empty h (take_none.mp u)
    | some e =>
      have k := active_iff.mp (take_mem u)
      exact i.combine h k (ih (i.rest h k) (Nat.le_of_lt_succ
        ((i.removes h k).shrink.trans_le m)))

end Circuitry
end Multi
