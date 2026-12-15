import Rounding.Traffic
import Rounding.Tight
/-! Pushing a fractional circulation through a map, discarding self-loops. -/
open Finset
open scoped Classical
noncomputable section
namespace Multi
open PathTSP.Exact Farkas
variable {V X : Type} [Fintype V] [Fintype X] [DecidableEq V] [DecidableEq X]
  {q : Edge V → ℚ} {S : Finset X} {f : V → X} {a : Edge V} {e : Edge X}

def pre (f : V → X) (S : Finset X) := univ.filter fun v => f v ∈ S
def arcMap (f : V → X) (a : Edge V) := (f a.1,f a.2)
def push (f : V → X) (q : Edge V → ℚ) (e : Edge X) : ℚ :=
  ∑ a, if arcMap f a = e ∧ e.1 ≠ e.2 then q a else 0

omit [Fintype X] [DecidableEq V] in
@[simp] theorem mem_pre {v : V} : v ∈ pre f S ↔ f v ∈ S := by simp [pre]

omit [Fintype X] [DecidableEq V] in
theorem push_nn (p : ∀ e, 0 ≤ vector q e) (f : V → X) (e : Edge X) :
    0 ≤ vector (push f q) e := by
  simp only [vector,push,Rat.cast_sum]
  apply sum_nonneg
  intro a _
  split
  · exact p a
  simp

omit [Fintype X] [DecidableEq V] in
theorem push_diag (f : V → X) (q : Edge V → ℚ) (v : X) :
    push f q (v,v) = 0 := by simp [push]

omit [Fintype X] [DecidableEq V] in
theorem push_pos (p : ∀ e, 0 ≤ vector q e) (m : 0 < vector q a) (k : f a.1 ≠ f a.2) :
    0 < vector (push f q) (arcMap f a) := by
  rw [vector,push,Rat.cast_sum]
  apply sum_pos' _ ⟨a,mem_univ a,?_⟩
  · intro b _
    split
    · exact p b
    simp
  simpa [arcMap,k,vector] using m

omit [Fintype X] [DecidableEq V] in
theorem push_witness (h : 0 < vector (push f q) e) :
    ∃ a, arcMap f a = e ∧ 0 < q a := by
  by_contra! n
  apply (not_le.mpr h)
  rw [vector,push,Rat.cast_sum]
  apply sum_nonpos
  intro a _
  split
  · rename_i g
    exact_mod_cast n a g.1
  simp

omit [DecidableEq V] in
theorem mix_push (f : V → X) (q : Edge V → ℚ) (w : Weights X) (d : ∀ v, w (v,v) = 0) :
    mix w (vector (push f q)) = ∑ a, w (arcMap f a) * vector q a := by
  simp only [mix,vector,push,Rat.cast_sum,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  rw [sum_eq_single_of_mem (arcMap f a) (mem_univ _)]
  · by_cases h : f a.1 = f a.2 <;> simp [arcMap,h,d]
  intro b _ n
  simp [Ne.symm n]

theorem cap_push (f : V → X) (q : Edge V → ℚ) (S : Finset X) :
    cap (vector (push f q)) S = cap (vector q) (pre f S) := by
  rw [← cap_eq,mix_push f q _ (fun v => by simp [entry,cross]),← cap_eq]
  simp [mix,entry,cross,arcMap]

theorem circ_push (c : circ (vector q)) (f : V → X) : circ (vector (push f q)) := by
  intro v
  change mix (fun e => (sign v e:ℝ)) _ = _
  rw [mix_push f q _ (fun u => by simp [sign])]
  have k : ∑ u ∈ pre f {v}, divg (vector q) u = 0 := sum_eq_zero fun u _ => c u
  unfold divg at k
  rw [sum_comm] at k
  rw [← k]
  apply sum_congr rfl
  intro e _
  rw [← sum_mul,sign_sum]
  simp only [sign,arcMap,cross,mem_pre,mem_singleton,Prod.fst_swap,Prod.snd_swap]
  by_cases i : f e.1 = v <;> by_cases j : f e.2 = v <;> simp [i,j]

theorem strong_push (p : ∀ e, 0 ≤ vector q e) (sur : Function.Surjective f)
    (h : Strong (vector q) (pre f S)) : Strong (vector (push f q)) S := by
  intro T m k
  have ne : (pre f T).Nonempty := by
    obtain ⟨x,i⟩ := m
    obtain ⟨u,rfl⟩ := sur x
    exact ⟨u,mem_pre.mpr i⟩
  have sub : pre f T ⊂ pre f S := by
    refine ⟨fun _ i => mem_pre.mpr (k.1 (mem_pre.mp i)),fun b => k.2 ?_⟩
    intro x i
    obtain ⟨u,rfl⟩ := sur x
    exact mem_pre.mp (b (mem_pre.mpr i))
  obtain ⟨a,u,v,i,j⟩ := h _ ne sub
  have r := mt mem_pre.mpr i
  have t := mem_pre.mp j
  exact ⟨arcMap f a,push_pos p u (fun e => r (e.symm ▸ t)),(mem_pre (f:=f) (v:=a.1)).mp v,r,t⟩

end Multi
