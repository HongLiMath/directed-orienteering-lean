import Labeled.Track
import Labeled.Integral
import Labeled.Bounded
/-! Vertex capacities and a one-unit requirement on selected gates. -/
open Finset
open scoped Classical
noncomputable section
namespace Multi
open PathTSP.Exact
variable {V E J : Type} [Fintype V] [Fintype E] [Fintype J]
  [DecidableEq V] [DecidableEq E] [DecidableEq J]

namespace Track
variable (T : Track V E)

def gates : Lab (V × Bool) (E ⊕ V) where
  atEdge := Sum.elim (fun e => (((T.ends e).1,true),((T.ends e).2,false)))
    fun v => ((v,false),(v,true))
  lo := Sum.elim (fun _ => 0) fun v => if 2 * T.through v = 1 then 1 else 0
  hi := Sum.elim (fun e => (⌈2 * T.mass e⌉₊ : ℚ)) fun v => (⌈2 * T.through v⌉₊ : ℚ)
  price := Sum.elim T.fee fun _ => 0

def twice : E ⊕ V → ℚ :=
  Sum.elim (fun e => 2*T.mass e) fun v => 2*T.through v

omit [DecidableEq E] in
theorem gate_balance (x : E ⊕ V → ℚ) :
    equalFlow T.gates.atEdge x ↔
      (∀ v, inflow T.ends (fun e => x (.inl e)) v = x (.inr v)) ∧
      (∀ v, x (.inr v) = outflow T.ends (fun e => x (.inl e)) v) := by
  simp only [equalFlow,Prod.forall,Bool.forall_bool,forall_and]
  simp [gates,inflow,outflow,atPoint,Fintype.sum_sum_type]

omit [Fintype V] [DecidableEq E] in
theorem whole : T.gates.Whole := by
  constructor <;> rintro (e|v)
  · exact ⟨0,by simp [gates]⟩
  · by_cases g : 2*T.through v = 1
    · exact ⟨1,by simp [gates,g]⟩
    exact ⟨0,by simp [gates,g]⟩
  · exact ⟨_,rfl⟩
  exact ⟨_,rfl⟩

omit [Fintype V] [DecidableEq E] in
theorem gate_lo (i) : 0 ≤ T.gates.lo i ∧ T.gates.lo i ≤ 1 := by
  rcases i with e|v
  · exact ⟨le_rfl,zero_le_one⟩
  simp only [gates,Sum.elim_inr]
  split <;> norm_num

omit [Fintype V] [DecidableEq E] in
theorem gate_price (a : T.OK) (i) : 0 ≤ T.gates.price i := by
  rcases i with e|v
  · exact a.nonneg _
  exact le_rfl

theorem twice_ok (a : T.OK) : T.gates.Feasible (vector T.twice) := by
  constructor
  · intro i
    apply Rat.cast_le.mpr
    rcases i with e|v
    · exact mul_nonneg (by norm_num : (0:ℚ) ≤ 2) (a.nn e)
    simp only [gates,twice,Sum.elim_inr]
    split
    · next k => exact k.ge
    exact mul_nonneg (by norm_num) (a.through v)
  · intro i
    apply Rat.cast_le.mpr
    rcases i with e|v
    · exact Nat.le_ceil (2*T.mass e)
    exact Nat.le_ceil (2*T.through v)
  rw [balanced_iff,gate_balance]
  constructor
  · intro v
    exact atPoint_mul _ _ _ _
  intro v
  change 2 * T.through v = outflow T.ends (fun e => 2*T.mass e) v
  rw [through,a.bal v]
  exact (atPoint_mul _ _ _ _).symm

theorem gate_sane (a : T.OK) : T.gates.Sane :=
  ⟨fun i => (T.gate_lo i).1,(T.twice_ok a).ordered⟩

theorem gate_opt (a : T.OK) :
    T.gates.Matched (fun i => (T.gates.natural i:ℝ)) := by
  have k := T.gate_sane a
  have g := Lab.solve_ok k ⟨_,T.twice_ok a⟩
  rw [Lab.natural_exact g k T.whole]
  exact g

end Track
end Multi
