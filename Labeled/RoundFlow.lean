import Labeled.Gate
open Finset
open scoped Classical
noncomputable section
namespace Multi
open PathTSP.Exact
variable {V E J : Type} [Fintype V] [Fintype E] [Fintype J]
  [DecidableEq V] [DecidableEq E] [DecidableEq J]

namespace Track
variable (T : Track V E)

def copies (e : E) := T.gates.natural (.inl e)
def counts (v : V) := T.gates.natural (.inr v)
def number (d : E → V) (z : E → ℕ) (v : V) := ∑ e, if d e = v then z e else 0

omit [Fintype V] [DecidableEq E] in
theorem number_cast (d : E → V) (z : E → ℕ) (v : V) :
    (number d z v:ℚ) = atPoint d (fun e => (z e:ℚ)) v := by
  simp [number,atPoint]

structure Rounded : Prop where
  source : ∀ v, number (fun e => (T.ends e).1) T.copies v = T.counts v
  target : ∀ v, number (fun e => (T.ends e).2) T.copies v = T.counts v
  forced : ∀ v, 2*T.through v = 1 → T.counts v = 1
  limit : ∀ v n, 2*T.through v ≤ (n:ℕ) → T.counts v ≤ n
  support : ∀ e, 0 < T.copies e → 0 < T.mass e
  small : ∀ e, T.copies e ≤ Fintype.card V
  cost : ∑ e, T.fee e * (T.copies e:ℚ) ≤ 2*T.total

theorem round_spec (a : T.OK) : T.Rounded := by
  have g := T.gate_opt a
  have b := g.minimum.valid
  let y := fun i => (T.gates.natural i:ℚ)
  have s : vector y = fun i => (T.gates.natural i:ℝ) := by funext i;simp [vector,y]
  have k := b.balanced
  rw [← s,balanced_iff,T.gate_balance] at k
  have u (v n) (j : 2*T.through v ≤ ((n:ℕ):ℚ)) : T.counts v ≤ n := by
    apply le_trans _ (Nat.ceil_le.mpr j)
    have m := b.hi (.inr v)
    change _ ≤ ((↑⌈2*T.through v⌉₊:ℚ):ℝ) at m
    rw [Rat.cast_natCast] at m
    exact Nat.cast_le.mp m
  constructor
  · intro v
    apply Nat.cast_injective (R:=ℚ)
    rw [number_cast]
    exact (k.2 v).symm
  · intro v
    apply Nat.cast_injective (R:=ℚ)
    rw [number_cast]
    exact k.1 v
  · intro v t
    refine le_antisymm (u _ _ (by simpa using t.le)) ?_
    have m := b.lo (.inr v)
    simpa [gates,t,counts] using m
  · exact u
  · intro e j
    by_contra! l
    have m := b.hi (.inl e)
    change _ ≤ ((↑⌈2*T.mass e⌉₊:ℚ):ℝ) at m
    rw [Nat.ceil_eq_zero.mpr (by linarith : 2*T.mass e ≤ 0)] at m
    exact j.not_ge (by simpa [copies] using m)
  · intro e
    have m := g.cap (T.gate_sane a) (T.gate_price a) (.inl e)
    rw [← Nat.cast_le (α:=ℝ)]
    apply m.trans
    rw [Fintype.sum_sum_type]
    have d : ∑ i : E, (T.gates.lo (.inl i):ℝ) = 0 := by simp [gates]
    rw [d,zero_add]
    calc
      _ ≤ ∑ _ : V, (1:ℝ) := sum_le_sum fun v _ => by
        exact_mod_cast (T.gate_lo (.inr v)).2
      _ = _ := by simp
  have c := g.minimum.le _ (T.twice_ok a)
  rw [← Rat.cast_le (K:=ℝ)]
  simp only [PathTSP.cost,Fintype.sum_sum_type,gates,vector,twice,Sum.elim_inl,
    Sum.elim_inr,Rat.cast_zero,zero_mul,sum_const_zero,add_zero,Rat.cast_mul,
    Rat.cast_ofNat] at c
  simp only [total,Rat.cast_mul,Rat.cast_ofNat,Rat.cast_sum,Rat.cast_natCast,copies]
  apply c.trans_eq
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  ring

end Track
end Multi
