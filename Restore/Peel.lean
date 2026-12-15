import Restore.CircleSet
open Finset
open scoped Classical
noncomputable section
namespace Multi
open PathTSP.Exact
variable {X I J : Type} [Fintype X] [DecidableEq X] [DecidableEq I]
  {C : Core X I} {q : Edge X → ℚ} {S T : Finset X} {s u v t : X}
  {z p r : Copies X} {e : Edge X}

namespace Circuitry

def minimum (z p : Copies X) :=
  if h : (support p).Nonempty then ((support p).image z).min' (h.image _) else 0
def peel (z p : Copies X) := z - minimum z p • p

theorem exposes (z : Copies X) (m : (support p).Nonempty) :
    ∃ d ∈ support p, z d = minimum z p ∧ ∀ i ∈ support p, z d ≤ z i := by
  rw [minimum,dif_pos m]
  obtain ⟨d,g,y⟩ := mem_image.mp (min'_mem _ (m.image z))
  exact ⟨d,g,y,fun i k => y.le.trans (min'_le _ _ (mem_image_of_mem z k))⟩

structure Removes (z p : Copies X) : Prop where
  some : (support p).Nonempty
  le : ∀ d, p d ≤ z d
  one : ∀ d, p d ≤ 1

namespace Removes
variable (a : Removes z p)
include a

theorem min_pos : 0 < minimum z p := by
  obtain ⟨d,g,y,_⟩ := exposes z a.some
  exact ((active_iff.mp g).trans_le (a.le d)).trans_eq y

theorem amount_le (e) : (minimum z p • p) e ≤ z e := by
  rw [Pi.smul_apply,smul_eq_mul]
  by_cases k : p e = 0
  · simp [k]
  obtain ⟨d,_,y,f⟩ := exposes z a.some
  have l := le_antisymm (a.one e) (Nat.succ_le_of_lt (Nat.pos_of_ne_zero k))
  rw [l,mul_one,← y]
  exact f e (active_iff.mpr (Nat.pos_of_ne_zero k))

theorem exact_sum : peel z p + minimum z p • p = z := by
  funext d
  exact Nat.sub_add_cancel (a.amount_le d)

theorem retain : ∃ r, z = p + peel z p + r := by
  obtain ⟨n,k⟩ := Nat.exists_eq_succ_of_ne_zero a.min_pos.ne'
  have m := a.exact_sum
  rw [k,succ_nsmul] at m
  exact ⟨n • p,m.symm.trans (by abel)⟩

theorem leftover (i) : peel z p i ≤ z i := Nat.sub_le ..

theorem shrink : (support (peel z p)).card < (support z).card := by
  apply card_lt_card
  refine ⟨fun i k => active_iff.mpr ((active_iff.mp k).trans_le (a.leftover i)),?_⟩
  intro b
  obtain ⟨d,g,y,_⟩ := exposes z a.some
  have m := active_iff.mp (b (active_iff.mpr ((active_iff.mp g).trans_le (a.le d))))
  have l := le_antisymm (a.one d) (Nat.succ_le_of_lt (active_iff.mp g))
  simp [peel,y,l] at m

theorem keeps (e) (g : 0 < z e) : 0 < p e ∨ 0 < peel z p e := by
  by_cases k : p e = 0
  · right
    simpa [peel,k] using g
  exact .inl (Nat.pos_of_ne_zero k)

theorem balance (c : circ (liftNat z)) (d : circ (liftNat p)) :
    circ (liftNat (peel z p)) := by
  intro v
  have e : net z v = 0 := c v
  have k (n : ℕ) : net (n • p) v = 0 := by
    induction n with
    | zero => simp
    | succ n ih => rw [succ_nsmul,net_add,ih,show net p v = 0 from d v,zero_add]
  rw [← a.exact_sum,net_add,k,add_zero] at e
  exact e

end Removes
end Circuitry
end Multi
