import Labeled.Tariff
import Labeled.RoundFlow
open Finset
open scoped Classical
noncomputable section
namespace Multi
open PathTSP.Exact
variable {X I J : Type} [Fintype X] [DecidableEq X] [DecidableEq I]
  {C : Core X I} {q : Edge X → ℚ} {S T : Finset X} {s u v t : X}
  {z p r : Copies X} {e : Edge X}

def tails (z : Copies X) := Track.number Prod.fst z
def heads (z : Copies X) := Track.number Prod.snd z

theorem tails_le (z : Copies X) (e : Edge X) : z e ≤ tails z e.1 := by
  have m (a : Edge X) (_ : a ∈ univ) : 0 ≤ if a.1 = e.1 then z a else 0 := Nat.zero_le _
  simpa [tails,Track.number] using single_le_sum m (mem_univ e)

theorem tails_pos : 0 < tails z v ↔ ∃ u, 0 < z (v,u) := by
  constructor
  · intro m
    by_contra! n
    have h : tails z v = 0 := by
      apply sum_eq_zero
      rintro ⟨a,b⟩ _
      by_cases j : a = v
      · simp [j,Nat.eq_zero_of_le_zero (n b)]
      simp [j]
    exact m.ne' h
  rintro ⟨u,b⟩
  exact b.trans_le (tails_le z (v,u))

theorem tails_outside (b : onSet S q z) (m : v ∉ S) : tails z v = 0 := by
  by_contra n
  obtain ⟨u,k⟩ := tails_pos.mp (Nat.pos_of_ne_zero n)
  exact m (b _ k.ne').1

@[simp] theorem tails_zero (v : X) : tails 0 v = 0 := by simp [tails,Track.number]
@[simp] theorem heads_zero (v : X) : heads 0 v = 0 := by simp [heads,Track.number]

theorem tails_add (z p : Copies X) (v) : tails (z+p) v = tails z v + tails p v := by
  unfold tails Track.number
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro e _
  split <;> simp

theorem tails_sum (F : Finset J) (f : J → Copies X) (v) :
    tails (∑ i ∈ F, f i) v = ∑ i ∈ F, tails (f i) v := by
  induction F using Finset.induction_on with
  | empty => simp
  | @insert j F k b => rw [sum_insert k,sum_insert k,tails_add,b]

theorem tails_unit (u v x : X) : tails (unit u v) x = if u ≠ v ∧ u = x then 1 else 0 := by
  by_cases m : u = v
  · simp [tails,Track.number,unit,m]
  have h (e : Edge X) :
      (if e.1 = x then unit u v e else 0) =
      if e=(u,v) then (if u=x then 1 else 0) else 0 := by
    by_cases k : e=(u,v) <;> simp [unit,m,k]
  simp [tails,Track.number,h,m]

theorem net_degrees (z : Copies X) (v : X) :
    net z v = (heads z v:ℝ) - (tails z v:ℝ) := by
  rw [net,← rational_eq,← drift_divg,drift,Rat.cast_sub]
  have a : (heads z v:ℚ) = inflow id (rational z) v := Track.number_cast Prod.snd z v
  have b : (tails z v:ℚ) = outflow id (rational z) v := Track.number_cast Prod.fst z v
  rw [← a,← b,Rat.cast_natCast,Rat.cast_natCast]

theorem same_degree (h : circ (liftNat z)) (v : X) : heads z v = tails z v :=
  Nat.cast_injective (R:=ℝ) (sub_eq_zero.mp ((net_degrees z v).symm.trans (h v)))

theorem head_bound (a : Link q S s t z) (b : tails z t = 0)
    (k : ∀ x, tails z x ≤ 1) (v : X) : heads z v ≤ 1 := by
  have g := a.delta v
  rw [net_degrees,sign] at g
  have p : (tails z v:ℝ) ≤ 1 := by exact_mod_cast k v
  rw [← Nat.cast_le (α:=ℝ),Nat.cast_one]
  dsimp only at g
  by_cases i : t=v
  · subst t
    rw [b,if_pos rfl] at g
    split_ifs at g <;> push_cast at g <;> linarith
  rw [if_neg i] at g
  split_ifs at g <;> push_cast at g <;> linarith

end Multi
