import Restore.Classify
import Restore.Repair
set_option synthInstance.maxSize 512
open Finset
open scoped Classical
noncomputable section
namespace Multi.Plan
open Core Track
variable {X I : Type} [Fintype X] [DecidableEq X] [DecidableEq I]
  {P : Plan X I} {u v : X} {B : P.H} {n : P.Node} {e : P.Evt}
  {S : Finset X} {F : Finset P.Evt}

def quota (P : Plan X I) (v : X) : P.Node → ℕ
  | .inl y => if y = (v,true) then 1 else 0
  | .inr B =>
    if v ∈ B.val.nodes ∧ ((P.arr (.inr B)).1 = v ∨ (P.arr (.inr B)).1 ≠ (P.dep (.inr B)).1)
    then 1 else 0

theorem quota_le (P : Plan X I) (v) (n : P.Node) : P.quota v n ≤ 1 := by
  cases n <;> rw [quota] <;> split <;> simp

namespace Valid
variable (a : P.Valid)
include a

theorem quota_step (g : e ∈ P.kept) (v) : tails (P.step e) v ≤ P.quota v (P.src e) := by
  have b := a.step_degree e v
  by_cases d : P.quota v (P.src e) = 1
  · rw [d];exact b
  have h := (kept_iff.mp g).2
  unfold top at h
  rw [step,tails_add,tails_unit,bare]
  cases j : P.src e with
  | inl y =>
    rw [j] at d h
    have n : y.1 ≠ v := by
      intro r
      exact d (if_pos (Prod.ext r h))
    change tails 0 v + (if y.1 ≠ _ ∧ y.1 = v then _ else _) ≤ _
    rw [if_neg (fun k => n k.2),tails_zero,zero_add]
    exact Nat.zero_le _
  | inr B =>
    rw [j,quota] at d
    have k := (a.inside B).2
    by_cases i : v ∈ B.val.nodes
    · have m : (P.arr (.inr B)).1 ≠ v := fun g => d (if_pos ⟨i,.inl g⟩)
      have l : (P.arr (.inr B)).1 = (P.dep (.inr B)).1 :=
        Classical.byContradiction fun n => d (if_pos ⟨i,.inr n⟩)
      have q : (P.dep (.inr B)).1 ≠ v := fun n => m (l.trans n)
      rw [patch_empty l,tails_zero,if_neg (fun b => q b.2),zero_add]
      exact Nat.zero_le _
    have n : (P.dep (.inr B)).1 ≠ v := fun r => i (r ▸ k)
    rw [tails_outside (a.port_link B).1.used i,if_neg (fun b => n b.2),zero_add]
    exact Nat.zero_le _

theorem sum_quota (j : v ∈ B.val.nodes) :
    (∑ l ∈ P.all, P.quota v (P.src l)) =
    P.moves.counts (.inl (v,true)) + P.quota v (.inr B) := by
  rw [P.moves.group_price P.src (P.quota v),Fintype.sum_sum_type]
  simp only [a.round.depart,a.zones.portal_count,one_smul]
  congr 1
  · simp [quota,smul_eq_mul,mul_ite]
  rw [sum_eq_single_of_mem B (mem_univ _)]
  intro D _ q
  rw [quota,if_neg]
  exact fun i => q (Subtype.ext (a.tile.sep _ D.property _ B.property
    ⟨v,mem_inter.mpr ⟨i.1,j⟩⟩))

theorem quota_limit (j : v ∈ B.val.nodes) (w : 0 < P.C.weight v) :
    P.moves.counts (.inl (v,true)) + P.quota v (.inr B) ≤ 2 := by
  have l := a.sound.client_through P.H ((a.tile.ready _ B.property).internal.1 j) w
  rcases P.C.description P.H B with ⟨x,m,r,z⟩|⟨low,_⟩
  · have k : P.arr (.inr B) = (x,true) ∧ P.dep (.inr B) = (x,true) := by
      have h := a.port B
      rw [z,mem_singleton,mem_singleton] at h
      exact h
    by_cases e : x = v
    · subst x
      have y := a.zones.amount_bound B (v,true) (by rw [z];exact mem_singleton_self _)
        (by rw [z];exact a.sound.single_entry _ _)
      apply le_trans (Nat.add_le_add _ (P.quota_le v (.inr B))) (le_refl (1+1))
      apply a.round.limit
      rw [y,Nat.cast_one]
      linarith
    have o := a.zones.regular_bound (v,true)
    have t : P.quota v (.inr B) = 0 := by simp [quota,k.1,k.2,e]
    rw [t,add_zero]
    apply a.round.limit
    push_cast
    change P.moves.through _ ≤ P.base.through _ at o
    exact mul_le_of_le_one_right (by norm_num) (o.trans l)
  apply le_trans (Nat.add_le_add _ (P.quota_le v (.inr B))) (le_refl (1+1))
  apply a.round.limit
  have q := (a.zones.regular_bound (v,true)).trans_lt (low v j)
  rw [Nat.cast_one]
  exact (mul_comm _ _).trans_le ((lt_div_iff₀ (by norm_num : (0:ℚ)<2)).mp q).le

theorem kept_degree (j : v ∈ P.C.clients) (w : 0 < P.C.weight v) :
    tails (P.build P.kept) v ≤ 2 := by
  obtain ⟨D,m,k⟩ := a.tile.find j
  rw [build,tails_sum]
  apply le_trans (sum_le_sum (fun e g => a.quota_step g v))
  apply le_trans (sum_le_sum_of_subset P.kept_sub)
  rw [a.sum_quota (B:=⟨D,m⟩) k]
  exact a.quota_limit (B:=⟨D,m⟩) k w

end Valid
end Multi.Plan
