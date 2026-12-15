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

theorem net_sum {J : Type} (G : Finset J) (f : J → Copies X) (v) :
    net (∑ j ∈ G, f j) v = ∑ j ∈ G, net (f j) v := by
  induction G using Finset.induction_on with
  | empty => simp
  | @insert j G k b => rw [sum_insert k,sum_insert k,net_add,b]

theorem planted_sub (P : Plan X I) : P.planted ⊆ P.all :=
  fun _ k => (planted_iff.mp k).1

theorem edge_in_step (k : (P.bare e).1 ≠ (P.bare e).2) : 0 < P.step e (P.bare e) := by
  simp [step,unit,k]

theorem build_mono (k : e ∈ F) (d) : P.step e d ≤ P.build F d := by
  rw [build,sum_apply]
  exact single_le_sum (f:=fun j => P.step j d) (fun j _ => Nat.zero_le _) k

namespace Valid
variable (a : P.Valid)
include a

theorem step_link (k : e ∈ P.all) :
    Link P.C.flow univ (P.arr (P.src e)).1 (P.arr (P.dst e)).1 (P.step e) :=
  (a.patch_link _).add (unit_link (mem_univ _) (mem_univ _) (a.tariff k).2)

theorem build_ok (s : F ⊆ P.all) (b : P.moves.Conserves F) :
    Network P.C.flow univ (P.build F) := by
  constructor
  · intro d k
    have j : ∃ e ∈ F, P.step e d ≠ 0 := by
      by_contra! n
      rw [build,sum_apply,sum_eq_zero n] at k
      exact k rfl
    obtain ⟨e,m,r⟩ := j
    exact (a.step_link (s m)).used _ r
  intro v
  change net (P.build F) v = 0
  rw [build,net_sum]
  have eq (e) (k : e ∈ F) : net (P.step e) v =
      (sign v ((P.arr (P.src e)).1,(P.arr (P.dst e)).1):ℝ) :=
    (a.step_link (s k)).delta v
  rw [sum_congr rfl eq]
  simp only [sign,Int.cast_sub,Int.cast_ite,Int.cast_one,Int.cast_zero,sum_sub_distrib]
  exact sub_eq_zero.mpr (b fun n => if (P.arr n).1=v then 1 else 0)

theorem planted_net : Network P.C.flow univ (P.build P.planted) :=
  a.build_ok P.planted_sub a.rooted

theorem kept_net : Network P.C.flow univ (P.build P.kept) :=
  a.build_ok P.kept_sub a.kept_bal

theorem rooted_cuts (d : S ⊆ P.C.clients) (k : (S ∩ P.ground).Nonempty) :
    1 ≤ hits (P.build P.planted) S := by
  obtain ⟨v,m⟩ := k
  obtain ⟨i,j⟩ := mem_inter.mp m
  obtain ⟨n,r,y⟩ := mem_image.mp j
  by_contra! b
  have u (w : P.Node) (g : P.root w) : (P.arr w).1 ∉ S := by
    refine Track.attached_induct (P:=fun t => (P.arr t).1 ∉ S)
      (T:=P.moves) (D:=P.anchor) (fun x f z => (mem_sdiff.mp (d z)).2 f) ?_ g
    intro e l q h z
    have p : e ∈ P.planted := planted_iff.mpr ⟨l,q⟩
    exact b.not_ge (((a.step_link l).crossing h z).trans (hits_part P.step p S))
  exact u n (mem_filter.mp r).2 (y.symm ▸ i)

theorem step_bill (k : e ∈ P.all) :
    P.C.cost (P.step e) ≤ P.allowance (P.src e) + P.base.fee e.1.1 := by
  rw [step,cost_add,cost_unit,Prod.mk.eta,(a.tariff k).1]
  exact add_le_add (a.patch_cost _) le_rfl

theorem total_bill :
    P.C.cost (P.build P.planted) + P.C.cost (P.build P.kept) ≤
    2*P.C.full + P.C.extra := by
  have sep : Disjoint P.planted P.kept := by
    apply disjoint_left.mpr
    intro e p k
    exact (free_iff.mp (kept_iff.mp k).1).2 (planted_iff.mp p).2
  rw [build,build,cost_sum,cost_sum,← sum_union sep]
  apply le_trans (b:=∑ e ∈ P.all, P.C.cost (P.step e))
  · exact sum_le_sum_of_subset_of_nonneg (union_subset P.planted_sub P.kept_sub)
      (fun i _ _ => P.C.cost_nn a.sound _)
  apply le_trans (sum_le_sum (s:=P.all) (fun e k => a.step_bill k))
  rw [sum_add_distrib,a.allowance_total,add_comm]
  have q : ∑ e ∈ P.all, P.base.fee e.1.1 = ∑ i, P.moves.fee i * (P.moves.copies i:ℚ) :=
    P.moves.event_price
  rw [q]
  exact add_le_add (a.zones.total.trans
    (mul_le_mul_of_nonneg_left (a.sound.deck_cost P.H) (by norm_num))) le_rfl

end Valid
end Multi.Plan
