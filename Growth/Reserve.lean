import Growth.Rank
import Growth.Overlap
import Growth.Cover

open Finset
open scoped Classical
noncomputable section
namespace Multi
variable {X I : Type} [Fintype X] [DecidableEq X] [DecidableEq I]
  {C : Core X I} {J H U : Finset (Block X)} {S T : Finset X} {A D : Block X}

def Coarser (J H : Finset (Block X)) :=
  ∀ A ∈ J, ∀ B ∈ H, (A.nodes ∩ B.nodes).Nonempty → A.nodes ⊆ B.nodes

omit [Fintype X] in
theorem Coarser.outside (m : Coarser J H) (p : exposure H D) (i : A ∈ J) :
    (D.nodes \ A.nodes).Nonempty := by
  obtain ⟨B,b,⟨u,g⟩,⟨v,k⟩⟩ := p
  by_cases f : u ∈ A.nodes
  · have t := m A i B b ⟨u,mem_inter.mpr ⟨f,(mem_inter.mp g).2⟩⟩
    exact ⟨v,mem_sdiff.mpr ⟨(mem_sdiff.mp k).1,fun a => (mem_sdiff.mp k).2 (t a)⟩⟩
  exact ⟨u,mem_sdiff.mpr ⟨(mem_inter.mp g).1,f⟩⟩

omit [DecidableEq I] in
theorem Core.Tiling.splits (t : C.Tiling H) (p : exposure H D)
    (a : A ∈ H) (k : (D.nodes ∩ A.nodes).Nonempty) : splitBy D.nodes A.nodes := by
  refine ⟨k,Coarser.outside (J:=H) ?_ p a⟩
  intro B i E j n
  rw [t.sep B i E j n]

namespace Core

def locked (C : Core X I) (J U : Finset (Block X)) (S : Finset X) :=
  ∀ D ∈ U, splitBy D.nodes S → C.rank J S < C.cost D.arcs

def reserve (C : Core X I) (J : Finset (Block X)) (A : Block X) :=
  C.cost A.arcs + C.rank J A.nodes + if A ∈ J then 24/7 * C.volume A.nodes else 0

structure Current (C : Core X I) (J U H : Finset (Block X)) : Prop extends Tiling C H where
  grows : Coarser J H
  tight : ∀ B ∈ H, B ∈ J ∨ C.locked J U B.nodes
  bill : (∑ B ∈ H, C.reserve J B) ≤ 6 * C.extra

theorem initial (h : C.Sound) (l : C.Light J) (U : Finset (Block X)) :
    C.Current J U J := by
  refine ⟨l.toTiling,?_,fun _ k => .inl k,?_⟩
  · intro A i B j n;rw [l.sep A i B j n]
  have e (B) (m : B ∈ J) :
      C.reserve J B = C.budget B.nodes + 24/7 * C.volume B.nodes := by
    rw [reserve,l.rank_self m,slack,if_pos m];ring
  rw [sum_congr rfl e,sum_add_distrib,← mul_sum,← C.area_budget l.sep,← C.area_volume l.sep,
    l.fill,C.all_weight h]
  linarith only [C.budget_total h,C.extra_nn h]

theorem reserve_nn (h : C.Sound) (J : Finset (Block X)) (A : Block X) :
    0 ≤ C.reserve J A := by
  unfold reserve
  refine add_nonneg (add_nonneg (C.cost_nn h _) (C.rank_nn ..)) ?_
  split
  · exact mul_nonneg (by norm_num) (C.volume_nn h _)
  exact le_rfl

theorem Current.total (t : C.Current J U H) (h : C.Sound) :
    (∑ B ∈ H, C.cost B.arcs) + (∑ B ∈ H, C.rank J B.nodes) ≤ 6 * C.extra := by
  rw [← sum_add_distrib]
  refine le_trans (sum_le_sum ?_) t.bill
  intro B _
  apply le_add_of_nonneg_right
  split
  · exact mul_nonneg (by norm_num) (C.volume_nn h _)
  exact le_rfl

end Core
end Multi
