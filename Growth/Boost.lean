import Growth.Overlap
import Growth.Fill
import Growth.Power
open Finset
open scoped Classical
noncomputable section
namespace Multi.Core
variable {X I : Type} [Fintype X] [DecidableEq X] [DecidableEq I]
  {C : Core X I} {H F : Finset (Block X)} {A D : Block X}

theorem slack_attach (C : Core X I) (d : Separate F) (D : Block X) :
    C.slack (D.attach F) = C.slack D +
      ∑ B ∈ F, (C.slack B - C.budget (D.nodes ∩ B.nodes)) := by
  change C.budget (D.nodes ∪ area F) - C.cost (D.arcs + ∑ B ∈ F, B.arcs) = _
  rw [budget_union,C.area_budget d,C.area_overlaps d,cost_add,cost_sum]
  simp only [slack,sum_sub_distrib]
  ring

def retain (C : Core X I) (F : Finset (Block X)) (D : Block X) :=
  F.filter fun B => C.budget (D.nodes ∩ B.nodes) ≤ C.slack B

def boost (C : Core X I) (F : Finset (Block X)) (D : Block X) :=
  D.attach (C.retain F D)

theorem boost_gain (C : Core X I) (d : Separate F) (D : Block X) :
    C.slack D + (∑ B ∈ F, (C.slack B - C.budget (D.nodes ∩ B.nodes))) / 50 ≤
    C.slack (C.boost F D) := by
  rw [boost,retain,C.slack_attach (d.shrink (filter_subset ..)),sum_filter,sum_div]
  apply add_le_add le_rfl
  apply sum_le_sum
  intro B _
  split <;> linarith

structure Improvement (C : Core X I) (H : Finset (Block X)) (D A : Block X) : Prop where
  d : C.Ready D
  belongs : A ∈ touch H D.nodes
  max : ∀ B ∈ touch H D.nodes, C.slack B ≤ C.slack A
  more : (D.nodes \ A.nodes).Nonempty
  gain : C.slack A + C.budget (D.nodes \ A.nodes)/25 < C.slack D

def improved (C : Core X I) (H : Finset (Block X)) (D A : Block X) :=
  C.boost ((touch H D.nodes).erase A) D

theorem Improvement.slack_gain (g : Improvement C H D A) (h : C.Sound) (l : C.Light H) :
    C.slack A + (C.floorPay +
      ∑ B ∈ (touch H D.nodes).erase A, C.slack B) / 50 <
      C.slack (C.improved H D A) := by
  have k := l.sep.shrink (touch_sub H D.nodes)
  have e := C.outside k (l.touched g.d.internal.1) g.belongs
  have r := C.boost_gain (k.shrink (erase_subset A _)) D
  rw [sum_sub_distrib,← e] at r
  unfold improved
  linarith only [r,g.gain,C.floor_le h g.more]

theorem Improvement.pos (g : Improvement C H D A) (h : C.Sound) (l : C.Light H) :
    0 ≤ C.slack (C.improved H D A) := by
  refine le_trans (add_nonneg (l.good A (mem_filter.mp g.belongs).1) ?_)
    (g.slack_gain h l).le
  exact div_nonneg (add_nonneg (C.floor_nn h)
    (sum_nonneg fun _ u => l.good _ (mem_filter.mp (mem_of_mem_erase u)).1)) (by norm_num)

theorem Improvement.raised (g : Improvement C H D A) (h : C.Sound) (l : C.Light H) :
    C.potential (touch H D.nodes) + (C.floorPay / 50)^50 <
      C.slack (C.improved H D A)^50 := by
  rw [potential,← add_sum_erase _ _ g.belongs]
  apply Progress.gain _ C.slack (C.floor_nn h) (l.good _ (mem_filter.mp g.belongs).1)
    _ (g.slack_gain h l)
  intro B m
  have p := mem_of_mem_erase m
  exact ⟨l.good _ (mem_filter.mp p).1,g.max _ p⟩

end Multi.Core
