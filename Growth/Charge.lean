import Growth.Catalog
import Growth.Whole
open Finset
open scoped Classical
noncomputable section
namespace Multi.Core
variable {X I : Type} [Fintype X] [DecidableEq X] [DecidableEq I]
  {C : Core X I} {J H U : Finset (Block X)} {S T : Finset X}
  {L : Finset (Block X)} {G : Cover X}

def clean (C : Core X I) (J H : Finset (Block X)) (G : Cover X) :=
  ∀ D ∈ G.cycles, C.available J H D

theorem Good.total_on (g : C.Good H G) (h : C.Sound) (s : T ⊆ C.clients)
    (l : L ⊆ G.cycles) :
    ∑ D ∈ L, C.volume (D.nodes ∩ T) ≤ 2 * C.volume T := by
  have k (D : Block X) :
      C.volume (D.nodes ∩ T) = ∑ x ∈ T, if x ∈ D.nodes then C.weight x else 0 := by
    have r : T.filter (· ∈ D.nodes) = D.nodes ∩ T := by ext x;simp [and_comm]
    rw [← sum_filter,r];rfl
  simp only [k]
  rw [sum_comm,volume,mul_sum]
  apply sum_le_sum
  intro v m
  refine le_trans (sum_le_sum_of_subset_of_nonneg l ?_) (g.degree v (s m))
  intro D _ _
  split
  · exact C.weight_nn h v
  exact le_rfl

def spare (C : Core X I) (J : Finset (Block X)) (B : Block X) :=
  if B ∈ J then 24/7 * C.volume B.nodes else 0

theorem spare_eq (C : Core X I) (J : Finset (Block X)) (t : C.Packing H) :
    (∑ B ∈ H, C.spare J B) = 24/7 * C.volume (area (H ∩ J)) := by
  have e : H.filter (· ∈ J) = H ∩ J := by ext x;simp
  unfold spare
  rw [← sum_filter,e,C.area_volume (t.sep.shrink inter_subset_left),mul_sum]

theorem paid (t : C.Current J U H) (h : C.Sound) (g : C.Good H G)
    (p : C.clean J H G) (k : Whole G.cycles S) :
    (∑ D ∈ touch G.cycles S, C.cost D.arcs) ≤ ∑ B ∈ touch H S, C.spare J B := by
  let T := area (touch H S ∩ J)
  have w := t.sub (touch_sub H S)
  have d : T ⊆ C.clients := (w.sub inter_subset_left).inside
  rw [C.spare_eq J w]
  have u := g.total_on h d (touch_sub G.cycles S)
  have e : (∑ D ∈ touch G.cycles S, C.cost D.arcs) ≤
      12/7 * ∑ D ∈ touch G.cycles S, C.volume (D.nodes ∩ T) := by
    rw [mul_sum]
    apply sum_le_sum
    intro D m
    obtain ⟨A,i,a,⟨v,b⟩,r⟩ := p D (mem_filter.mp m).1
    have j : A ∈ touch H S ∩ J :=
      mem_inter.mpr ⟨mem_filter.mpr ⟨i,v,mem_inter.mpr
        ⟨k.contains m (mem_inter.mp b).1,(mem_inter.mp b).2⟩⟩,a⟩
    exact le_trans r (mul_le_mul_of_nonneg_left (C.vol_mono h
      (inter_subset_inter (Subset.refl _) (in_area j))) (by norm_num))
  change _ ≤ 24/7 * C.volume T
  linarith only [e,u]

end Multi.Core
