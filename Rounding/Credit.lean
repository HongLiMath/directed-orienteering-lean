import Rounding.Charges

/-! Prices strictly below the contracted blocks. -/
open Finset
open scoped Classical
noncomputable section
namespace Multi.Site
open Frame PathTSP.Exact
variable {V : Type} [Fintype V] [DecidableEq V]
  (P : Site V) [P.Valid] {S T : Finset V} {v w : V} {z : Copies V}

def hidden := P.F \ P.main
def credit (v : V) := mass P.y (P.hidden.filter fun S => v ∈ S)

theorem credit_nn (v : V) : 0 ≤ P.credit v := mass_nn P.lm _

theorem credit_le (v : V) : P.credit v ≤ depth P.L P.y P.W v := by
  apply mass_le P.lm
  exact fun _ i => mem_filter.mpr ⟨(mem_sdiff.mp (mem_filter.mp i).1).1,(mem_filter.mp i).2⟩

theorem under (h : S ∈ P.hidden) : ∃ T ∈ P.K, S ⊂ T := by
  obtain ⟨i,j⟩ := mem_sdiff.mp h
  obtain ⟨T,m,k⟩ := up (show S ∈ away P.F P.B from
    mem_sdiff.mpr ⟨i,fun a => j (mem_union_left _ a)⟩)
  refine ⟨T,m,k,fun b => j (mem_union_right _ ?_)⟩
  rwa [Subset.antisymm k b]

theorem buried (h : T ∈ P.K) (s : S ∈ inner P.L T) : S ∈ P.hidden := by
  obtain ⟨g,m⟩ := mem_filter.mp s
  have a := down h g m.1
  refine mem_sdiff.mpr ⟨(mem_sdiff.mp a).1,fun k => ?_⟩
  rcases mem_union.mp k with u|u
  · exact (mem_sdiff.mp a).2 u
  exact m.2 ((mem_filter.mp u).2 T (mem_filter.mp h).1 m.1)

theorem below (h : T ∈ P.K) (i : v ∈ T) :
    P.credit v = depth P.L P.y T v := by
  unfold credit depth
  congr 1
  ext S
  rw [mem_filter,mem_filter]
  constructor
  · rintro ⟨m,j⟩
    obtain ⟨R,a,b⟩ := P.under m
    have k := unique_kid P.lm a h ⟨v,mem_inter.mpr ⟨b.1 j,i⟩⟩
    subst R
    exact ⟨mem_filter.mpr ⟨(mem_filter.mp (mem_sdiff.mp m).1).1,b⟩,j⟩
  exact fun k => ⟨P.buried h k.1,k.2⟩

theorem no_credit (k : ∀ T ∈ P.K, v ∉ T) : P.credit v = 0 := by
  have e : P.hidden.filter (fun S => v ∈ S) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro S m
    obtain ⟨s,i⟩ := mem_filter.mp m
    obtain ⟨T,h,u⟩ := P.under s
    exact k T h (u.1 i)
  simp [credit,e,mass]

theorem free (b : v ∈ P.B) : P.credit v = 0 :=
  P.no_credit (fun _ h => far_from (mem_filter.mp h).1 b)

theorem priced (a : onSet P.W P.q z) :
    fare P.y z = ∑ S ∈ P.F, (P.y S:ℝ) * hits z S := by
  rcases P.mode with ⟨h,_⟩|⟨h,_⟩
  · rw [F,h,all_inner P.lm,fare_eq P.lm]
  exact fare_inside P.lm h a

theorem main_in : P.main ⊆ P.F :=
  fun _ m => mem_filter.mpr (P.here m)

theorem step_bound (i : v ∈ P.W) (j : w ∈ P.W) (p : 0 < P.q (v,w)) :
    fare P.y (unit v w) ≤ (P.entryFee (P.proj v) (P.proj w):ℝ) + P.credit w := by
  rw [P.priced (unit_link i j (.inr p)).used,← sum_sdiff P.main_in,add_comm (∑ S ∈ P.F \ P.main, _)]
  apply add_le_add
  · unfold entryFee
    rw [Rat.cast_sum]
    apply sum_le_sum
    intro S m
    have a : S ∈ P.visible := mem_union_left _ m
    rw [unit_hits,Rat.cast_mul]
    simp [gate,P.port_iff a,entry,cross,apply_ite Rat.cast]
  unfold credit mass hidden
  rw [sum_filter,Rat.cast_sum]
  apply sum_le_sum
  intro S _
  rw [unit_hits,entry,cross]
  have b : 0 ≤ (P.y S:ℝ) := by exact_mod_cast P.lm.nn S
  by_cases g : w ∈ S <;> by_cases r : v ∈ S <;> simp [g,r,b]

end Multi.Site
