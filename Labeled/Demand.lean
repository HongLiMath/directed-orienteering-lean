import Labeled.Stratum
open Finset
open scoped Classical
noncomputable section
namespace Multi.Core
open PathTSP.Exact
variable {X I : Type} [Fintype X] [DecidableEq X] [DecidableEq I]
  {C : Core X I} {u v : X} {S T : Finset X} {i : I}
  {H : Finset (Block X)} {A : Block X}

def sliceAt (C : Core X I) (S : Finset X) (r : ℕ) := S.filter fun x => C.depth x = r

theorem slice_point (C : Core X I) (S : Finset X) (e : Edge X) (r : ℕ) :
    C.need (C.sliceAt S r) e - C.offer (C.sliceAt S r) e =
    (if C.depth e.2 = r then C.need S e else 0) -
    (if C.depth e.1 = r then C.offer S e else 0) +
    (if e.1 ∈ S ∧ e.2 ∈ S ∧ C.depth e.1 < C.depth e.2 then
      (if C.depth e.2 = r then vector C.flow e else 0) -
      (if C.depth e.1 = r then vector C.flow e else 0) else 0) := by
  simp only [need,offer,cross,sliceAt,mem_filter,Prod.fst_swap,Prod.snd_swap,vector,
    forced,allowed]
  rcases lt_trichotomy (C.depth e.1) (C.depth e.2) with b|b|b
  · simp only [if_pos b,if_pos b.le]
    by_cases i : e.1 ∈ S <;> by_cases j : e.2 ∈ S <;>
      by_cases a : C.depth e.1 = r <;> by_cases d : C.depth e.2 = r <;>
        simp [i,j,a,d,b] <;> omega
  · simp [b]
    by_cases j : e.2 ∈ S <;> by_cases a : C.depth e.2 = r <;> simp [j,a]
  simp [b.not_ge,b.not_gt]

theorem demand_sum (C : Core X I) (S : Finset X) (e : Edge X) :
    ∑ r ∈ univ.image C.depth, (C.need (C.sliceAt S r) e - C.offer (C.sliceAt S r) e) =
      C.need S e - C.offer S e := by
  have m (v : X) : C.depth v ∈ univ.image C.depth := mem_image_of_mem _ (mem_univ _)
  simp only [slice_point,sum_add_distrib,sum_sub_distrib,sum_ite_eq,if_pos (m _)]
  split <;> simp [sum_sub_distrib,m]

theorem Sound.demand (h : C.Sound) (a : S ⊆ C.clients) :
    ∑ e, C.need S e ≤ ∑ e, C.offer S e := by
  rw [← sub_nonpos,← sum_sub_distrib]
  simp_rw [← demand_sum C S]
  rw [sum_comm]
  apply sum_nonpos
  intro r _
  rw [sum_sub_distrib,sub_nonpos]
  exact h.one_stratum (Subset.trans (filter_subset _ _) a)
    (fun _ b _ c => (mem_filter.mp b).2.trans (mem_filter.mp c).2.symm)

end Multi.Core
