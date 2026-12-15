import Labeled.Demand
import Labeled.Hoffman
open Finset
open scoped Classical
noncomputable section
namespace Multi.Core
open PathTSP.Exact
variable {X I : Type} [Fintype X] [DecidableEq X] [DecidableEq I]
  {C : Core X I} {u v : X} {S T : Finset X} {i : I}
  {H : Finset (Block X)} {A : Block X}

def leaves (H : Finset (Block X)) (e : Edge X) := ∃ A ∈ H, cross A.nodes e.swap

def relay (C : Core X I) (H : Finset (Block X)) : Lab X (Edge X ⊕ Edge X) where
  atEdge := Sum.elim id id
  lo := Sum.elim C.forced fun _ => 0
  hi := Sum.elim C.allowed fun e => if e.1 ∈ C.depots then ∑ f, C.flow f else 0
  price := Sum.elim (fun e => if leaves H e then 1 else 0) fun _ => 0

theorem Sound.relay_valid (h : C.Sound) (H : Finset (Block X)) : (C.relay H).Sane := by
  constructor <;> rintro (e|e)
  · exact (h.bounds e).1
  · exact le_rfl
  · exact (h.bounds e).2.1
  change (0:ℚ) ≤ if e.1 ∈ C.depots then ∑ f, C.flow f else 0
  split
  · exact sum_nonneg fun i _ => h.nonneg i
  exact le_rfl

theorem relay_in (C : Core X I) (H : Finset (Block X)) (S : Finset X) :
    (C.relay H).inMass (vector (C.relay H).lo) S = ∑ e, C.need S e := by
  simp [Lab.inMass,relay,Fintype.sum_sum_type,vector,need]

theorem relay_out (C : Core X I) (H : Finset (Block X)) (S : Finset X) :
    (C.relay H).outMass (vector (C.relay H).hi) S =
      (∑ e, C.offer S e) + ∑ e : Edge X,
        if cross S e.swap ∧ e.1 ∈ C.depots then ∑ f, vector C.flow f else 0 := by
  simp [Lab.outMass,relay,Fintype.sum_sum_type,vector,offer,ite_and]
  apply sum_congr rfl
  intro e _
  split_ifs <;> simp

theorem Sound.relay_cut (h : C.Sound) (H : Finset (Block X)) : (C.relay H).cut_ok := by
  intro S
  rw [relay_in,relay_out]
  have n := sum_nonneg (s:=univ) fun e _ => h.feasible.1 e
  have pos (e : Edge X) :
      0 ≤ if cross S e.swap ∧ e.1 ∈ C.depots then ∑ f, vector C.flow f else 0 := by
    split
    · exact n
    exact le_rfl
  by_cases a : S ⊆ C.clients
  · exact le_add_of_le_of_nonneg (h.demand a) (sum_nonneg fun i _ => pos i)
  by_cases b : S = univ
  · simp [need,offer,b,cross]
  obtain ⟨v,p,q⟩ := not_subset.mp a
  have d : v ∈ C.depots := by simpa [clients] using q
  obtain ⟨u,_,j⟩ := not_subset.mp (show ¬univ ⊆ S from fun k => b (Subset.antisymm
    (subset_univ _) k))
  apply le_add_of_nonneg_of_le (sum_nonneg fun e _ => h.offer_nn S e)
  apply le_trans (b:=∑ f, vector C.flow f)
  · apply sum_le_sum
    intro e _
    unfold need
    split
    · exact Rat.cast_le.mpr ((h.bounds e).2.1.trans (h.bounds e).2.2)
    exact h.feasible.1 _
  have z := single_le_sum (fun e (_ : e ∈ univ) => pos e) (mem_univ (v,u))
  rw [if_pos (show cross S (v,u).swap ∧ v ∈ C.depots from ⟨⟨j,p⟩,d⟩)] at z
  exact z

theorem Sound.relay_min (h : C.Sound) (H : Finset (Block X)) :
    (C.relay H).Matched (vector (C.relay H).solve) :=
  Lab.solve_ok (h.relay_valid H) (Lab.hoffman (h.relay_valid H) (h.relay_cut H))

omit [DecidableEq I] in
theorem relay_sign (H : Finset (Block X)) {e : Edge X}
    (t : C.Tiling H) (i : A ∈ H) (p : e.1 ∈ A.nodes) :
    leaves H e ↔ e.2 ∉ A.nodes := by
  constructor
  · rintro ⟨B,m,n,q⟩
    exact (t.sep B m A i ⟨e.1,mem_inter.mpr ⟨q,p⟩⟩) ▸ (show e.2 ∉ B.nodes from n)
  intro k
  exact ⟨A,i,k,p⟩

end Multi.Core
