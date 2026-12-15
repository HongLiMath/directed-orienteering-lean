import Growth.Stage
/-! The reserve of each temporary group pays for its cheap outgoing
circuit. A group not yet rooted retains one maximum initial slack. -/
open Finset
open scoped Classical
noncomputable section
namespace Multi.Stage
variable {X I : Type} [Fintype X] [DecidableEq X] [DecidableEq I]
  (P : Stage X I) [P.Valid] {R : Finset (Block X)} {D : Block X} {S T : Finset X}

def spent (R : Finset (Block X)) (S : Finset X) :=
  ∑ A ∈ touch R S, P.C.cost A.arcs

def bank (S : Finset X) :=
  ∑ A ∈ touch P.H S, P.score A.nodes

structure Funded (P : Stage X I) (R : Finset (Block X)) : Prop where
  included : R ⊆ P.U
  safe : ∀ T, Whole (P.team R) T → P.spent R T ≤ P.bank T
  keep : ∀ T, Whole (P.team R) T → T ⊆ P.C.clients → Disjoint T P.G.ground →
    P.spent R T + P.score T ≤ P.bank T

theorem bank_nn (T : Finset X) : 0 ≤ P.bank T := sum_nonneg fun _ _ => P.score_nn _

theorem empty_spent (S : Finset X) : P.spent ∅ S = 0 := by
  unfold spent touch
  rw [filter_empty,sum_empty]

theorem finite_bound {Y : Type} (f : Y → ℚ) (h : ∀ y, 0 ≤ f y)
    {W : Finset Y} {y : Y} (p : y ∈ W) : f y ≤ ∑ v ∈ W, f v :=
  single_le_sum (fun u _ => h u) p

theorem each_bank (S : Finset X) (B : Block X) (m : B ∈ touch P.H S) :
    P.score B.nodes ≤ P.bank S := by
  exact finite_bound (Y:=Block X) (fun B => P.score B.nodes)
    (fun B => P.score_nn B.nodes) m

theorem old_bank (S : Finset X) (A : Block X) (m : A ∈ touch P.J S) :
    P.C.slack A ≤ P.bank S := by
  obtain ⟨i,v,e⟩ := mem_filter.mp m
  obtain ⟨k,j⟩ := mem_inter.mp e
  obtain ⟨B,b,t⟩ := P.cur.find ((P.init.ready A i).internal.1 j)
  have q := P.each_bank S B (mem_filter.mpr ⟨b,v,mem_inter.mpr ⟨k,t⟩⟩)
  have r : A ∈ touch P.J B.nodes := mem_filter.mpr ⟨i,v,mem_inter.mpr ⟨t,j⟩⟩
  exact le_trans (b:=P.score B.nodes) (le_high P.C.slack r) q

theorem score_le_bank (S : Finset X) : P.score S ≤ P.bank S :=
  high_cut (F:=touch P.J S) (f:=P.C.slack) (P.bank_nn S) (P.old_bank S)

theorem base : P.Funded ∅ := by
  constructor
  · exact empty_subset _
  · intro T _
    rw [P.empty_spent]
    exact P.bank_nn T
  intro T _ _ _
  rw [P.empty_spent,zero_add]
  exact P.score_le_bank T

theorem bill_cut (h : Whole (P.team R) S) (k : S ⊆ T) :
    P.bank T = P.bank S + P.bank (T \ S) ∧
    P.spent R T = P.spent R S + P.spent R (T \ S) :=
  ⟨(P.left h).sum_split k _,(P.aux h).sum_split k _⟩

theorem spend_more (n : D ∉ R) (i : (T ∩ D.nodes).Nonempty) :
    P.spent (insert D R) T = P.C.cost D.arcs + P.spent R T := by
  have e : touch (insert D R) T = insert D (touch R T) := by
    simp [touch,filter_insert,i]
  rw [spent,e,sum_insert (show D ∉ touch R T from fun j => n (mem_filter.mp j).1)];rfl

theorem spend_same (i : ¬ (T ∩ D.nodes).Nonempty) :
    P.spent (insert D R) T = P.spent R T := by
  simp [spent,touch,filter_insert,i]

theorem add_whole (h : Whole (P.team (insert D R)) T) : Whole (P.team R) T :=
  h.sub (union_subset_union (Subset.refl _) (subset_insert _ _))

variable {P}

theorem Winner.fresh (w : P.Winner R S) (j : D ∈ P.cheap S) : D ∉ R := by
  intro k
  obtain ⟨_,⟨m,v,p⟩,_⟩ := mem_filter.mp j
  exact (mem_sdiff.mp p).2 ((P.aux w.whole) _ k (by rwa [inter_comm]) (mem_sdiff.mp p).1)

theorem Winner.cross (w : P.Winner R S) (j : D ∈ P.cheap S)
    (h : Whole (P.team (insert D R)) T) (i : (T ∩ D.nodes).Nonempty) :
    S ⊆ T ∧ (T \ S).Nonempty := by
  obtain ⟨_,⟨⟨u,m⟩,v,p⟩,_⟩ := mem_filter.mp j
  have g := (P.aux h) _ (mem_insert_self ..) i
  refine ⟨?_,v,mem_sdiff.mpr ⟨g (mem_sdiff.mp p).1,(mem_sdiff.mp p).2⟩⟩
  obtain ⟨x,_,rfl⟩ := w.source
  have r := (P.add_whole h).reach_in (g (mem_inter.mp m).1)
  rwa [same_reach (mem_inter.mp m).2] at r

theorem Winner.survives (w : P.Winner R S) (h : Whole (P.team R) T)
    (i : (T \ S).Nonempty) (a : T ⊆ P.C.clients) (o : Disjoint T P.G.ground) :
    P.score T ≤ P.score (T \ S) := by
  obtain ⟨v,j⟩ := i
  have g := (h.diff w.whole).reach_in j
  have m : reach (P.team R) v ∈ P.free R :=
    mem_filter.mpr ⟨mem_image_of_mem _ (a (mem_sdiff.mp j).1),
      o.mono_left (Subset.trans g sdiff_subset)⟩
  have k := (w.least _ m).trans (P.score_mono g)
  apply high_cut (P.score_nn _)
  intro A y
  obtain ⟨b,u,q⟩ := mem_filter.mp y
  obtain ⟨r,s⟩ := mem_inter.mp q
  by_cases p : u ∈ S
  · exact le_trans (le_high _ (mem_filter.mpr ⟨b,u,mem_inter.mpr ⟨p,s⟩⟩)) k
  exact le_high _ (mem_filter.mpr ⟨b,u,mem_inter.mpr ⟨mem_sdiff.mpr ⟨r,p⟩,s⟩⟩)

end Multi.Stage
