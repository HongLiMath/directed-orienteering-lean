import Labeled.Depth
open Finset
open scoped Classical
noncomputable section
namespace Multi.Core
open PathTSP.Exact
variable {X I : Type} [Fintype X] [DecidableEq X] [DecidableEq I]
  {C : Core X I} {u v : X} {S T : Finset X} {i : I}
  {H : Finset (Block X)} {A : Block X}

def forced (C : Core X I) (e : Edge X) :=
  if C.depth e.1 < C.depth e.2 then C.flow e else 0
def allowed (C : Core X I) (e : Edge X) :=
  if C.depth e.1 ≤ C.depth e.2 then C.flow e else 0
def need (C : Core X I) (S : Finset X) (e : Edge X) :=
  if cross S e then vector C.forced e else 0
def offer (C : Core X I) (S : Finset X) (e : Edge X) :=
  if cross S e.swap then vector C.allowed e else 0
def takeIn (C : Core X I) (S : Finset X) (e : Edge X) :=
  if cross S e then vector C.flow e else 0

omit [DecidableEq I] in
theorem Sound.nonneg (h : C.Sound) (e : Edge X) : 0 ≤ C.flow e :=
  Rat.cast_nonneg.mp (h.feasible.1 e)

theorem Sound.bounds (h : C.Sound) (e : Edge X) :
    0 ≤ C.forced e ∧ C.forced e ≤ C.allowed e ∧ C.allowed e ≤ C.flow e := by
  have k := h.nonneg e
  unfold forced allowed
  split_ifs <;> exact ⟨by linarith,by linarith,by linarith⟩

theorem Sound.offer_nn (h : C.Sound) (S : Finset X) (e : Edge X) : 0 ≤ C.offer S e := by
  unfold offer
  split
  · exact Rat.cast_nonneg.mpr ((h.bounds e).1.trans (h.bounds e).2.1)
  exact le_rfl

omit [DecidableEq I] in
theorem Sound.take_nn (h : C.Sound) (S : Finset X) (e : Edge X) : 0 ≤ C.takeIn S e := by
  unfold takeIn
  split
  · exact h.feasible.1 _
  exact le_rfl

omit [DecidableEq X] [DecidableEq I] in
theorem intake (C : Core X I) (S : Finset X) :
    ∑ e, C.takeIn S e = cap (vector C.flow) S := by
  rw [cap,cutIn,sum_filter];rfl

theorem Sound.point (h : C.Sound) (a : S ⊆ T)
    (b : ∀ x ∈ S, ∀ y ∈ T, C.depth x ≤ C.depth y) (e : Edge X) :
    C.need S e + C.takeIn (T \ S) e ≤ C.offer S e + C.takeIn T e := by
  by_cases m : e.2 ∈ S
  · have j : ¬cross (T \ S) e := fun q => (mem_sdiff.mp q.2).2 m
    rw [takeIn,if_neg j,add_zero]
    apply le_add_of_nonneg_of_le (h.offer_nn S e)
    by_cases n : e.1 ∈ T
    · have d := (b _ m _ n).not_gt
      have l : C.need S e = 0 := by simp [need,forced,vector,d]
      rw [l]
      exact h.take_nn T e
    rw [takeIn,if_pos (show cross T e from ⟨n,a m⟩)]
    unfold need
    split
    · exact Rat.cast_le.mpr ((h.bounds e).2.1.trans (h.bounds e).2.2)
    exact h.feasible.1 _
  have j : ¬cross S e := fun q => m q.2
  rw [need,if_neg j,zero_add]
  by_cases c : cross (T \ S) e
  · rw [takeIn,if_pos c]
    have f := (mem_sdiff.mp c.2).1
    by_cases n : e.1 ∈ T
    · have o : e.1 ∈ S := by
        by_contra z
        exact c.1 (mem_sdiff.mpr ⟨n,z⟩)
      apply le_add_of_le_of_nonneg _ (h.take_nn T e)
      rw [offer,if_pos (show cross S e.swap from ⟨m,o⟩)]
      simp only [vector,allowed,if_pos (b _ o _ f),le_refl]
    exact le_add_of_nonneg_of_le (h.offer_nn S e) (by
      rw [takeIn,if_pos (show cross T e from ⟨n,f⟩)])
  rw [takeIn,if_neg c]
  exact add_nonneg (h.offer_nn S e) (h.take_nn T e)

theorem Sound.one_stratum (h : C.Sound) (a : S ⊆ C.clients)
    (k : ∀ u ∈ S, ∀ v ∈ S, C.depth u = C.depth v) :
    ∑ e, C.need S e ≤ ∑ e, C.offer S e := by
  by_cases m : S.Nonempty
  swap
  · simp [not_nonempty_iff_eq_empty.mp m,need,offer,cross]
  obtain ⟨u,r⟩ := m
  rcases h.layer u with j|⟨i,d,⟨x,t⟩,l,p⟩
  · apply sum_le_sum
    intro e _
    have z : C.need S e = 0 := by
      unfold need
      split
      · next v =>
        have q : C.depth e.2 ≤ C.depth e.1 := (k _ v.2 _ r).le.trans (j _)
        simp [vector,forced,q.not_gt]
      rfl
    rw [z]
    exact h.offer_nn _ _
  have b : S ⊆ C.part i := fun v g => l v (k _ g _ r)
  have f := h.subcuts i d (C.part i \ S) sdiff_subset
    ⟨x,mem_sdiff.mpr ⟨(mem_inter.mp t).2,fun o =>
      (mem_sdiff.mp (a o)).2 (mem_inter.mp t).1⟩⟩
  have c := sum_le_sum (s:=univ) (fun e _ =>
    h.point b (fun v g y n => (k _ g _ r).le.trans (p y n)) e)
  rw [sum_add_distrib,sum_add_distrib,intake,intake,(h.active i d).2] at c
  exact le_of_add_le_add_right ((add_le_add le_rfl f).trans c)

end Multi.Core
