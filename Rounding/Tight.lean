import Rounding.Dual

/-! Submodularity, and equalities on all positive support arcs. -/
open Finset
open scoped Classical
noncomputable section
namespace Multi
open Farkas
variable {V : Type} [Fintype V] [DecidableEq V]
  {A : Finset (Edge V)} {x : Weights V} {U S T : Finset V}

omit [Fintype V] in
theorem cross_submod (S T : Finset V) (e : Edge V) :
    entry (S ∩ T) e + entry (S ∪ T) e ≤ entry S e + entry T e := by
  classical
  by_cases a : e.1 ∈ S <;> by_cases b : e.2 ∈ S <;>
    by_cases c : e.1 ∈ T <;> by_cases d : e.2 ∈ T <;> norm_num [entry,cross,a,b,c,d]

omit [DecidableEq V] in
theorem mix_add_left (f g x : Weights V) :
    mix (f+g) x = mix f x + mix g x := by simp [mix,add_mul,sum_add_distrib]

omit [DecidableEq V] in
theorem mix_mono {f g : Weights V} (p : ∀ e, 0 ≤ x e)
    (l : ∀ e, 0 < x e → f e ≤ g e) : mix f x ≤ mix g x := by
  apply sum_le_sum
  intro e _
  rcases (p e).eq_or_lt with z|u
  · rw [← z,mul_zero,mul_zero]
  exact mul_le_mul_of_nonneg_right (l e u) u.le

omit [DecidableEq V] in
theorem support_eq {f g : Weights V} (p : ∀ e, 0 ≤ x e)
    (l : ∀ e, 0 < x e → f e ≤ g e) (k : mix f x = mix g x) :
    ∀ e, 0 < x e → f e = g e := by
  intro e t
  by_contra wrong
  have b : mix f x < mix g x := by
    unfold mix
    refine sum_lt_sum ?_ ⟨e,mem_univ _,mul_lt_mul_of_pos_right ((l e t).lt_of_ne wrong) t⟩
    intro i _
    rcases (p i).eq_or_lt with z|u
    · rw [← z,mul_zero,mul_zero]
    exact mul_le_mul_of_nonneg_right (l i u) u.le
  exact b.ne k

theorem uncross (h : Adm A U x) (s : tight U x S) (t : tight U x T)
    (n : (S ∩ T).Nonempty) :
    tight U x (S ∩ T) ∧ tight U x (S ∪ T) ∧
    ∀ e, 0 < x e → entry (S ∩ T) e + entry (S ∪ T) e = entry S e + entry T e := by
  have a : clientSide U (S ∩ T) := ⟨n,Subset.trans inter_subset_left s.1.2⟩
  have b : clientSide U (S ∪ T) :=
    ⟨s.1.1.mono subset_union_left,union_subset s.1.2 t.1.2⟩
  let f := entry (S ∩ T) + entry (S ∪ T)
  let g := entry S + entry T
  have q : ∀ e, 0 < x e → f e ≤ g e := fun e _ => cross_submod S T e
  have j := mix_mono h.1 q
  have i := h.2.2.2 _ a.1 a.2
  have u := h.2.2.2 _ b.1 b.2
  have m : mix f x = cap x (S ∩ T) + cap x (S ∪ T) := by
    unfold f
    rw [mix_add_left,cap_eq,cap_eq]
  have r : mix g x = cap x S + cap x T := by
    unfold g
    rw [mix_add_left,cap_eq,cap_eq]
  have eq : mix f x = mix g x := by linarith [s.2,t.2]
  exact ⟨⟨a,by linarith [s.2,t.2]⟩,⟨b,by linarith [s.2,t.2]⟩,support_eq h.1 q eq⟩

/-- A directed graph is strongly connected precisely when no proper
nonempty vertex subset has zero indegree from its complement. -/
def Strong (x : Weights V) (S : Finset V) :=
  ∀ T : Finset V, T.Nonempty → T ⊂ S →
    ∃ e, 0 < x e ∧ e.1 ∈ S ∧ cross T e

theorem source_component (h : Adm A U x) (s : tight U x S) (k : ¬Strong x S) :
    ∃ T, T ⊂ S ∧ tight U x T ∧ ∀ e, 0 < x e → entry T e = entry S e := by
  unfold Strong at k
  push_neg at k
  obtain ⟨T,n,t,b⟩ := k
  have u : T ⊆ U := Subset.trans t.1 s.1.2
  have g (e) (p : 0 < x e) : entry T e ≤ entry S e := by
    by_cases c : cross T e
    · have l : cross S e := ⟨fun m => b e p m c,t.1 c.2⟩
      simp [entry,c,l]
    rw [entry,if_neg c,entry]
    split <;> simp
  have l := mix_mono h.1 g
  have eq : mix (entry T) x = mix (entry S) x := by
    apply le_antisymm l
    rw [cap_eq,cap_eq,s.2]
    exact h.2.2.2 _ n u
  refine ⟨T,t,⟨⟨n,u⟩,?_⟩,support_eq h.1 g eq⟩
  rw [← cap_eq,eq,cap_eq,s.2]

end Multi
