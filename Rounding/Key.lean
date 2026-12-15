import Rounding.Exposure
open Finset
open scoped Classical
noncomputable section
namespace Multi
variable {V : Type} [Fintype V] [DecidableEq V] {U S R T : Finset V}
  {A : Finset (Edge V)} {x : Weights V}

def properTight (U : Finset V) (x : Weights V) (S R : Finset V) :=
  tight U x R ∧ R ⊂ S

def child (U : Finset V) (x : Weights V) (S R : Finset V) :=
  properTight U x S R ∧ ∀ T, properTight U x S T → R ⊆ T → T ⊆ R

theorem find_child (r : properTight U x S R) : ∃ T, child U x S T ∧ R ⊆ T := by
  let F := univ.filter fun T => properTight U x S T ∧ R ⊆ T
  obtain ⟨T,m,k⟩ := exists_max_image F Finset.card
    ⟨R,mem_filter.mpr ⟨mem_univ _,r,Subset.refl _⟩⟩
  obtain ⟨p,i⟩ := (mem_filter.mp m).2
  refine ⟨T,⟨p,?_⟩,i⟩
  intro L h t
  have e := k L (mem_filter.mpr ⟨mem_univ _,h,Subset.trans i t⟩)
  by_contra b
  exact (card_lt_card (show T ⊂ L from ⟨t,b⟩)).not_ge e

theorem child_union (h : Adm A U x) (r : child U x S R) (t : child U x S T)
    (n : (R ∩ T).Nonempty) {a : V} (i : a ∈ T) (o : a ∉ R) :
    R ∪ T = S := by
  have u := (uncross h r.1.1 t.1.1 n).2.1
  have s : R ∪ T ⊆ S := union_subset r.1.2.1 t.1.2.1
  apply Subset.antisymm s
  by_contra b
  exact o (r.2 _ ⟨u,s,b⟩ subset_union_left (mem_union_right _ i))

def Key (U : Finset V) (x : Weights V) (S : Finset V) (a b : V) :=
  a ∈ S ∧ b ∈ S ∧ ∀ T, tight U x T → a ∈ T → b ∈ T → S ⊆ T

theorem by_children (h : Adm A U x) (s : tight U x S) {a b : V} (ha : a ∈ S) (hb : b ∈ S)
    (m : ∀ T, child U x S T → a ∈ T → b ∈ T → False) : Key U x S a b := by
  refine ⟨ha,hb,fun T t g k => ?_⟩
  by_contra n
  have z := (uncross h s t ⟨a,mem_inter.mpr ⟨ha,g⟩⟩).1
  have p : S ∩ T ⊂ S :=
    ⟨inter_subset_left,fun q => n (Subset.trans q inter_subset_right)⟩
  obtain ⟨L,l,i⟩ := find_child ⟨z,p⟩
  exact m _ l (i (mem_inter.mpr ⟨ha,g⟩)) (i (mem_inter.mpr ⟨hb,k⟩))

/-- Every tight set is the unique smallest tight set through some pair.
The two vertices may coincide. No cactus representation is used. -/
theorem key_exists (h : Adm A U x) (s : tight U x S) : ∃ a b, Key U x S a b := by
  by_cases has : ∃ R, child U x S R
  case neg =>
    obtain ⟨a,p⟩ := s.1.1
    exact ⟨a,a,by_children h s p p (fun T t _ _ => has ⟨T,t⟩)⟩
  obtain ⟨R,r⟩ := has
  obtain ⟨b,z⟩ := sdiff_nonempty.mpr r.1.2.2
  obtain ⟨hb,br⟩ := mem_sdiff.mp z
  by_cases e : ∃ T, child U x S T ∧ b ∈ T ∧ (R ∩ T).Nonempty
  case neg =>
    obtain ⟨a,i⟩ := r.1.1.1.1
    exact ⟨a,b,by_children h s (r.1.2.1 i) hb (fun T t m n =>
      e ⟨T,t,n,a,mem_inter.mpr ⟨i,m⟩⟩)⟩
  obtain ⟨T,t,bt,j⟩ := e
  have rt := child_union h r t j bt br
  obtain ⟨a,g⟩ := sdiff_nonempty.mpr t.1.2.2
  obtain ⟨ha,at'⟩ := mem_sdiff.mp g
  have ar : a ∈ R := (mem_union.mp (show a ∈ R ∪ T by rwa [rt])).resolve_right at'
  refine ⟨a,b,by_children h s ha hb ?_⟩
  intro W w aw bw
  have rw' := child_union h r w ⟨a,mem_inter.mpr ⟨ar,aw⟩⟩ bw br
  have tw := child_union h t w ⟨b,mem_inter.mpr ⟨bt,bw⟩⟩ aw at'
  exact no_three h s r.1.1 t.1.1 w.1.1 r.1.2 t.1.2 w.1.2 rt rw' tw

end Multi
