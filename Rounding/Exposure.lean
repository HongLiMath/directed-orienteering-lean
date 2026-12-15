import Rounding.Tight
open Finset
open scoped Classical
noncomputable section
namespace Multi
open Farkas
variable {V : Type} [Fintype V] [DecidableEq V]
  {A : Finset (Edge V)} {x : Weights V} {U S R T W : Finset V}

def ext (S P : Finset V) (e : Edge V) : ℝ :=
  (if e.1 ∉ S ∧ e.2 ∈ P then 1 else 0) + (if e.2 ∉ S ∧ e.1 ∈ P then 1 else 0)

def exit (S : Finset V) (e : Edge V) := entry S e.swap

theorem out_cap (h : circ x) (S : Finset V) : mix (exit S) x = cap x S := by
  rw [cut_balance h]
  simp [mix,exit,entry,cutOut,sum_filter,ite_mul]

omit [Fintype V] in
theorem ext_pair (h : R ⊆ S) (e : Edge V) :
    ext S (S \ R) e + entry R e = exit (S \ R) e + entry S e := by
  have l : e.1 ∈ R → e.1 ∈ S := fun z => h z
  have r : e.2 ∈ R → e.2 ∈ S := fun z => h z
  by_cases a : e.1 ∈ S <;> by_cases b : e.2 ∈ S <;> by_cases c : e.1 ∈ R <;>
    by_cases d : e.2 ∈ R <;> norm_num [ext,exit,entry,cross,a,b,c,d] <;> tauto

theorem exposed (h : Adm A U x) (s : tight U x S) (r : tight U x R) (m : R ⊂ S) :
    1 ≤ mix (ext S (S \ R)) x := by
  have n : (S \ R).Nonempty := sdiff_nonempty.mpr m.2
  have k := h.2.2.2 _ n (Subset.trans sdiff_subset s.1.2)
  have e : ext S (S \ R) + entry R = exit (S \ R) + entry S := funext (ext_pair m.1)
  have g := congrArg (fun f => mix f x) e
  dsimp only at g
  rw [mix_add_left,mix_add_left,cap_eq,cap_eq,out_cap h.2.2.1,s.2,r.2] at g
  linarith

omit [Fintype V] in
theorem exterior_bound {a b : V} (ab : R ∪ T = S) (ac : R ∪ W = S) (bc : T ∪ W = S) :
    (if a ∉ S ∧ b ∈ S \ R then (1:ℝ) else 0) +
    (if a ∉ S ∧ b ∈ S \ T then 1 else 0) +
    (if a ∉ S ∧ b ∈ S \ W then 1 else 0) ≤ (if a ∉ S ∧ b ∈ S then 1 else 0) := by
  by_cases i : a ∈ S
  · simp [i]
  by_cases j : b ∈ S
  case neg => simp [i,j]
  have q := mem_union.mp (show b ∈ R ∪ T from ab.symm ▸ j)
  have p := mem_union.mp (show b ∈ R ∪ W from ac.symm ▸ j)
  have r := mem_union.mp (show b ∈ T ∪ W from bc.symm ▸ j)
  by_cases l : b ∈ R <;> by_cases m : b ∈ T <;> by_cases n : b ∈ W <;>
    norm_num [i,j,l,m,n] <;> tauto

/-- Three proper tight subsets of the same tight cut cannot have
pairwise union equal to the full cut. -/
theorem no_three (h : Adm A U x) (s : tight U x S)
    (r : tight U x R) (t : tight U x T) (w : tight U x W)
    (rs : R ⊂ S) (ts : T ⊂ S) (ws : W ⊂ S)
    (ab : R ∪ T = S) (ac : R ∪ W = S) (bc : T ∪ W = S) : False := by
  have k : mix (ext S (S \ R) + ext S (S \ T) + ext S (S \ W)) x ≤
      mix (entry S + exit S) x := by
    apply mix_mono h.1
    intro e _
    have k (a b : V) : entry S (a,b) = if a ∉ S ∧ b ∈ S then 1 else 0 := by
      by_cases i : a ∈ S <;> by_cases j : b ∈ S <;> simp [i,j,entry,cross]
    rcases e with ⟨v,w⟩
    simp only [Pi.add_apply,ext,exit,Prod.swap_prod_mk,k]
    refine le_trans (le_of_eq ?_) (add_le_add
      (exterior_bound (a:=v) (b:=w) ab ac bc)
      (exterior_bound (a:=w) (b:=v) ab ac bc))
    abel
  rw [mix_add_left,mix_add_left,mix_add_left,cap_eq,out_cap h.2.2.1,s.2] at k
  linarith [exposed h s r rs,exposed h s t ts,exposed h s w ws]

end Multi
