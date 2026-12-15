import Growth.Tiling
open Finset
open scoped Classical
noncomputable section
namespace Multi.Core

variable {X I : Type} [Fintype X] [DecidableEq X] [DecidableEq I]
  (C : Core X I) {H : Finset (Block X)} {S T : Finset X} {A : Block X}

omit [DecidableEq I] in
theorem budget_union (S T : Finset X) : C.budget (S ∪ T) =
    C.budget S + C.budget T - C.budget (S ∩ T) :=
  eq_sub_of_add_eq sum_union_inter

omit [DecidableEq I] in
theorem budget_diff (S T : Finset X) :
    C.budget (S \ T) = C.budget S - C.budget (S ∩ T) := by
  have d := sum_sdiff (f:=C.pay) (show S ∩ T ⊆ S from inter_subset_left)
  have e : S \ (S ∩ T) = S \ T := by ext i;simp
  rw [e] at d
  exact eq_sub_of_add_eq d

omit [Fintype X] [DecidableEq I] in
theorem volume_diff (S T : Finset X) :
    C.volume (S \ T) = C.volume S - C.volume (S ∩ T) := by
  have d := sum_sdiff (f:=C.weight) (show S ∩ T ⊆ S from inter_subset_left)
  have e : S \ (S ∩ T) = S \ T := by ext i;simp
  rw [e] at d
  exact eq_sub_of_add_eq d

theorem budget_mono (h : C.Sound) (i : S ⊆ T) : C.budget S ≤ C.budget T :=
  sum_le_sum_of_subset_of_nonneg i (fun x _ _ => C.pay_nn h x)

theorem vol_mono (h : C.Sound) (i : S ⊆ T) : C.volume S ≤ C.volume T :=
  sum_le_sum_of_subset_of_nonneg i (fun x _ _ => C.weight_nn h x)

theorem budget_nn (h : C.Sound) (S : Finset X) : 0 ≤ C.budget S :=
  sum_nonneg fun x _ => C.pay_nn h x

theorem volume_nn (h : C.Sound) (S : Finset X) : 0 ≤ C.volume S :=
  sum_nonneg fun x _ => C.weight_nn h x

theorem floor_le (h : C.Sound) (a : S.Nonempty) : C.floorPay ≤ C.budget S := by
  obtain ⟨x,i⟩ := a
  exact (C.pay_le h x).trans (single_le_sum (fun v _ => C.pay_nn h v) i)

omit [DecidableEq I] in
theorem area_budget (d : Separate H) :
    C.budget (area H) = ∑ B ∈ H, C.budget B.nodes := d.sum C.pay

omit [DecidableEq I] in
theorem area_volume (d : Separate H) :
    C.volume (area H) = ∑ B ∈ H, C.volume B.nodes := d.sum C.weight

omit [DecidableEq I] in
theorem area_overlaps (d : Separate H) (S : Finset X) :
    C.budget (S ∩ area H) = ∑ B ∈ H, C.budget (S ∩ B.nodes) := by
  have e := d.sum fun v => if v ∈ S then C.pay v else 0
  have k (T : Finset X) : (∑ v ∈ T, if v ∈ S then C.pay v else 0) = C.budget (S ∩ T) := by
    have g : T.filter (· ∈ S) = S ∩ T := by ext i;simp [and_comm]
    rw [← sum_filter,g]
    rfl
  simpa only [k] using e

theorem outside (d : Separate H) (m : S ⊆ area H) (j : A ∈ H) :
    C.budget (S \ A.nodes) = ∑ B ∈ H.erase A, C.budget (S ∩ B.nodes) := by
  rw [budget_diff]
  have e := C.area_overlaps d S
  rw [inter_eq_left.mpr m,← add_sum_erase _ _ j] at e
  linarith

end Multi.Core
