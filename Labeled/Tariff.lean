import Labeled.Cancel
import Labeled.Track
open Finset
open scoped Classical
noncomputable section
namespace Multi.Core
open PathTSP.Exact
variable {X I : Type} [Fintype X] [DecidableEq X] [DecidableEq I]
  {C : Core X I} {u v : X} {S T : Finset X} {i : I}
  {H : Finset (Block X)} {A : Block X}

def tariff (C : Core X I) (e : Edge X) := ∑ i ∈ C.index,
  if cross (C.part i) e then C.price i else 0

omit [DecidableEq I] in
theorem Sound.tariff_nn (h : C.Sound) (e : Edge X) : 0 ≤ C.tariff e := by
  apply sum_nonneg
  intro i m
  split
  · exact h.nn _ m
  exact le_rfl

omit [DecidableEq X] [DecidableEq I] in
theorem cost_tariff (C : Core X I) (z : Copies X) :
    C.cost z = ∑ e, C.tariff e * (z e:ℚ) := by
  simp only [cost,visitsIn,cutIn,sum_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_zero,
    tariff,mul_sum,sum_mul,mul_ite,ite_mul,zero_mul,mul_zero]
  rw [sum_comm]

omit [DecidableEq I] in
theorem Sound.tariff_total (h : C.Sound) :
    (∑ e, C.tariff e * C.flow e) = C.full := by
  simp only [tariff,sum_mul,ite_mul,zero_mul,full]
  rw [sum_comm]
  apply sum_congr rfl
  intro i m
  have u : ∑ e ∈ cutIn (C.part i), C.flow e = 1 := by
    apply Rat.cast_injective (α:=ℝ)
    rw [Rat.cast_sum,Rat.cast_one]
    exact (h.active i m).2
  rw [← sum_filter,← mul_sum]
  change C.price i * (∑ e ∈ cutIn (C.part i), C.flow e) = C.price i
  rw [u,mul_one]

omit [DecidableEq I] in
theorem Sound.tariff_local (h : C.Sound) {e : Edge X} (j : C.Local S)
    (a : e.1 ∈ S) (b : e.2 ∈ S) (n : e.1 ≠ e.2) :
    C.tariff e = C.weight e.2 := by
  unfold tariff weight loose
  rw [sum_filter]
  apply sum_congr rfl
  intro i m
  by_cases k : (C.depots ∩ C.part i).Nonempty
  · have p := j.2 _ m k _ a _ b
    simp [k,cross,p]
  obtain ⟨u,d⟩ := card_eq_one.mp (h.backbone i (mem_filter.mpr ⟨m,k⟩))
  rw [if_pos k]
  by_cases z : e.2 = u
  · simp [cross,d,z,show e.1 ≠ u from fun c => n (c.trans z.symm)]
  simp [cross,d,z]

omit [DecidableEq I] in
theorem Sound.singleton_mass (h : C.Sound) (u : X) (k : 0 < C.weight u) :
    inflow id C.flow u = 1 := by
  have m : ∃ i ∈ C.loose, u ∈ C.part i := by
    by_contra! b
    have z : C.weight u = 0 := sum_eq_zero fun i m => if_neg (b _ m)
    exact k.ne' z
  obtain ⟨i,a,p⟩ := m
  obtain ⟨v,l⟩ := card_eq_one.mp (h.backbone i a)
  rw [l,mem_singleton] at p
  subst v
  have f := (h.active i (mem_filter.mp a).1).2
  rw [l,cap,cutIn,sum_filter] at f
  apply Rat.cast_injective (α:=ℝ)
  rw [Rat.cast_one,← f,inflow,atPoint,Rat.cast_sum]
  apply sum_congr rfl
  rintro ⟨s,t⟩ _
  by_cases e : t=u <;> by_cases r : s=u <;> simp [vector,cross,e,r,h.loopless]

end Multi.Core
