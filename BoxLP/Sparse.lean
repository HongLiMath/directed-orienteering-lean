import BoxLP.Cap
import DirectedOP.LPReduction

/-! Connecting sparse parallel rational entries to full real matrices. -/
open Finset
open scoped Classical
noncomputable section
namespace DirectedOP.MD
open Multi Circle
variable {V : Type} [DecidableEq V] [Fintype V]

def active (vs : List V) := vs.toFinset ×ˢ vs.toFinset
def clients (vs D : List V) := vs.toFinset \ D.toFinset

def coeffs (c : V → V → ℚ) : Weights V := fun e => c e.1 e.2
def Represents (F : Flow V) (x : Weights V) :=
  ∀ c : V → V → ℚ, (integral c F:ℝ) = PathTSP.cost (coeffs c) x

def collectFlow : Flow V → Weights V
  | [] => 0
  | a::as => fun e => (if e = a.1 then (a.2 : ℝ) else 0) + collectFlow as e

theorem collect_rep (F : Flow V) : Represents F (collectFlow F) := by
  intro c
  induction F with
  | nil => simp [collectFlow,integral,total,PathTSP.cost]
  | cons a as ih =>
    change (↑(a.2 * c a.1.1 a.1.2 + integral c as) : ℝ) = _
    rw [Rat.cast_add,Rat.cast_mul,ih]
    simp only [collectFlow,PathTSP.cost,mul_add,sum_add_distrib,mul_ite,mul_zero,
      sum_ite_eq',mem_univ,if_true,coeffs]
    ring

variable {F : Flow V} {x : Weights V} {vs D : List V}
omit [Fintype V] in
theorem collected (h : ∀ a ∈ F, allowed vs a.1 ∧ 0 ≤ a.2) :
    (∀ e, 0 ≤ collectFlow F e) ∧ (∀ e, e ∉ active vs → collectFlow F e = 0) := by
  induction F with
  | nil => simp [collectFlow]
  | cons a as ih =>
    obtain ⟨m,p⟩ := h a (.head _)
    obtain ⟨t,b⟩ := ih (fun u hu => h u (.tail _ hu))
    have i : a.1 ∈ active vs := by simpa [active,allowed] using m
    refine ⟨fun e => add_nonneg ?_ (t e),fun e n => ?_⟩
    · split
      · exact_mod_cast p
      exact le_rfl
    have g : e ≠ a.1 := fun f => n (f.symm ▸ i)
    simp [collectFlow,g,b e n]

theorem Represents.incoming (h : Represents F x) (S : List V) :
    (integral (enters S) F:ℝ) = cap x S.toFinset := by
  rw [h,PathTSP.cost,cap,cutIn,sum_filter]
  apply sum_congr rfl
  intro e _
  by_cases a : e.1 ∈ S <;> by_cases b : e.2 ∈ S <;>
    simp [coeffs,cross,enters,a,b]

theorem Represents.net (h : Represents F x) (v : V) :
    (integral (enters [v]) F : ℝ) - (integral (leaves [v]) F:ℝ) = divg x v := by
  rw [h,h,PathTSP.cost,PathTSP.cost,← sum_sub_distrib,divg]
  apply sum_congr rfl
  intro e _
  by_cases a : e.1 = v <;> by_cases b : e.2 = v <;>
    simp [coeffs,leaves,enters,Multi.sign,a,b]

theorem toAdm (h : Feasible vs D F) : Adm (active vs) (clients vs D) (collectFlow F) := by
  have r := collect_rep F
  refine ⟨(collected h.1).1,(collected h.1).2,fun v => ?_,?_⟩
  · rw [← r.net,h.2.1,sub_self]
  intro S n s
  have g (v) (hv : v ∈ S.toList) : v ∈ vs ∧ v ∉ D := by
    simpa [clients] using s (mem_toList.mp hv)
  have k := h.2.2 S.toList (by simpa using n.ne_empty) (fun v m => (g v m).1)
    (fun v m => (g v m).2)
  have a := r.incoming S.toList
  rw [toList_toFinset] at a
  rw [← a]
  exact_mod_cast k

theorem ofAdm (r : Represents F x) (h : Adm (active vs) (clients vs D) x)
    (p : ∀ a ∈ F, allowed vs a.1 ∧ 0 ≤ a.2) : Feasible vs D F := by
  refine ⟨p,fun v => ?_,?_⟩
  · have k := sub_eq_zero.mp ((r.net v).trans (h.2.2.1 v))
    exact_mod_cast k
  intro S n s t
  have g : S.toFinset ⊆ clients vs D := by simpa [clients,subset_iff] using
    (show ∀ v ∈ S, v ∈ vs ∧ v ∉ D from fun v a => ⟨s v a,t v a⟩)
  have ne : S.toFinset.Nonempty := by
    cases S with
    | nil => exact False.elim (n rfl)
    | cons v l => exact ⟨v,by simp⟩
  have k := h.2.2.2 _ ne g
  rw [← r.incoming] at k
  exact_mod_cast k

end DirectedOP.MD
