import Rounding.Range
import Rounding.Shift
import Rounding.Equation

/-! Only the tight sides are represented in the price program. -/
open Finset
open scoped Classical
noncomputable section
namespace Multi.Coordinates
open PathTSP LP Exact
variable {V : Type} [Fintype V] [DecidableEq V] {A : Finset (Edge V)}
  {w x : Weights V} {U : Finset V} {F : Finset (Finset V)}

abbrev Var (F : Finset (Finset V)) := V ⊕ ↥F

def family (U : Finset V) (x : Weights V) (F : Finset (Finset V)) :=
  ∀ S, S ∈ F ↔ tight U x S

def expand (F : Finset (Finset V)) (r : ℝ) (z : Var F → ℝ) (S : Finset V) :=
  if h : S ∈ F then r * z (.inr ⟨S,h⟩) else 0

def push (F : Finset (Finset V)) (r : ℝ) (f : V → ℝ) (y : Weight V) : Var F → ℝ :=
  Sum.elim (fun v => f v / r) (fun i => y i / r)

def coeff (F : Finset (Finset V)) (e : Edge V) : Var F → ℤ :=
  Sum.elim (fun v => sign v e) (fun i => if cross i.val e then 1 else 0)

def objective (F : Finset (Finset V)) : Var F → ℚ :=
  Sum.elim (fun _ => 0)
    (fun i => i.val.card * (2 * (Fintype.card V : ℚ) + 1 - i.val.card))

omit [Fintype V] in
theorem coeff_small (F : Finset (Finset V)) (e : Edge V) (i : Var F) :
    |(coeff F e i:ℝ)| ≤ 1 := by
  rcases i with v|S
  · by_cases a : e.1 = v <;> by_cases b : e.2 = v <;> norm_num [coeff,sign,a,b]
  by_cases a : cross S.val e <;> simp [coeff,a]

theorem expand_sum (F : Finset (Finset V)) (r : ℝ) (z : Var F → ℝ) (y : Weight V) :
    (∑ S, expand F r z S * y S) = r * ∑ i : ↥F, z (.inr i) * y i.val := by
  rw [← sum_subset (subset_univ F) (fun S _ n => by simp [expand,n])]
  have e : ∑ i : ↥F, expand F r z i.val * y i.val = ∑ i ∈ F, expand F r z i * y i := by
    rw [show (univ : Finset (↥F)) = F.attach from by ext;simp]
    exact Finset.sum_attach F (fun S => expand F r z S * y S)
  rw [← e,mul_sum]
  apply sum_congr rfl
  intro i _
  rw [expand,dif_pos i.property,mul_assoc]

theorem objective_eq (r : ℝ) (z : Var F → ℝ) :
    bill phi (expand F r z) = r * cost (vector (objective F)) z := by
  rw [bill,expand_sum,cost,Fintype.sum_sum_type]
  simp only [objective,vector,Sum.elim_inl,Sum.elim_inr,Rat.cast_zero,
    zero_mul,sum_const_zero,zero_add]
  congr 1
  apply sum_congr rfl
  intro i _
  simp [phi,mul_comm]

def pot (r : ℝ) (z : Var F → ℝ) (v : V) := r * z (.inl v)

theorem coeff_eq (r : ℝ) (z : Var F → ℝ) (e : Edge V) :
    r * EqLP.eval (coeff F e) z = diff (pot r z) e + toll (expand F r z) e := by
  have t : toll (expand F r z) e = r * ∑ i : ↥F, z (.inr i) * entry i.val e :=
    expand_sum F r z (fun S => entry S e)
  rw [t,← sum_sign,EqLP.eval,Fintype.sum_sum_type,mul_add]
  simp only [coeff,Sum.elim_inl,Sum.elim_inr,pot,mul_sum]
  congr 1
  · apply sum_congr rfl
    intro v _
    ring
  apply sum_congr rfl
  intro S _
  by_cases m : cross S.val e <;> simp [entry,m]

theorem recover {y : Weight V} (a : family U x F) (h : Price U w x y) {r : ℝ} (p : 0 < r)
    (f : V → ℝ) : expand F r (push F r f y) = y := by
  funext S
  rw [expand]
  split
  · exact mul_div_cancel₀ _ p.ne'
  rename_i b
  exact (h.nn S).eq_or_lt.resolve_right (fun k => b ((a S).mpr (h.active S k)))

def faithful (F : Finset (Finset V)) (w x : Weights V) (r : ℝ) (z : Var F → ℝ) :=
  Box z ∧ ∀ e, 0 < x e → r * EqLP.eval (coeff F e) z = w e

theorem faithful_price (a : family U x F) {r : ℝ} (p : 0 < r) {z : Var F → ℝ}
    (k : faithful F w x r z) : Price U w x (expand F r z) := by
  refine ⟨fun S => ?_,fun S t => ?_,pot r z,fun e m => ?_⟩
  · rw [expand]
    split
    · exact mul_nonneg p.le (k.1 _).1
    exact le_rfl
  · apply (a S).mp
    by_contra n
    simp [expand,n] at t
  exact (k.2 e m).symm.trans (coeff_eq _ _ _)

theorem price_faithful (b : Adm A U x) (p : ∀ e, 0 ≤ w e) (a : family U x F)
    {y : Weight V} (h : Price U w x y) :
    ∃ z, faithful F w x (radix w x) z ∧ expand F (radix w x) z = y := by
  obtain ⟨k,f,t,g⟩ := h.finite_scale b p
  have q := radix_pos p b.1
  have eq := recover a h q f
  refine ⟨_,⟨?_,?_⟩,eq⟩
  · rintro (v|i)
    · exact ⟨div_nonneg (t v).1 q.le,(div_le_one q).mpr (t v).2⟩
    exact ⟨div_nonneg (h.nn _) q.le,(div_le_one q).mpr (k _)⟩
  intro e pe
  rw [coeff_eq,eq]
  have r : pot (radix w x) (push F (radix w x) f y) = f :=
    funext fun _ => mul_div_cancel₀ _ q.ne'
  rw [r,← g e pe]

end Multi.Coordinates
