import Mathlib.Data.Real.Archimedean
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Matrix.Determinant.Misc
import Mathlib.Data.Rat.Floor
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Tactic.FunProp
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod

/- Adapted from the local PathTSP-Lean project, Lean 4.19. See the provenance index. -/
-- Basic
open Finset
open scoped Classical
noncomputable section
namespace PathTSP
variable {E : Type} [Fintype E]
def mass {α : Type} (w : α → ℝ) (S : Finset α) : ℝ := ∑ e ∈ S, w e

def wt {α : Type} (w : α → ℝ) (S : Finset α) (e : α) : ℝ :=
  if e ∈ S then w e else 0

def cost (c x : E → ℝ) : ℝ := ∑ e, c e * x e




structure Minimum {I : Type} (P : I → Prop) (f : I → ℝ) (i : I) : Prop where
  valid : P i
  le : ∀ j, P j → f i ≤ f j

theorem attain {I : Type} [Fintype I] {P : I → Prop} (f : I → ℝ)
    (ex : ∃ i, P i) : ∃ i, Minimum P f i := by
  obtain ⟨j,hj⟩ := ex
  obtain ⟨i,hi,m⟩ := exists_min_image (univ.filter P) f ⟨j,mem_filter.mpr ⟨mem_univ _,hj⟩⟩
  exact ⟨i,(mem_filter.mp hi).2,fun _ h => m _ (mem_filter.mpr ⟨mem_univ _,h⟩)⟩


namespace Opt
structure LexMin (P : (E → ℝ) → Prop) (c x : E → ℝ) : Prop where
  minimum : Minimum P (cost c) x
  first : ∃ p : E → ℕ, ∀ i y, P y → cost c y = cost c x →
    (∀ j, p j < p i → y j = x j) → x i ≤ y i

def Answer (P : (E → ℝ) → Prop) (c : E → ℝ) : Option (E → ℝ) → Prop
  | none => ¬ ∃ x, P x
  | some x => LexMin P c x


end Opt
end PathTSP
end

-- Quad
open Finset Matrix
open scoped Classical
noncomputable section
namespace PathTSP.Ell
variable {I : Type} [Fintype I] [DecidableEq I]
    {P M : Matrix I I ℝ} {r c q x y z : I → ℝ} {a b d L : ℝ}


def form (P : Matrix I I ℝ) (x : I → ℝ) := x ⬝ᵥ P *ᵥ x

def Sym (P : Matrix I I ℝ) := ∀ x y, x ⬝ᵥ P *ᵥ y = y ⬝ᵥ P *ᵥ x

structure Proper (P : Matrix I I ℝ) : Prop where
  sym : Sym P
  nn : ∀ x, 0 ≤ form P x
  pos : 0 < P.det

def solve (P : Matrix I I ℝ) (r : I → ℝ) := P⁻¹ *ᵥ r
def beta (P : Matrix I I ℝ) (q : I → ℝ) := q ⬝ᵥ solve P q

theorem Proper.sol (h : Proper P) (r : I → ℝ) : P *ᵥ solve P r = r := by
  rw [solve,mulVec_mulVec,mul_nonsing_inv _ (IsUnit.mk0 _ h.pos.ne'),one_mulVec]

omit [DecidableEq I] in
theorem form_scale (P : Matrix I I ℝ) (x : I → ℝ) (b : ℝ) :
    form P (b • x) = b^2 * form P x := by
  rw [form,mulVec_smul,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,form];ring

omit [DecidableEq I] in
theorem Sym.add (h : Sym P) (x y : I → ℝ) :
    form P (x + y) = form P x + 2 * x ⬝ᵥ P *ᵥ y + form P y := by
  simp only [form,mulVec_add,add_dotProduct,dotProduct_add,h y x];ring
omit [DecidableEq I] in
theorem Sym.sub (h : Sym P) (x y : I → ℝ) :
    form P (x - y) = form P x - 2 * x ⬝ᵥ P *ᵥ y + form P y := by
  simp only [form,mulVec_sub,sub_dotProduct,dotProduct_sub,h y x];ring

theorem Proper.shift (h : Proper P) (q x : I → ℝ) (t : ℝ) :
    0 ≤ form P x + 2*t*(q ⬝ᵥ x) + t^2 * beta P q := by
  have n := h.nn (x + t • solve P q)
  rw [h.sym.add,form_scale,mulVec_smul,h.sol,dotProduct_smul,smul_eq_mul,dotProduct_comm x] at n
  have eq : form P (solve P q) = beta P q := by rw [form,h.sol,dotProduct_comm];rfl
  rw [eq] at n
  linarith

omit [DecidableEq I] in
theorem dotpos (q : I → ℝ) : 0 ≤ q ⬝ᵥ q := sum_nonneg fun _ _ => mul_self_nonneg _

theorem Proper.beta_pos (h : Proper P) (m : q ≠ 0) : 0 < beta P q := by
  have p : 0 < q ⬝ᵥ q := by
    apply lt_of_le_of_ne (dotpos q)
    intro z
    apply m
    funext i
    have w := (Finset.sum_eq_zero_iff_of_nonneg (s := univ)
      (fun j _ => mul_self_nonneg (q j))).mp z.symm i (mem_univ i)
    simpa using w
  have e := h.shift q q (-(form P q + 1)/(q ⬝ᵥ q))
  have t : 2*(-(form P q + 1)/(q ⬝ᵥ q))*(q ⬝ᵥ q) = -2*(form P q + 1) := by
    field_simp
  rw [t] at e
  by_contra! no
  linarith [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (-(form P q + 1)/(q ⬝ᵥ q))) no,h.nn q]

theorem Proper.cauchy (h : Proper P) (m : q ≠ 0) (x : I → ℝ) :
    (q ⬝ᵥ x)^2 ≤ beta P q * form P x := by
  have p := h.beta_pos m
  have e := mul_nonneg p.le (h.shift q x (-(q ⬝ᵥ x)/beta P q))
  apply sub_nonneg.mp
  convert e using 1
  field_simp
  ring

end PathTSP.Ell
end

-- Bump
open Finset Matrix
open scoped Classical
noncomputable section
namespace PathTSP.Ell
variable {I : Type} [Fintype I] [DecidableEq I]
    {P M : Matrix I I ℝ} {r c q x y z : I → ℝ} {a b d L : ℝ}

def outer (x y : I → ℝ) : Matrix I I ℝ := Matrix.of fun i j => x i * y j

omit [Fintype I] [DecidableEq I] in
@[simp] theorem outer_apply (x y : I → ℝ) (i j : I) : outer x y i j = x i * y j := rfl

omit [DecidableEq I] in
theorem act_scale (a : ℝ) (P : Matrix I I ℝ) (x : I → ℝ) :
    (a • P) *ᵥ x = a • P *ᵥ x := by
  funext i
  simp [mulVec,dotProduct,smul_apply,mul_sum,mul_assoc]

omit [DecidableEq I] in
theorem act_outer (x y z : I → ℝ) :
    (outer x y) *ᵥ z = (y ⬝ᵥ z) • x := by
  funext i
  simp [mulVec,dotProduct,outer,sum_mul]
  apply sum_congr rfl
  intro j _
  ring

omit [DecidableEq I] in
theorem mult_outer (P : Matrix I I ℝ) (x y : I → ℝ) :
    P * outer x y = outer (P *ᵥ x) y := by
  ext i j
  simp [mul_apply,mulVec,dotProduct,sum_mul,mul_assoc]

theorem det_outer (x y : I → ℝ) : (1 + outer x y).det = 1 + y ⬝ᵥ x := by
  have e : outer x y = replicateCol Unit x * replicateRow Unit y := by
    ext i j
    simp [mul_apply]
  rw [e,det_one_add_replicateCol_mul_replicateRow]

def bump (P : Matrix I I ℝ) (q : I → ℝ) (a b : ℝ) := a • P + b • outer q q

theorem Proper.bump_det (h : Proper P) (q : I → ℝ) (pa : 0 < a) (b : ℝ) :
    (bump P q a b).det =
      a ^ Fintype.card I * P.det * (1 + (b/a) * beta P q) := by
  have e : bump P q a b = a • (P * (1 + outer ((b/a) • solve P q) q)) := by
    rw [mul_add,mul_one,mult_outer,mulVec_smul,h.sol]
    ext i j
    simp [bump,smul_apply]
    field_simp
  rw [e,det_smul,det_mul,det_outer,dotProduct_smul,smul_eq_mul,beta]
  ring

theorem bump_form (P : Matrix I I ℝ) (q x : I → ℝ) (a b : ℝ) :
    form (bump P q a b) x = a * form P x + b * (q ⬝ᵥ x)^2 := by
  rw [form,bump,add_mulVec,act_scale,act_scale,act_outer,dotProduct_add,
    dotProduct_smul,dotProduct_smul,dotProduct_smul,form,dotProduct_comm x q]
  simp only [smul_eq_mul];ring

theorem Proper.bump (h : Proper P) (m : q ≠ 0) (pa : 0 < a) (nb : 0 ≤ b) :
    Proper (bump P q a b) := by
  constructor
  · intro x y
    simp only [PathTSP.Ell.bump,add_mulVec,act_scale,act_outer,dotProduct_add,dotProduct_smul,
      smul_eq_mul,h.sym x y,dotProduct_comm x q,dotProduct_comm y q]
    ring
  · intro x
    rw [bump_form]
    exact add_nonneg (mul_nonneg pa.le (h.nn x)) (mul_nonneg nb (sq_nonneg _))
  rw [h.bump_det q pa]
  exact mul_pos (mul_pos (pow_pos pa _) h.pos) (add_pos_of_pos_of_nonneg zero_lt_one
    (mul_nonneg (div_nonneg nb pa.le) (h.beta_pos m).le))

end PathTSP.Ell
end

-- Shift
open Finset Matrix
open scoped Classical
noncomputable section
namespace PathTSP.Ell
variable {I : Type} [Fintype I] [DecidableEq I]
    {P M : Matrix I I ℝ} {r c q x y z : I → ℝ} {a b d L : ℝ}

def energy (P : Matrix I I ℝ) (r x : I → ℝ) := form P (x - solve P r)

theorem Proper.expand (h : Proper P) (r x : I → ℝ) :
    energy P r x = form P x - 2 * x ⬝ᵥ r + form P (solve P r) := by
  rw [energy,h.sym.sub,h.sol]

def gain (P : Matrix I I ℝ) (r q : I → ℝ) (d a b L : ℝ) (x : I → ℝ) :=
  a * energy P r x + b * ((q ⬝ᵥ x - d) / L)^2 + 2 * b * ((q ⬝ᵥ x - d) / L)

def adjust (r q : I → ℝ) (d a b L : ℝ) :=
  a • r + (b*d/L^2 - b/L) • q

theorem Proper.identity (h : Proper P) (r : I → ℝ) (m : q ≠ 0) (d : ℝ)
    (pa : 0 < a) (nb : 0 ≤ b) (_pL : 0 < L) (x : I → ℝ) :
    let M := PathTSP.Ell.bump P q a (b/L^2)
    let u := adjust r q d a b L
    energy M u x = gain P r q d a b L x - gain P r q d a b L (solve M u) := by
  let M := PathTSP.Ell.bump P q a (b/L^2)
  let u := adjust r q d a b L
  have ok : Proper M := h.bump m pa (div_nonneg nb (sq_nonneg _))
  have k (z : I → ℝ) : gain P r q d a b L z = energy M u z +
      (a * form P (solve P r) + b * (d/L)^2 - 2*b*d/L - form M (solve M u)) := by
    rw [gain,h.expand,ok.expand]
    simp only [M,u,adjust,bump_form,dotProduct_add,dotProduct_smul,smul_eq_mul,dotProduct_comm z q]
    ring
  change energy M u x = _ - gain _ _ _ _ _ _ _ (solve M u)
  rw [k x,k (solve M u),show energy M u (solve M u) = 0 from by simp [energy,form]]
  ring

theorem gain_low_arith {v w t z : ℝ} (pa : 1/2 ≤ a) (nb : 0 ≤ b) (pL : 0 < L)
    (bw : w ≤ 4 * L^2) (side : t ≤ z)
    (nn : 0 ≤ v + 2*(b/(a*L))*t + (b/(a*L))^2 * w) :
    -(8*b^2) ≤ a*v + b*(z/L)^2 + 2*b*(z/L) := by
  have a0 : 0 < a := by linarith
  have e : a * (v + 2*(b/(a*L))*t + (b/(a*L))^2*w) =
      a*v + 2*b*(t/L) + b^2*w/(a*L^2) := by field_simp
  have l := mul_nonneg a0.le nn
  rw [e] at l
  have k : b^2*w/(a*L^2) ≤ 8*b^2 := by
    apply (div_le_iff₀ (by positivity : 0 < a*L^2)).mpr
    calc
      _ ≤ b^2 * (4*L^2) := mul_le_mul_of_nonneg_left bw (sq_nonneg _)
      _ ≤ _ := by
        nlinarith only [mul_le_mul_of_nonneg_right pa (show 0 ≤ 8*b^2*L^2 by positivity)]
  have s := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right side pL.le)
    (show 0 ≤ 2*b by positivity)
  linarith [mul_nonneg nb (sq_nonneg (z/L))]

theorem Proper.gain_lower (h : Proper P) (pa : 1/2 ≤ a) (nb : 0 ≤ b) (pL : 0 < L)
    (bw : beta P q ≤ 4 * L^2) (side : d ≤ q ⬝ᵥ solve P r) (x : I → ℝ) :
    -(8*b^2) ≤ gain P r q d a b L x := by
  apply gain_low_arith pa nb pL bw _ (h.shift q (x - solve P r) (b/(a*L)))
  rw [dotProduct_sub]
  linarith

theorem Proper.gain_upper (h : Proper P) (m : q ≠ 0) (pa : 0 < a) (nb : 0 ≤ b)
    (pL : 0 < L) (bw : beta P q ≤ 4 * L^2) (side : d ≤ q ⬝ᵥ solve P r)
    (survives : q ⬝ᵥ x ≤ d) (old : energy P r x ≤ 1) :
    gain P r q d a b L x ≤ a := by
  have s := (h.cauchy m (x - solve P r)).trans (mul_le_mul_of_nonneg_left old (h.beta_pos m).le)
  rw [dotProduct_sub,mul_one] at s
  have lo : -2 ≤ (q ⬝ᵥ x - d)/L := by
    apply (le_div_iff₀ pL).mpr
    have k : -(2*L) ≤ q ⬝ᵥ x - q ⬝ᵥ solve P r := by
      nlinarith only [s,bw,pL]
    linarith
  have hi := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr survives) pL.le
  have v := mul_nonpos_of_nonpos_of_nonneg hi (sub_nonneg.mpr lo)
  unfold gain
  linarith [mul_nonpos_of_nonneg_of_nonpos nb v,mul_le_mul_of_nonneg_left old pa.le]

end PathTSP.Ell
end

-- Update
open Finset Matrix
open scoped Classical
noncomputable section
namespace PathTSP.Ell
variable {I : Type} [Fintype I] [DecidableEq I]
    {P M : Matrix I I ℝ} {r c q x y z : I → ℝ} {a b d L : ℝ}

def rate (n : ℕ) : ℝ := 1 / (64*n)
def retain (n : ℕ) : ℝ := 1 - 8 * (rate n)^2

variable {n : ℕ}
theorem params (hn : 0 < n) :
    0 < rate n ∧ rate n ≤ 1/64 ∧ 1/2 ≤ retain n ∧ retain n ≤ 1 ∧
    1 + rate n/2 ≤ retain n ^ n * (1 + rate n) := by
  have h : (1:ℝ) ≤ n := by exact_mod_cast hn
  have p : 0 < (64:ℝ)*n := by positivity
  have r : 0 < rate n := by rw [rate];positivity
  have l : rate n ≤ 1/64 := by rw [rate,div_le_div_iff₀ p (by norm_num)];linarith
  have a : 1/2 ≤ retain n := by unfold retain;nlinarith
  have u : retain n ≤ 1 := by unfold retain;nlinarith [sq_nonneg (rate n)]
  have e : (n:ℝ)*rate n = 1/64 := by rw [rate];field_simp
  have k : 1 - rate n/8 ≤ retain n ^ n := by
    have w := one_add_mul_le_pow (show -2 ≤ -(8*(rate n)^2) by unfold retain at a;linarith) n
    rw [retain,sub_eq_add_neg]
    exact le_trans (by linarith [congrArg (fun v => v * rate n) e]) w
  refine ⟨r,l,a,u,?_⟩
  exact le_trans (by nlinarith) (mul_le_mul_of_nonneg_right k (by positivity : 0 ≤ 1 + rate n))

structure Shape (I : Type) where
  P : Matrix I I ℝ
  r : I → ℝ

namespace Shape

def center (m : Shape I) := solve m.P m.r
def inside (m : Shape I) (x : I → ℝ) := energy m.P m.r x ≤ 1
def update (m : Shape I) (q : I → ℝ) (d L : ℝ) : Shape I :=
  let n := Fintype.card I
  ⟨bump m.P q (retain n) (rate n/L^2), adjust m.r q d (retain n) (rate n) L⟩

variable {m : Shape I}

structure Step (m : Shape I) (q : I → ℝ) (d L : ℝ) : Prop where
  proper : Proper m.P
  ne : q ≠ 0
  pos : 0 < L
  lower : L^2 ≤ beta m.P q
  upper : beta m.P q ≤ 4 * L^2
  separates : d ≤ q ⬝ᵥ m.center

namespace Step
variable (h : Step m q d L)
include h

theorem dim : 0 < Fintype.card I := by
  by_contra! no
  letI : IsEmpty I := Fintype.card_eq_zero_iff.mp (Nat.eq_zero_of_le_zero no)
  exact h.ne (funext fun i => isEmptyElim i)

theorem ok : Proper (m.update q d L).P := by
  obtain ⟨r,_,a,_⟩ := params h.dim
  exact h.proper.bump h.ne (by linarith) (div_nonneg r.le (sq_nonneg L))

theorem contains (v : m.inside x) (survive : q ⬝ᵥ x ≤ d) : (m.update q d L).inside x := by
  obtain ⟨r,_,a,_⟩ := params h.dim
  have pos : 0 < retain (Fintype.card I) := by linarith
  have hi := h.proper.gain_upper h.ne pos r.le h.pos h.upper h.separates survive v
  have lo := h.proper.gain_lower a r.le h.pos h.upper h.separates (m.update q d L).center
  have eq := h.proper.identity m.r h.ne d pos r.le h.pos x
  change energy (m.update q d L).P (m.update q d L).r x = _ -
    gain m.P m.r q d (retain (Fintype.card I)) (rate (Fintype.card I)) L (m.update q d L).center at eq
  unfold inside
  rw [eq]
  unfold retain at *
  linarith only [lo,hi]

theorem grows :
    (1 + rate (Fintype.card I)/2) * m.P.det ≤ (m.update q d L).P.det := by
  let n := Fintype.card I
  obtain ⟨r,_,a,u,w⟩ := params h.dim
  have pa : 0 < retain n := by unfold n;linarith
  have pL := h.pos
  have v : rate n ≤ rate n / L^2 / retain n * beta m.P q := by
    have lo : rate n / L^2 ≤ rate n / L^2 / retain n :=
      le_div_self (by unfold n;positivity) pa u
    exact le_trans (le_of_eq (div_mul_cancel₀ (rate n) (by positivity : L^2 ≠ 0)).symm)
      (mul_le_mul lo h.lower (sq_nonneg _) (by unfold n;positivity))
  simp only [update]
  rw [h.proper.bump_det q pa]
  have e := mul_le_mul_of_nonneg_right
    (w.trans (mul_le_mul_of_nonneg_left (add_le_add (le_refl (1:ℝ)) v) (pow_nonneg pa.le _)))
    h.proper.pos.le
  unfold n at *
  linarith only [e]

theorem stretch (x : I → ℝ) :
    form m.P x / 2 ≤ form (m.update q d L).P x ∧
      form (m.update q d L).P x ≤ 2 * form m.P x := by
  let b := rate (Fintype.card I)
  obtain ⟨r,l,a,u,_⟩ := params h.dim
  have pL := h.pos
  have nn := h.proper.nn x
  have k : 0 ≤ b / L^2 := div_nonneg r.le (sq_nonneg _)
  have v := (h.proper.cauchy h.ne x).trans (mul_le_mul_of_nonneg_right h.upper nn)
  have t : b / L^2 * (q ⬝ᵥ x)^2 ≤ 4 * b * form m.P x :=
    (mul_le_mul_of_nonneg_left v k).trans_eq (by field_simp)
  simp only [update,bump_form]
  unfold b at *
  constructor
  · linarith [mul_le_mul_of_nonneg_right a nn,mul_nonneg k (sq_nonneg (q ⬝ᵥ x))]
  · linarith [mul_le_mul_of_nonneg_right l nn,mul_le_mul_of_nonneg_right u nn]

end Step
end Shape

end PathTSP.Ell
end

-- DetSize
open Finset Matrix
open scoped Classical
noncomputable section
namespace PathTSP.Ell
variable {I : Type} [Fintype I] [DecidableEq I]
    {P M : Matrix I I ℝ} {r c q x y z : I → ℝ} {a b d L : ℝ}

def detBits (n B : ℕ) := (n + B)*n

theorem power_bound (n : ℕ) : (n:ℝ) ≤ 2^n := by
  exact_mod_cast (Nat.lt_two_pow_self (n:=n)).le

theorem det_bound {B : ℕ} (h : ∀ i j, |P i j| ≤ 2^B) :
    |P.det| ≤ 2 ^ detBits (Fintype.card I) B := by
  let n := Fintype.card I
  have k (σ : Equiv.Perm I) :
      |((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i, P (σ i) i| ≤ (2^B:ℝ)^n := by
    have z : |((Equiv.Perm.sign σ : ℤ) : ℝ)| = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with e|e <;> simp [e]
    rw [abs_mul,z,one_mul,abs_prod]
    exact (prod_le_prod (fun _ _ => abs_nonneg _) (fun i _ => h (σ i) i)).trans_eq
      (by simp [n])
  have le : (n.factorial:ℝ) ≤ (2^n:ℝ)^n := by
    exact le_trans (show (n.factorial:ℝ) ≤ (n:ℝ)^n by exact_mod_cast Nat.factorial_le_pow n)
      (pow_le_pow_left₀ (by positivity) (power_bound n) n)
  rw [Matrix.det_apply']
  apply (abs_sum_le_sum_abs ..).trans
  apply (sum_le_sum (s := univ) (fun i _ => k i)).trans
  rw [sum_const,card_univ,Fintype.card_perm,nsmul_eq_mul,detBits,pow_mul,pow_add,mul_pow]
  exact mul_le_mul_of_nonneg_right le (by positivity)

def unit (i : I) : I → ℝ := Pi.single i 1
theorem u_entry (P : Matrix I I ℝ) (i j : I) : unit i ⬝ᵥ P *ᵥ unit j = P i j := by
  rw [unit,unit,mulVec_single_one,single_dotProduct,one_mul]
  rfl

theorem diag (P : Matrix I I ℝ) (i : I) : form P (unit i) = P i i := u_entry ..

theorem Proper.entries (h : Proper P) (u : ∀ i, P i i ≤ a) (i j : I) : |P i j| ≤ a := by
  have l := h.nn (unit i + unit j)
  have r := h.nn (unit i - unit j)
  rw [h.sym.add,diag,diag,u_entry] at l
  rw [h.sym.sub,diag,diag,u_entry] at r
  exact abs_le.mpr ⟨by linarith [u i,u j],by linarith [u i,u j]⟩

def radius (B : ℕ) : ℝ := 1 / 2^B
def Around (x : I → ℝ) (B : ℕ) (z : I → ℝ) :=
  ∃ i, z = x + radius B • unit i ∨ z = x - radius B • unit i

theorem Shape.bound {m : Shape I} {B : ℕ} (h : Proper m.P)
    (fits : ∀ z, Around x B z → m.inside z) :
    m.P.det ≤ 2 ^ detBits (Fintype.card I) (2*B) := by
  apply le_trans (le_abs_self _)
  apply det_bound
  apply h.entries
  intro i
  let v := radius B • unit i
  have l : form m.P (x + v - m.center) ≤ 1 := fits _ ⟨i,Or.inl rfl⟩
  have r : form m.P (x - v - m.center) ≤ 1 := fits _ ⟨i,Or.inr rfl⟩
  rw [add_sub_right_comm,h.sym.add] at l
  rw [sub_right_comm,h.sym.sub] at r
  have y : form m.P v ≤ 1 := by linarith [h.nn (x - m.center)]
  rw [form_scale,diag,radius,div_pow,one_pow,one_div,inv_mul_le_iff₀ (by positivity),mul_one] at y
  rw [Nat.mul_comm 2 B,pow_mul]
  exact y

end PathTSP.Ell
end

-- Progress
open Finset Matrix
open scoped Classical
noncomputable section
namespace PathTSP.Ell
variable {I : Type} [Fintype I] [DecidableEq I]
    {P M : Matrix I I ℝ} {r c q x y z : I → ℝ} {a b d L : ℝ}

def startBits (n : ℕ) := (n+2)*n
def budget (n B : ℕ) := (128*n)*(detBits n (2*B) + startBits n + 1)
def growth (n : ℕ) := 1 + rate n/2

theorem growth_big {n : ℕ} (p : 0 < n) : (2:ℝ) ≤ growth n ^ (128*n) := by
  have u := (params p).1
  have w := one_add_mul_le_pow (show -2 ≤ rate n/2 by linarith) (128*n)
  apply le_trans _ w
  push_cast
  have k : (128:ℝ)*n*(rate n/2) = 1 := by rw [rate];field_simp; ring
  linarith

theorem enough {n : ℕ} (p : 0 < n) (B : ℕ) :
    2 ^ detBits n (2*B) < growth n ^ budget n B / 2 ^ startBits n := by
  rw [lt_div_iff₀ (by positivity),← pow_add,budget,pow_mul]
  exact lt_of_lt_of_le (pow_lt_pow_right₀ (by norm_num : (1:ℝ) < 2) (Nat.lt_succ_self _))
    (pow_le_pow_left₀ (by norm_num) (growth_big p) _)

namespace Shape

def start (I : Type) [Fintype I] [DecidableEq I] : Shape I :=
  ⟨radius (Fintype.card I + 2) • (1 : Matrix I I ℝ), 0⟩

theorem seed (x : I → ℝ) :
    form (start I).P x = x ⬝ᵥ x / 2^(Fintype.card I + 2) := by
  simp only [form,start,act_scale,one_mulVec,dotProduct_smul,smul_eq_mul,radius]
  ring

theorem start_det (I : Type) [Fintype I] [DecidableEq I] :
    (start I).P.det = 1 / 2^startBits (Fintype.card I) := by
  simp [start,radius,startBits,pow_mul]

theorem start_ok (I : Type) [Fintype I] [DecidableEq I] : Proper (start I).P := by
  constructor
  · intro x y
    simp only [start,act_scale,one_mulVec,dotProduct_smul,dotProduct_comm x y]
  · intro x;rw [seed];exact div_nonneg (dotpos _) (by positivity)
  rw [start_det];positivity

theorem start_inside (k : ∀ i, |x i| ≤ 2) : (start I).inside x := by
  have bound : x ⬝ᵥ x ≤ ∑ _ : I, (4:ℝ) := by
    apply sum_le_sum
    intro i _
    obtain ⟨l,r⟩ := abs_le.mp (k i)
    nlinarith
  simp only [sum_const,card_univ,nsmul_eq_mul] at bound
  have z : solve (start I).P (start I).r = 0 := by simp [solve,start]
  rw [inside,energy,z,sub_zero,seed,div_le_iff₀ (by positivity),pow_add]
  linarith [power_bound (Fintype.card I)]

theorem start_all {B : ℕ} (k : ∀ i, 0 ≤ x i ∧ x i ≤ 1) (p : Around x B z) :
    (start I).inside z := by
  have lo : 0 < radius B := by unfold radius;positivity
  have hi : radius B ≤ 1 := by rw [radius,div_le_iff₀ (by positivity),one_mul];exact one_le_pow₀ (by norm_num)
  apply start_inside
  intro i
  obtain ⟨l,r⟩ := k i
  obtain ⟨j,rfl|rfl⟩ := p <;> by_cases m : i = j <;>
    simp [unit,m,abs_le] <;> constructor <;> linarith [(k j).1,(k j).2]

structure Progress (m : Shape I) (k : ℕ) : Prop where
  proper : Proper m.P
  increasing : growth (Fintype.card I)^k / 2^startBits (Fintype.card I) ≤ m.P.det
  lower : ∀ z, z ⬝ᵥ z / 2^(Fintype.card I+2+k) ≤ form m.P z
  upper : ∀ z, form m.P z ≤ 2^k * z ⬝ᵥ z

theorem init (I : Type) [Fintype I] [DecidableEq I] : Progress (start I) 0 := by
  refine ⟨start_ok I,by rw [start_det,pow_zero],fun z => (seed z).ge,?_⟩
  intro z
  rw [seed,pow_zero,one_mul]
  exact div_le_self (dotpos _) (one_le_pow₀ (by norm_num))

variable {k B : ℕ} {m : Shape I}

theorem Progress.advance (p : Progress m k) (s : Step m q d L) :
    Progress (m.update q d L) (k+1) := by
  refine ⟨s.ok,?_,?_,?_⟩
  · have pos : 0 < growth (Fintype.card I) :=
      add_pos zero_lt_one (half_pos (params s.dim).1)
    rw [pow_succ',mul_div_assoc]
    exact (mul_le_mul_of_nonneg_left p.increasing pos.le).trans s.grows
  · intro z
    rw [← Nat.add_assoc,pow_succ,← div_div]
    exact (div_le_div_of_nonneg_right (p.lower z) (by norm_num)).trans (s.stretch z).1
  · intro z
    rw [pow_succ',mul_assoc]
    exact (s.stretch z).2.trans (mul_le_mul_of_nonneg_left (p.upper z) (by norm_num))

theorem Progress.limit (p : Progress m (budget (Fintype.card I) B)) (dim : 0 < Fintype.card I)
    (fits : ∀ z, Around x B z → m.inside z) : False :=
  not_lt_of_ge (p.increasing.trans (bound p.proper fits)) (enough dim B)
end Shape

end PathTSP.Ell
end

-- Dyadic
open Finset Matrix
open scoped Classical
noncomputable section
namespace PathTSP.Ell
variable {I : Type} [Fintype I] [DecidableEq I]
    {P M : Matrix I I ℝ} {r c q x y z : I → ℝ} {a b d L : ℝ}

variable {n B k : ℕ} {m : Shape I}

def height (n B k : ℕ) := n + 2 + k + (n + B*2)

def sqBounds (q : I → ℝ) (B : ℕ) := 1 ≤ q ⬝ᵥ q ∧ q ⬝ᵥ q ≤ 2^(Fintype.card I + B*2)

omit [DecidableEq I] in
theorem square_box (h : ∀ i, |q i| ≤ (2:ℝ)^B) :
    q ⬝ᵥ q ≤ 2^(Fintype.card I + B*2) := by
  calc
    _ ≤ ∑ _ : I, ((2:ℝ)^B)^2 := by
      apply sum_le_sum
      intro i _
      rw [← sq,← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (h i) _
    _ ≤ _ := by
      rw [sum_const,card_univ,nsmul_eq_mul,pow_add,pow_mul]
      exact mul_le_mul_of_nonneg_right (power_bound _) (by positivity)

omit [DecidableEq I] in
theorem sqBounds.ne (s : sqBounds q B) : q ≠ 0 := by
  intro e
  have := s.1;norm_num [e] at this

theorem Shape.Progress.lower_beta (h : Progress m k) (s : sqBounds q B) :
    radius k ≤ beta m.P q := by
  have n := h.proper.beta_pos s.ne
  have v := (h.proper.cauchy s.ne q).trans (mul_le_mul_of_nonneg_left (h.upper q) n.le)
  rw [sq,← mul_assoc] at v
  have r := le_of_mul_le_mul_right v (zero_lt_one.trans_le s.1)
  exact (div_le_iff₀ (by positivity : 0 < (2:ℝ)^k)).mpr (s.1.trans r)

theorem ordinary_cauchy (q z : I → ℝ) (n : q ≠ 0) : (q ⬝ᵥ z)^2 ≤ q ⬝ᵥ q * z ⬝ᵥ z := by
  have pr : Proper (1 : Matrix I I ℝ) :=
    ⟨fun x y => by rw [one_mulVec,one_mulVec,dotProduct_comm],fun x =>
      by rw [form,one_mulVec];exact dotpos _,by simp⟩
  simpa [beta,solve,form] using pr.cauchy n z

theorem Shape.Progress.upper_beta (h : Progress m k) (s : sqBounds q B) :
    beta m.P q ≤ 2^height (Fintype.card I) B k := by
  let z := solve m.P q
  have e : form m.P z = beta m.P q := by
    rw [form,show m.P *ᵥ z = q from h.proper.sol q,dotProduct_comm];rfl
  have u := h.lower z
  rw [e,div_le_iff₀ (by positivity)] at u
  have j : (beta m.P q)^2 ≤ 2^(Fintype.card I + B*2) *
      (beta m.P q * 2^(Fintype.card I+2+k)) :=
    (ordinary_cauchy q z s.ne).trans (mul_le_mul s.2 u (dotpos _) (by positivity))
  rw [height,pow_add]
  apply le_of_mul_le_mul_right _ (h.proper.beta_pos s.ne)
  linarith only [j]

def scales (N : ℕ) (v : ℝ) :=
  (range (2*N+1)).filter fun j => (2^j / 2^N : ℝ)^2 ≤ v
def index (N : ℕ) (v : ℝ) :=
  if h : (scales N v).Nonempty then (scales N v).max' h else 0
def scale (N : ℕ) (v : ℝ) := (2:ℝ)^index N v / 2^N

theorem index_le (n : ℕ) (v : ℝ) : index n v ≤ 2*n := by
  unfold index
  split
  · rename_i h
    exact Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp (max'_mem _ h)).1)
  exact Nat.zero_le _

theorem scale_ok {v : ℝ} (l : radius n ≤ v) (u : v ≤ 2^n) :
    0 < scale n v ∧ (scale n v)^2 ≤ v ∧ v ≤ 4 * (scale n v)^2 := by
  have p : (1:ℝ) ≤ 2^n := one_le_pow₀ (by norm_num)
  have k : 0 < radius n := by rw [radius];positivity
  have lo : radius n ≤ 1 := div_le_self (by norm_num) p
  have nz : (scales n v).Nonempty := by
    refine ⟨0,mem_filter.mpr ⟨mem_range.mpr (by omega),?_⟩⟩
    rw [pow_zero]
    exact (show (radius n)^2 ≤ radius n by nlinarith).trans l
  let i := index n v
  have m : i ∈ scales n v := by unfold i index;rw [dif_pos nz];exact max'_mem ..
  refine ⟨by unfold scale;positivity,(mem_filter.mp m).2,?_⟩
  by_cases h : i = 2*n
  · have e : scale n v = 2^n := by
      change (2:ℝ)^i / 2^n = _
      rw [h,two_mul,pow_add];field_simp
    rw [e];nlinarith
  have b : i ≤ 2*n := index_le ..
  by_contra! no
  have bigger : i+1 ∈ scales n v := by
    refine mem_filter.mpr ⟨mem_range.mpr (by omega),?_⟩
    rw [pow_succ]
    exact (le_of_eq (by unfold scale i;ring : ((2:ℝ)^i * 2 / 2^n)^2 = 4 * (scale n v)^2)).trans no.le
  have bad : i+1 ≤ i := by
    apply le_trans (le_max' _ _ bigger)
    have e : i = (scales n v).max' nz := by unfold i index;rw [dif_pos nz]
    exact le_of_eq e.symm
  omega

def axis (m : Shape I) (q : I → ℝ) (B k : ℕ) :=
  scale (height (Fintype.card I) B k) (beta m.P q)

theorem Shape.Progress.step (h : Progress m k) (s : sqBounds q B)
    (side : d ≤ q ⬝ᵥ m.center) : Step m q d (axis m q B k) := by
  have z : k ≤ height (Fintype.card I) B k := by unfold height;omega
  have a : radius (height (Fintype.card I) B k) ≤ radius k :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) z)
  obtain ⟨p,l,u⟩ := scale_ok (a.trans (h.lower_beta s)) (h.upper_beta s)
  exact ⟨h.proper,s.ne,p,l,u,side⟩

end PathTSP.Ell
end

-- Engine
open Finset Matrix
open scoped Classical
noncomputable section
namespace PathTSP.Ell
variable {I : Type} [Fintype I] [DecidableEq I]
    {P M : Matrix I I ℝ} {r c q x y z : I → ℝ} {a b d L : ℝ}

/-- Positive answers certify feasibility, without requiring the query itself
to be feasible. Negative answers can also be certified by a constant row. -/
inductive Response (I : Type) where
  | yes
  | no
  | plane (q : I → ℝ) (d : ℝ)

def Correct (W : (I → ℝ) → Prop) (C B : ℕ) (y : I → ℝ) : Response I → Prop
  | .yes => ∃ x, W x
  | .no => ¬∃ x, W x
  | .plane q d => sqBounds q C ∧ d ≤ q ⬝ᵥ y ∧
    ∀ x, W x → ∀ z, Around x B z → q ⬝ᵥ z ≤ d

structure Separator (W : (I → ℝ) → Prop) (C B : ℕ) where
  ask : (I → ℝ) → Response I
  sound : ∀ y, Correct W C B y (ask y)
  box : ∀ x, W x → ∀ i, 0 ≤ x i ∧ x i ≤ 1

variable {W : (I → ℝ) → Prop} {C B k : ℕ} {m : Shape I} (s : Separator W C B)

structure Invariant (W : (I → ℝ) → Prop) (B k : ℕ) (m : Shape I) : Prop where
  prog : m.Progress k
  took : k ≠ 0 → 0 < Fintype.card I
  keeps : ∀ x, W x → ∀ z, Around x B z → m.inside z

def move (C k : ℕ) (m : Shape I) (q : I → ℝ) (d : ℝ) :=
  m.update q d (axis m q C k)

def loop : ℕ → ℕ → Shape I → Bool × ℕ
  | 0, _, _ => (false,0)
  | t+1, k, m =>
    match s.ask m.center with
    | .yes => (true,1)
    | .no => (false,1)
    | .plane q d =>
      let v := loop t (k+1) (move C k m q d)
      (v.1,v.2+1)

theorem loop_time (t k : ℕ) (m : Shape I) : (loop s t k m).2 ≤ t := by
  induction t generalizing k m with
  | zero => simp [loop]
  | succ t ih =>
    rw [loop]
    split
    · simp
    · simp
    exact Nat.add_le_add_right (ih ..) _

theorem loop_ok (inv : Invariant W B k m) {t : ℕ} (time : t+k = budget (Fintype.card I) B + 1) :
    (loop s t k m).1 = true ↔ ∃ x, W x := by
  induction t generalizing k m with
  | zero =>
    have dim := inv.took (by omega)
    simp only [Nat.zero_add] at time
    rw [time] at inv
    have big := inv.prog.increasing
    have p := (params dim).1
    have l := enough dim B
    have high : 2 ^ detBits (Fintype.card I) (2*B) < m.P.det := by
      apply lt_of_lt_of_le l
      apply le_trans _ big
      exact div_le_div_of_nonneg_right
        (pow_le_pow_right₀ (by rw [growth];linarith) (Nat.le_succ _)) (by positivity)
    exact iff_of_false (by simp [loop]) (by
      rintro ⟨x,w⟩
      exact not_le.mpr high (Shape.bound inv.prog.proper (inv.keeps x w)))
  | succ t ih =>
    have e := s.sound m.center
    rw [loop]
    split <;> rename_i a <;> rw [a] at e
    · exact iff_of_true rfl e
    · exact iff_of_false (by simp) e
    · rename_i q d
      obtain ⟨b,v,f⟩ := e
      have st := inv.prog.step b v
      have nxt : Invariant W B (k+1) (move C k m q d) :=
        ⟨inv.prog.advance st,fun _ => st.dim,fun x w z a => st.contains (inv.keeps x w z a) (f x w z a)⟩
      exact ih nxt (by omega)

def decideLP := loop s (budget (Fintype.card I) B + 1) 0 (.start I)

theorem engine : ((decideLP s).1 = true ↔ ∃ x, W x) ∧
    (decideLP s).2 ≤ budget (Fintype.card I) B + 1 :=
  ⟨loop_ok s ⟨Shape.init I,fun k => (k rfl).elim,fun x w _ a => Shape.start_all (s.box x w) a⟩ rfl,loop_time ..⟩

end PathTSP.Ell
end
