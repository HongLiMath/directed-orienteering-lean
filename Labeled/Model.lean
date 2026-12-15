import Rounding.Dual
import Rounding.Equation
/-! Minimum-cost circulation with arbitrary labels (including parallel edges). -/
open Finset
open scoped Classical
noncomputable section
namespace Multi

structure Lab (V E : Type) where
  atEdge : E → Edge V
  lo : E → ℚ
  hi : E → ℚ
  price : E → ℚ

namespace Lab
open PathTSP.Exact Farkas
variable {E V : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

def incidence (P : Lab V E) (v : V) (e : E) : ℤ := sign v (P.atEdge e)
def flux (P : Lab V E) (x : E → ℝ) (v : V) := ∑ e, (P.incidence v e:ℝ) * x e
def inMass (P : Lab V E) (x : E → ℝ) (S : Finset V) :=
  ∑ e, if cross S (P.atEdge e) then x e else 0
def outMass (P : Lab V E) (x : E → ℝ) (S : Finset V) :=
  ∑ e, if cross S (P.atEdge e).swap then x e else 0
def even (P : Lab V E) (x : E → ℝ) := ∀ v, P.flux x v = 0

structure Sane (P : Lab V E) : Prop where
  nn : ∀ e, 0 ≤ P.lo e
  order : ∀ e, P.lo e ≤ P.hi e

structure Feasible (P : Lab V E) (x : E → ℝ) : Prop where
  lo : ∀ e, (P.lo e:ℝ) ≤ x e
  hi : ∀ e, x e ≤ (P.hi e:ℝ)
  balanced : P.even x

def Matched (P : Lab V E) (x : E → ℝ) := PathTSP.Opt.LexMin P.Feasible (vector P.price) x

def cut_ok (P : Lab V E) :=
  ∀ S : Finset V, P.inMass (vector P.lo) S ≤ P.outMass (vector P.hi) S

variable (P : Lab V E) {x y : E → ℝ}

omit [Fintype V] [DecidableEq E] in
theorem total_flux (x : E → ℝ) (S : Finset V) :
    ∑ v ∈ S, P.flux x v = P.inMass x S - P.outMass x S := by
  simp only [flux,incidence]
  rw [sum_comm]
  simp only [← sum_mul,sign_sum,sub_mul,ite_mul,one_mul,zero_mul,sum_sub_distrib,
    inMass,outMass]

omit [Fintype V] [DecidableEq E] in
theorem flux_scale (x : E → ℝ) (t : ℝ) (v : V) :
    P.flux (fun e => t*x e) v = t * P.flux x v := by
  unfold flux
  rw [mul_sum]
  apply sum_congr rfl
  intro e _
  ring

omit [Fintype V] [DecidableEq E] in
theorem flux_sum (x y : E → ℝ) (v : V) :
    P.flux (fun e => x e + y e) v = P.flux x v + P.flux y v := by
  simp [flux,mul_add,sum_add_distrib]

variable {P}

theorem even.cuts (h : P.even x) (S : Finset V) :
    P.inMass x S = P.outMass x S :=
  sub_eq_zero.mp ((P.total_flux x S).symm.trans (sum_eq_zero fun v _ => h v))

theorem even.slope (h : P.even x) (t : ℝ) : P.even (fun e => t*x e) :=
  fun v => by rw [P.flux_scale,h v,mul_zero]

theorem even.plus (h : P.even x) (k : P.even y) : P.even (fun e => x e + y e) :=
  fun v => by rw [P.flux_sum,h v,k v,zero_add]

theorem even.minus (h : P.even x) : P.even (fun e => -x e) := by
  simpa using h.slope (-1)

omit [Fintype V] [DecidableEq E] in
theorem Feasible.ordered (f : P.Feasible x) (e : E) : P.lo e ≤ P.hi e :=
  Rat.cast_le.mp ((f.lo e).trans (f.hi e))

omit [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] in
theorem Sane.nn_hi (h : P.Sane) (e : E) : 0 ≤ P.hi e := (h.nn e).trans (h.order e)

omit [Fintype V] [DecidableEq E] in
theorem Sane.nonnegative (h : P.Sane) (f : P.Feasible x) (e : E) : 0 ≤ x e :=
  (by exact_mod_cast h.nn e : 0 ≤ (P.lo e:ℝ)).trans (f.lo e)

end Lab
end Multi
