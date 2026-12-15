import Labeled.Model
/-! Arc measures on finite labelled graphs. All numerical tables use rationals. -/
open Finset
open scoped Classical
noncomputable section
namespace Multi
open PathTSP.Exact
variable {V E J : Type} [Fintype V] [Fintype E] [Fintype J]
  [DecidableEq V] [DecidableEq E] [DecidableEq J]

def atPoint (f : E → V) (x : E → ℚ) (v : V) :=
  ∑ e, if f e = v then x e else 0
def inflow (d : E → Edge V) (x : E → ℚ) := atPoint (fun e => (d e).2) x
def outflow (d : E → Edge V) (x : E → ℚ) := atPoint (fun e => (d e).1) x
def equalFlow (d : E → Edge V) (x : E → ℚ) :=
  ∀ v, inflow d x v = outflow d x v

omit [Fintype V] [DecidableEq E] in
theorem atPoint_nn (f : E → V) {x : E → ℚ} (h : ∀ e, 0 ≤ x e) (v : V) :
    0 ≤ atPoint f x v := by
  apply sum_nonneg
  intro e _
  split
  · exact h e
  exact le_rfl

omit [Fintype V] [DecidableEq E] in
theorem atPoint_le (f : E → V) {x y : E → ℚ} (h : ∀ e, x e ≤ y e) (v : V) :
    atPoint f x v ≤ atPoint f y v := by
  apply sum_le_sum
  intro e _
  split
  · exact h e
  exact le_rfl

omit [Fintype V] [DecidableEq E] in
theorem atPoint_mul (f : E → V) (x : E → ℚ) (k : ℚ) (v : V) :
    atPoint f (fun i => k*x i) v = k * atPoint f x v := by
  simp [atPoint,mul_sum,mul_ite]

omit [DecidableEq E] in
theorem atPoint_price (f : E → V) (x : E → ℚ) (p : V → ℚ) :
    ∑ v, p v * atPoint f x v = ∑ e, p (f e) * x e := by
  simp only [atPoint,mul_sum,mul_ite,mul_zero]
  rw [sum_comm]
  simp

theorem atPoint_total (f : E → V) (x : E → ℚ) :
    ∑ v, atPoint f x v = ∑ e, x e := by
  simpa using atPoint_price f x (fun _ => 1)

theorem equalFlow.price {d : E → Edge V} {x : E → ℚ} (h : equalFlow d x) (p : V → ℚ) :
    ∑ e, p (d e).2 * x e = ∑ e, p (d e).1 * x e := by
  rw [← atPoint_price (fun e => (d e).2),← atPoint_price (fun e => (d e).1)]
  exact sum_congr rfl fun v _ => congrArg (p v * ·) (h v)

def drift (d : E → Edge V) (x : E → ℚ) (v : V) := inflow d x v - outflow d x v

omit [Fintype V] [DecidableEq E] in
theorem drift_real (d : E → Edge V) (x : E → ℚ) (v : V) :
    (drift d x v:ℝ) = ∑ e, (sign v (d e):ℝ) * vector x e := by
  simp [drift,inflow,outflow,atPoint,sign,sub_mul,ite_mul,sum_sub_distrib,vector]
  congr 1 <;> apply sum_congr rfl <;> intro e _ <;> split <;> simp

theorem drift_add (d : E → Edge V) (x y : E → ℚ) (v : V) :
    drift d (x+y) v = drift d x v + drift d y v := by
  apply Rat.cast_injective (α:=ℝ)
  simp [drift_real,vector,mul_add,sum_add_distrib]

theorem drift_sub (d : E → Edge V) (x y : E → ℚ) (v : V) :
    drift d (x-y) v = drift d x v - drift d y v := by
  apply Rat.cast_injective (α:=ℝ)
  simp [drift_real,vector,mul_sub,sum_sub_distrib]

theorem balanced_iff (P : Lab V E) (x : E → ℚ) :
    P.even (vector x) ↔ equalFlow P.atEdge x := by
  simp only [Lab.even,Lab.flux,Lab.incidence,← drift_real,Rat.cast_eq_zero,drift,
    sub_eq_zero,equalFlow]

theorem drift_divg (x : Edge V → ℚ) (v : V) :
    (drift id x v:ℝ) = divg (vector x) v := drift_real id _ _

theorem equal_iff (x : Edge V → ℚ) :
    equalFlow id x ↔ circ (vector x) := by
  simp only [circ,← drift_divg,Rat.cast_eq_zero,drift,sub_eq_zero,equalFlow]

structure Track (V E : Type) where
  ends : E → Edge V
  mass : E → ℚ
  fee : E → ℚ

namespace Track
structure OK (T : Track V E) : Prop where
  nn : ∀ e, 0 ≤ T.mass e
  nonneg : ∀ e, 0 ≤ T.fee e
  bal : equalFlow T.ends T.mass

def through (T : Track V E) := inflow T.ends T.mass
def total (T : Track V E) := ∑ e, T.fee e * T.mass e

theorem OK.through {T : Track V E} (a : T.OK) (v) : 0 ≤ T.through v :=
  atPoint_nn _ a.nn _

end Track
end Multi
