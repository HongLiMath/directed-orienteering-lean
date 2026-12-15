import BoxLP.Rational

/-! Rational optimization over a box with a polynomial local row generator. -/
open Finset
open scoped Classical
noncomputable section
namespace PathTSP.Exact
open LP Ell

variable {I : Type} [Fintype I] [DecidableEq I] {H B L C : ℕ}
  {R : Finset (LP.Row I)} {o : Probe R} {f : Gen I} {c : I → ℚ}
  {Z : (I → ℝ) → Prop}

/-- Use the real generator only in the certification of the rational algorithm. -/
def realRows (f : Gen I) (x : I → ℝ) := f (fun i => stored (x i))

omit [Fintype I] [DecidableEq I] in
theorem realRows_eq (f : Gen I) (q : I → ℚ) : f q = realRows f (vector q) := by
  simp [realRows,vector]

theorem complete_run
    (h : Bounds R H) (p : inputOK B (vector c))
    (l : Local o (inputSize (Fintype.card I) H B) L Z)
    (e : Agrees o (inputSize (Fintype.card I) H B) (realRows f)) (C : ℕ) :
    let D := inputSize (Fintype.card I) H B
    let r := solveQ f H B L C c
    (r.1.map vector = ideal R (vector c)) ∧
    r.2 ≤ solveWork (Fintype.card I) D L C ∧
    Account o H B L C (solveWork (Fintype.card I) D L C) (vector c) (r.1.map vector) Z := by
  have a := Certified.account (certified h p l) C (fun x z => z)
  have g := (solveQ_eq (realRows_eq f) H B L C c).trans (numeric_eq a e)
  simp only [liftPair,Prod.mk.injEq] at g
  exact ⟨g.1,g.2.le.trans (a.2.1 _ p.denoms).2.1, g.1.symm ▸ a⟩

def tableLP (R : Finset (LP.Row I)) (H B : ℕ) (c : I → ℚ) :=
  solveQ (fun _ => R) H B R.card 0 c

theorem tableLP_ok (h : Bounds R H) (p : inputOK B (vector c)) :
    let r := tableLP R H B c
    r.1.map vector = ideal R (vector c) ∧
    r.2 ≤ solveWork (Fintype.card I) (inputSize (Fintype.card I) H B) R.card 0 := by
  have a := complete_run (o := explicitRows R) (Z := fun _ => True) (f:=fun _ => R)
    (L:=R.card) h p (fun _ _ _ => ⟨le_rfl,trivial⟩) (fun _ _ _ => rfl) 0
  exact ⟨a.1,a.2.1⟩

/-- Binary widths in the same convention as the local PathTSP project. -/
def bits (q : ℚ) := max (q.num.natAbs.log2 + 1) (q.den.log2 + 1)
theorem fracBits (q : ℚ) : Size (bits q) (q:ℝ) :=
  rat_size (Nat.lt_log2_self.le.trans (Nat.pow_le_pow_right (by norm_num) (le_max_right ..)))
    (Nat.lt_log2_self.le.trans (Nat.pow_le_pow_right (by norm_num) (le_max_left ..)))

def width (c : I → ℚ) := univ.sup fun i => bits (c i)
omit [DecidableEq I] in
theorem width_ok (c : I → ℚ) : inputOK (width c) (vector c) :=
  fun i => (fracBits (c i)).mono (le_sup (f:=fun i => bits (c i)) (mem_univ i))

end PathTSP.Exact
