import Rounding.Coordinates
import Rounding.Enumerate
open Finset
open scoped Classical
noncomputable section
namespace Multi.Coordinates
open PathTSP LP Exact
variable {V : Type} [Fintype V] [DecidableEq V]
    {A : Finset (Edge V)} {U : Finset V} {q c : Edge V → ℚ} {F : Finset (Finset V)}

def scale (c q : Edge V → ℚ) : ℚ :=
  ((Fintype.card V:ℚ)+1)*((∑ e, c e) + (∑ e, c e*q e) + 1)

def rhs (c q : Edge V → ℚ) (e : Edge V) := c e / scale c q
def support (q : Edge V → ℚ) := univ.filter fun e => 0 < q e

def restrictions (F : Finset (Finset V)) (c q : Edge V → ℚ) :=
  EqLP.rows (support q) (coeff F) (rhs c q)

def program (F : Finset (Finset V)) (c q : Edge V → ℚ) :=
  tableLP (restrictions F c q) (width (rhs c q)) (width (objective F)) (objective F)

def multipliers (F : Finset (Finset V)) (c q : Edge V → ℚ) : Var F → ℚ :=
  (program F c q).1.getD 0

def decode (F : Finset (Finset V)) (c q : Edge V → ℚ) (S : Finset V) : ℚ :=
  if h : S ∈ F then scale c q * multipliers F c q (.inr ⟨S,h⟩) else 0

def prices (U : Finset V) (c q : Edge V → ℚ) := decode (enumerate U q) c q

omit [DecidableEq V] in
theorem scale_eq (c q : Edge V → ℚ) :
    (scale c q:ℝ) = radix (vector c) (vector q) := by
  simp [scale,radix,budget,Farkas.mix,vector]

theorem decode_eq (F : Finset (Finset V)) (c q : Edge V → ℚ) :
    vector (decode F c q) =
    expand F (radix (vector c) (vector q)) (vector (multipliers F c q)) := by
  funext S
  by_cases h : S ∈ F <;> simp [decode,vector,h,expand,scale_eq]

theorem rows_eq (t : 0 < radix (vector c) (vector q)) {z : Var F → ℝ} :
    Feas (restrictions F c q) z ↔
    faithful F (vector c) (vector q) (radix (vector c) (vector q)) z := by
  rw [restrictions,EqLP.feasible,faithful]
  apply and_congr_right
  intro _
  simp only [support,mem_filter,mem_univ,true_and,rhs,Rat.cast_div,scale_eq,
    eq_div_iff t.ne',mul_comm _ (radix (vector c) (vector q))]
  apply forall_congr'
  intro e
  change (_ → _) ↔ (0 < (q e:ℝ) → _ = (c e:ℝ))
  rw [show (0 < q e) ↔ (0 < (q e:ℝ)) from by exact_mod_cast Iff.rfl]

theorem program_spec (F : Finset (Finset V)) (c q : Edge V → ℚ) :
    let r := program F c q
    let m := (restrictions F c q).card
    let n := Fintype.card (Var F)
    r.1.map vector = ideal (restrictions F c q) (vector (objective F)) ∧
    r.2 ≤ solveWork n (inputSize n (width (rhs c q)) (width (objective F))) m 0 :=
  tableLP_ok (EqLP.bound _ _ _ (coeff_small F)) (width_ok _)

theorem decode_optimal (p : ∀ e, 0 ≤ vector c e)
    (h : Multi.Optimal A U (vector c) (vector q)) (g : family U (vector q) F) :
    Canonical U (vector c) (vector q) (vector (decode F c q)) := by
  have r := radix_pos p h.feas.1
  have m := (program_spec F c q).1
  have t := ideal_ok (restrictions F c q) (vector (objective F))
  rw [← m] at t
  rw [decode_eq,multipliers]
  cases j : (program F c q).1 with
  | none =>
    rw [j] at t
    obtain ⟨y,o⟩ := h.priced
    obtain ⟨z,a,_⟩ := price_faithful h.feas p g o
    exact False.elim (t ⟨z,(rows_eq r).mpr a⟩)
  | some l =>
    rw [j] at t
    change Opt.LexMin _ _ (vector l) at t
    refine ⟨faithful_price g r ((rows_eq r).mp t.minimum.valid),fun y hy => ?_⟩
    obtain ⟨u,k,e⟩ := price_faithful h.feas p g hy
    rw [objective_eq,← e,objective_eq]
    exact mul_le_mul_of_nonneg_left (t.minimum.le _ ((rows_eq r).mpr k)) r.le

theorem prices_ok (p : ∀ e, 0 ≤ vector c e)
    (h : Multi.Optimal A U (vector c) (vector q)) :
    Canonical U (vector c) (vector q) (vector (prices U c q)) :=
  decode_optimal p h (fun _ => enumerate_ok h.feas)

theorem counts (U : Finset V) (c q : Edge V → ℚ) :
    Fintype.card (Var (enumerate U q)) ≤ Fintype.card V + Fintype.card V * Fintype.card V ∧
    (restrictions (enumerate U q) c q).card ≤ Fintype.card (Edge V) + Fintype.card (Edge V) := by
  refine ⟨?_,(EqLP.cardinal ..).trans (Nat.add_le_add (card_le_univ _) (card_le_univ _))⟩
  simpa [Var] using Nat.add_le_add_left (enum_card U q) (Fintype.card V)

end Multi.Coordinates
