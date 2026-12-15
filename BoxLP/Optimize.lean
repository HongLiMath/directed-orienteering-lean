import BoxLP.Rows
import BoxLP.Shore

/-! Exact rational MD optimization. Only O(n) cut queries are generated at a test. -/
open Finset
open scoped Classical
noncomputable section
namespace Multi
open PathTSP LP Exact
variable {V : Type} [Fintype V] [DecidableEq V]
  {A : Finset (Edge V)} {U : Finset V} {B : ℕ} {x : Weights V} {c : Edge V → ℚ}

def qRows (A : Finset (Edge V)) (U : Finset V) (d : ℕ) (q : Edge V → ℚ) :=
  base A ∪ U.image (fun a => demand (shore U a d q))

def qBits (m B : ℕ) := peak m (inputSize m (m+1) B)

def queries (n m B : ℕ) :=
  n*(subWork n m (qBits m B) + (n+m+1)^3) + (n+m+1)^3

def work (n m B : ℕ) :=
  solveWork m (inputSize m (m+1) B) (localBound n m) (queries n m B)

theorem poly_qBits : Poly₂ qBits :=
  fun m b => poly_peak m (poly_inputSize m (.add m (.num 1)) b)

theorem poly_queries : Poly₃ queries := by
  intro u v w n m b
  have t := ((n.add m).add (.num 1)).pow 3
  exact (n.mul ((poly_subWork n m (poly_qBits m b)).add t)).add t

theorem poly_work : Poly₃ work := fun n m b =>
  poly_solveWork m (poly_inputSize m (.add m (.num 1)) b)
    (.add (.add (.add n n) m) n) (poly_queries n m b)

/-- With an explicit allowance for each smaller order problem. -/
def optimize (A : Finset (Edge V)) (U : Finset V) (B : ℕ) (c : Edge V → ℚ) :=
  let n := Fintype.card V
  let m := Fintype.card (Edge V)
  solveQ (qRows A U (qBits m B)) (limit V) B (localBound n m) (queries n m B) c

def Child (U : Finset V) (B : ℕ) (x : Weights V) :=
  let n := Fintype.card V
  let m := Fintype.card (Edge V)
  let y := fun e => stored (x e)
  let b := qBits m B
  (∀ a ∈ U, shore U a b y = best U a x) ∧
  (∑ a ∈ U, (shoreLP U a b y).2) ≤ queries n m B

theorem child_ok (U : Finset V) (s : inputOK (qBits (Fintype.card (Edge V)) B) x) :
    Child U B x := by
  let y := fun e => stored (x e)
  have h : vector y = x := exactStored s
  have k (a : V) := shore_spec U a (q:=y) (B:=qBits (Fintype.card (Edge V)) B)
    (by rw [h]; exact s)
  refine ⟨fun a _ => (k a).1.trans (by rw [h]),?_⟩
  have u := sum_le_sum (s:=U) fun a (_ : a ∈ U) => (k a).2
  rw [sum_const,nsmul_eq_mul] at u
  exact u.trans ((Nat.mul_le_mul (card_le_univ _) (Nat.le_add_right ..)).trans
    (Nat.le_add_right ..))

theorem real_eq (A : Finset (Edge V)) (U : Finset V) (B : ℕ) :
    Agrees (inspector A U) (inputSize (Fintype.card (Edge V)) (limit V) B)
      (realRows (qRows A U (qBits (Fintype.card (Edge V)) B))) := by
  intro x _ s
  have g := (child_ok (B:=B) U s).1
  unfold realRows qRows
  apply congrArg (base A ∪ ·)
  exact image_congr fun a ha => congrArg demand (g a ha)

theorem optimize_spec (A : Finset (Edge V)) (U : Finset V)
    (s : inputOK B (vector c)) :
    let n := Fintype.card V
    let m := Fintype.card (Edge V)
    let r := optimize A U B c
    r.1.map vector = ideal (master A U) (vector c) ∧
      r.2 ≤ work n m B ∧
      Account (inspector A U) (limit V) B (localBound n m) (queries n m B)
        (work n m B) (vector c) (r.1.map vector) (Child U B) :=
  complete_run (master_bound A U) s
    (fun x _ h => ⟨checks_count A U x,child_ok U h⟩) (real_eq A U B) _

def norm (x : Weights V) : Weights V := fun e => x e / (limit V:ℝ)

theorem normalizes (h : Adm A U x) :
    ∃ z, Feas (master A U) z ∧ scaleUp z ≤ x := by
  obtain ⟨y,hy,l,k⟩ := bounded h
  have p := factor_pos V
  have e : scaleUp (norm y) = y := funext fun i => mul_div_cancel₀ _ p.ne'
  refine ⟨norm y,master_eq.mpr ⟨?_,e.symm ▸ hy⟩,le_trans e.le l⟩
  exact fun i => ⟨div_nonneg (hy.1 i) p.le,(div_le_one p).mpr (k i)⟩

omit [DecidableEq V] in
theorem scaled_cost (w y : Weights V) :
    cost w (scaleUp y) = (limit V:ℝ) * cost w y := by
  simp only [cost,scaleUp,mul_sum]
  apply sum_congr rfl
  intro i _
  ring

def dense (A : Finset (Edge V)) (U : Finset V) (c : Edge V → ℚ) (e : Edge V) :=
  (limit V:ℚ) * ((optimize A U (width c) c).1.getD 0) e

theorem dense_spec (p : ∀ e, 0 ≤ c e) (k : ∃ x, Adm A U x) :
    let y := vector (dense A U c)
    Adm A U y ∧ ∀ x, Adm A U x → cost (vector c) y ≤ cost (vector c) x := by
  have r := (optimize_spec A U (width_ok c)).1
  have t := ideal_ok (master A U) (vector c)
  rw [← r] at t
  have g : vector (dense A U c) =
      scaleUp (vector (((optimize A U (width c) c).1).getD 0)) := by
    funext e
    simp [vector,dense,scaleUp]
  dsimp only
  rw [g]
  cases m : (optimize A U (width c) c).1 with
  | none =>
    rw [m] at t
    obtain ⟨x,hx⟩ := k
    obtain ⟨y,hy,_⟩ := normalizes hx
    exact False.elim (t ⟨y,hy⟩)
  | some z =>
    rw [m] at t
    change Opt.LexMin _ _ (vector z) at t
    refine ⟨(master_eq.mp t.minimum.valid).2,fun x hx => ?_⟩
    obtain ⟨w,hw,le⟩ := normalizes hx
    refine le_trans (b:=cost (vector c) (scaleUp w)) ?_ ?_
    · rw [scaled_cost,scaled_cost]
      exact mul_le_mul_of_nonneg_left (t.minimum.le _ hw) (factor_pos V).le
    exact sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (le i)
      (by change 0 ≤ (c i:ℝ);exact_mod_cast p i))

end Multi
