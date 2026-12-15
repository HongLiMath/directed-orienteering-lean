import BoxLP.MinimumCut
import BoxLP.Solver
open Finset
open scoped Classical
noncomputable section
namespace Multi
open PathTSP LP Exact
variable {V : Type} [Fintype V] [DecidableEq V] {B : ℕ}
  {x : Weights V} {q : Edge V → ℚ}

def qPrice (q : Edge V → ℚ) : Node V → ℚ :=
  Sum.elim (fun v => ∑ e : Edge V, if e.2 = v then q e else 0) (fun e => -q e)

theorem qPrice_eq (q : Edge V → ℚ) : vector (qPrice q) = price (vector q) := by
  funext i
  cases i <;> simp [vector,qPrice,price,apply_ite Rat.cast]

def nodeBits (m B : ℕ) := m*(B+1)+B
theorem poly_nodeBits : Poly₂ nodeBits :=
  fun a b => .add (.mul a (.add b (.num 1))) b

theorem price_size (s : inputOK B x) :
    inputOK (nodeBits (Fintype.card (Edge V)) B) (price x) := by
  rintro (v|e)
  · have t (e : Edge V) (_m : e ∈ univ) :
        Size B (if e.2 = v then x e else 0) := by
      split
      · exact s e
      exact Size.zero B
    exact (sum_size (S:=univ) t).mono (by simp [nodeBits])
  exact (s e).neg.mono (Nat.le_add_left ..)

def shoreLP (U : Finset V) (a : V) (B : ℕ) (q : Edge V → ℚ) :=
  tableLP (order U a) 0 (nodeBits (Fintype.card (Edge V)) B) (qPrice q)

def shore (U : Finset V) (a : V) (B : ℕ) (q : Edge V → ℚ) :=
  let y := (shoreLP U a B q).1.getD 0
  univ.filter fun v => y (Sum.inl v) = 1

def subWork (n m B : ℕ) :=
  solveWork (n+m) (inputSize (n+m) 0 (nodeBits m B)) (orderLimit (n+m)) 0

theorem poly_subWork : Poly₃ subWork := fun n m b =>
  poly_solveWork (.add n m) (poly_inputSize (.add n m) (.num 0) (poly_nodeBits m b))
    (poly_orderLimit.comp (.add n m)) (.num 0)

theorem shore_spec (U : Finset V) (a : V) (s : inputOK B (vector q)) :
    shore U a B q = best U a (vector q) ∧
    (shoreLP U a B q).2 ≤ subWork (Fintype.card V) (Fintype.card (Edge V)) B := by
  have p := price_size s
  rw [← qPrice_eq] at p
  have r := tableLP_ok (order_bound (implications V) {Sum.inl a} (fixedOut U)) p
  change (shoreLP U a B q).1.map vector = ideal (order U a) (vector (qPrice q)) ∧
    (shoreLP U a B q).2 ≤ _ at r
  constructor
  · rw [best,← qPrice_eq,← r.1,shore]
    cases (shoreLP U a B q).1 with
    | none => simp [nodes]
    | some y => ext v; simp [nodes,vector];exact_mod_cast Iff.rfl
  unfold subWork
  have k := order_count (implications V) {Sum.inl a} (fixedOut U)
  have h : Fintype.card (Node V) = Fintype.card V + Fintype.card (Edge V) :=
    Fintype.card_sum
  apply r.2.trans
  rw [← h]
  unfold solveWork storeSize localWork rowCount
  gcongr

omit [Fintype V] [DecidableEq V] in
theorem exactStored (s : inputOK B x) :
    vector (fun i => stored (x i)) = x := funext fun i => (s i).frac.1

end Multi
