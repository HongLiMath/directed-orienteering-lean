import BoxLP.Costs

/- Adapted from the local PathTSP-Lean project, Lean 4.19. See the provenance index. -/
-- Tables
open Finset
open scoped Classical
noncomputable section
namespace PathTSP.Tables

variable {I J : Type} [Fintype I] [DecidableEq I]

def store [DecidableEq J] (K : Finset I) (f : I → J) := K.image fun i => (i,f i)

omit [Fintype I] [DecidableEq I] in
theorem distinct (K : Finset I) (f : I → J) :
    Set.InjOn (fun i => (i,f i)) (K : Set I) := fun _ _ _ _ h => congrArg Prod.fst h

theorem entries [DecidableEq J] (K : Finset I) (f : I → J) : (store K f).card = K.card :=
  card_image_of_injOn (distinct K f)
end PathTSP.Tables
end

-- QMatrix
open Finset Matrix
open scoped Classical
noncomputable section
namespace PathTSP.Exact
open LP Ell

variable {I : Type} [Fintype I] [DecidableEq I] {B D L k : ℕ}


def vector (q : I → ℚ) (i : I) : ℝ := q i
def matrix (P : Matrix I I ℚ) : Matrix I I ℝ := Matrix.of fun i j => P i j

def access (A : Finset ((Option I × I) × ℚ)) (j : Option I) (i : I) :=
  ∑ z ∈ A, if z.1 = (j,i) then z.2 else 0

theorem access_eq (f : Option I × I → ℚ) (j : Option I) (i : I) :
    access (Tables.store univ f) j i = f (j,i) := by
  rw [access,Tables.store,sum_image (Tables.distinct _ _)]
  simp

def right (P : Matrix I I ℚ) (d : I → ℚ) : Option I → I → ℚ
  | none => d
  | some j => fun i => P i j

def extend (P : Matrix I I ℚ) (i : I) (z d x : I → ℚ) (a : I) : ℚ :=
  let v := fun k => (if k = i then 1 else 0) - z k
  x a + (d i - ∑ k, P i k*x k) / (∑ k, P i k*v k) * v a

def array (P : Matrix I I ℚ) (d : I → ℚ) :
    List I → Finset ((Option I × I) × ℚ)
  | [] => Tables.store univ (fun _ => 0)
  | i::l =>
    let old := access (array P d l)
    Tables.store univ (fun z => extend P i (old (some i)) (right P d z.1) (old z.1) z.2)

theorem right_eq (P : Matrix I I ℚ) (d : I → ℚ) (j : Option I) :
    vector (right P d j) = LP.column (matrix P) (vector d) j := by
  cases j with
  | none => rfl
  | some y =>
    funext i
    rw [LP.column,LP.col,Ell.unit,mulVec_single_one];rfl

theorem extend_eq (P : Matrix I I ℚ) (i : I) (z d x : I → ℚ) :
    vector (extend P i z d x) = LP.eliminate (matrix P) i (vector z) (vector d) (vector x) := by
  funext a
  simp [vector,extend,LP.eliminate,LP.direction,Ell.unit,Pi.single_apply,mulVec,dotProduct,matrix,
    apply_ite Rat.cast]

theorem array_eq (P : Matrix I I ℚ) (d : I → ℚ) (l : List I) (j : Option I) :
    vector (access (array P d l) j) = systems (matrix P) (vector d) l j := by
  induction l generalizing j with
  | nil => funext i;simp [array,vector,access_eq,systems]
  | cons i l ih =>
    simp only [array,show ∀ (f : Option I × I → ℚ) j, access (Tables.store univ f) j =
      fun k => f (j,k) from fun f j => funext (access_eq f j),systems]
    rw [extend_eq,right_eq,ih,ih]

theorem array_card (P : Matrix I I ℚ) (d : I → ℚ) (l : List I) :
    (array P d l).card = (Fintype.card I+1)*Fintype.card I := by
  cases l <;> simp [array,Tables.entries]

def fit (B : ℕ) (q : ℚ) := q.den ≤ 2^B ∧ q.num.natAbs ≤ 2^B

theorem fit_of_size {q : ℚ} (h : Size B (q:ℝ)) : fit B q := by
  obtain ⟨_,p,r⟩ := h.frac
  rw [stored_cast] at p r
  constructor
  · exact_mod_cast p
  have k : |q.num| ≤ (2:ℤ)^B := by exact_mod_cast r
  have u := k
  rw [← Int.natCast_natAbs] at u
  exact_mod_cast u

theorem array_fit (P : Matrix I I ℚ) (d : I → ℚ) (l : List I) (a : l.Nodup)
    (p : Proper (matrix P)) (h : ∀ i j, Size B (matrix P i j)) (t : inputOK B (vector d)) :
    ∀ z ∈ array P d l, fit (solutionBits (Fintype.card I) B) z.2 := by
  have y (j i) : fit (solutionBits (Fintype.card I) B) (access (array P d l) j i) := by
    have r := systems_small p h t a j i
    rw [← array_eq] at r
    exact fit_of_size r
  have x (f : Option I × I → ℚ) (h' : array P d l = Tables.store univ f) :
      ∀ z ∈ array P d l, fit (solutionBits (Fintype.card I) B) z.2 := by
    rw [h'] at y ⊢
    rintro z hz
    obtain ⟨⟨j,i⟩,_,rfl⟩ := mem_image.mp hz
    simpa [access_eq] using y j i
  cases l <;> exact x _ rfl

end PathTSP.Exact
end

-- QShape
open Finset Matrix
open scoped Classical
noncomputable section
namespace PathTSP.Exact
open LP Ell

variable {I : Type} [Fintype I] [DecidableEq I] {B D L k : ℕ}


structure State (I : Type) where
  p : Matrix I I ℚ
  r : I → ℚ

def castState (m : State I) : Shape I := ⟨matrix m.p,vector m.r⟩
def init (I : Type) [Fintype I] [DecidableEq I] : State I :=
  ⟨Matrix.of fun i j => if i = j then 1 / 2^(Fintype.card I+2) else 0,0⟩

theorem init_eq (I : Type) [Fintype I] [DecidableEq I] :
    castState (init I) = Shape.start I := by
  simp only [init,castState,Shape.start,Shape.mk.injEq]
  constructor
  · ext i j
    by_cases k : i = j <;> simp [matrix,k,radius]
  funext i;simp [vector]

def diagonal (n : ℕ) (q : ℚ) :=
  let S := (range (2*n+1)).filter fun i => (2^i / 2^n : ℚ)^2 ≤ q
  let i := if h : S.Nonempty then S.max' h else 0
  (2:ℚ)^i / 2^n

theorem diagonal_eq (n : ℕ) (q : ℚ) : (diagonal n q:ℝ) = scale n q := by
  have e : ((range (2*n+1)).filter fun i => (2^i / 2^n : ℚ)^2 ≤ q) = scales n q := by
    ext i
    simp only [scales,mem_filter]
    exact and_congr_right fun _ => by
      rw [← Rat.cast_le (K:=ℝ)]
      push_cast
      rfl
  dsimp only [diagonal]
  rw [e]
  unfold scale index
  push_cast
  rfl

def linear (m : State I) (q : I → ℚ) := access (array m.p q univ.toList) none

theorem linear_eq (m : State I) (q : I → ℚ) :
    vector (linear m q) = gauss (castState m) (vector q) := array_eq ..

def update (B k : ℕ) (m : State I) (q : I → ℚ) (d : ℚ) : State I :=
  let n := Fintype.card I
  let b : ℚ := 1/(64*n)
  let a := 1-8*b^2
  let y := linear m q
  let l := diagonal (height n B k) (∑ i, q i*y i)
  ⟨Matrix.of fun i j => a * m.p i j + b/l^2 * (q i * q j),
    fun i => a * m.r i + (b*d/l^2 - b/l) * q i⟩

theorem update_eq (B k : ℕ) (m : State I) (q : I → ℚ) (d : ℚ) :
    castState (update B k m q d) = nextShape B k (castState m) (vector q) d := by
  have eq : ((∑ i, q i*linear m q i:ℚ):ℝ) = vector q ⬝ᵥ gauss (castState m) (vector q) := by
    rw [← linear_eq]
    simp [dotProduct,vector]
  simp only [update,castState,Shape.mk.injEq,nextShape,Shape.update] at *
  constructor
  · ext i j
    simp only [matrix,of_apply,Rat.cast_add,Rat.cast_mul,Rat.cast_sub,Rat.cast_pow,Rat.cast_div,
      Rat.cast_one,Rat.cast_natCast,diagonal_eq,eq,Ell.bump,Matrix.add_apply,smul_apply,smul_eq_mul,
      outer_apply,retain,rate,vector]
    norm_num
  funext i
  simp only [Rat.cast_add,Rat.cast_mul,Rat.cast_sub,Rat.cast_pow,Rat.cast_div,Rat.cast_one,
    Rat.cast_natCast,diagonal_eq,eq,adjust,Pi.add_apply,Pi.smul_apply,smul_eq_mul,retain,rate,vector]
  norm_num

def clamp (x : I → ℚ) := fun i => min (max (x i) 0) 1

omit [Fintype I] [DecidableEq I] in
theorem clamp_eq (x : I → ℚ) : vector (clamp x) = clip (vector x) := by
  funext i
  simp [vector,clamp,clip]

def violated (A : Finset (LP.Row I)) (x : I → ℚ) (n : ℕ) :=
  A.filter fun r => 1/2^n < (∑ i, r.a i * x i) - r.b

omit [DecidableEq I] in
theorem violated_eq (A : Finset (LP.Row I)) (x : I → ℚ) (n : ℕ) :
    violated A x n = fails A (vector x) n := by
  ext r
  simp only [violated,fails,mem_filter,LP.Row.score,LP.Row.normal,vector,radius,dotProduct]
  exact and_congr_right fun _ => by
      rw [← Rat.cast_lt (K:=ℝ)]
      push_cast
      rfl

end PathTSP.Exact
end

-- QTest
open Finset Matrix
open scoped Classical
noncomputable section
namespace PathTSP.Exact
open LP Ell

variable {I : Type} [Fintype I] [DecidableEq I] {B D L k : ℕ}


inductive Action (I : Type) where
  | yes
  | no
  | plane (q : I → ℚ) (d : ℚ)

def view : Action I → Response I
  | .yes => .yes
  | .no => .no
  | .plane q d => .plane (vector q) d

def toPlane (t : ℕ) (r : LP.Row I) : Action I :=
  if ∀ i, r.a i = 0 then .no
  else .plane (fun i => r.a i) (r.b + 1/2^t)

omit [DecidableEq I] in
theorem toPlane_eq (t : ℕ) (r : LP.Row I) :
    view (toPlane t r) = respond t r := by
  have e : (∀ i, r.a i = 0) ↔ r.normal = 0 := by simp [funext_iff,LP.Row.normal]
  rw [toPlane,respond,if_congr e rfl rfl]
  split
  · rfl
  simp [view,vector,LP.Row.normal,radius,funext_iff]

def answer (B : ℕ) (x : I → ℚ) (U : Finset (LP.Row I)) : Action I :=
  let t := tolerance (Fintype.card I) B
  if h : (violated (border I) x t).Nonempty then toPlane t (selectRow h)
  else if k : (violated U (clamp x) (precision (Fintype.card I) B)).Nonempty then
    toPlane t (selectRow k)
  else .yes

theorem answer_eq (B : ℕ) (x : I → ℚ) (U : Finset (LP.Row I)) :
    view (answer B x U) = answerAt B (vector x) U := by
  simp only [answer,answerAt,violated_eq,clamp_eq]
  split
  · exact toPlane_eq ..
  split
  · exact toPlane_eq ..
  rfl

abbrev Gen (I : Type) := (I → ℚ) → Finset (LP.Row I)

def iter (f : Gen I) (C : ℕ) (j : Ticket I) (k : ℕ) (m : State I) :=
  let n := Fintype.card I
  let y := linear m m.r
  let A := f (clamp y) ∪ j.rows
  let fee := stepWork n + (2 * height n j.bits k + 1) + (n+1)*(border I ∪ A).card + C
  (answer j.bits y A,fee)

def run (f : Gen I) (C : ℕ) (j : Ticket I) : ℕ → ℕ → State I → Bool × ℕ
  | 0, _, _ => (false,0)
  | t+1, k, m =>
    let a := iter f C j k m
    match a.1 with
    | .yes => (true,a.2)
    | .no => (false,a.2)
    | .plane q d =>
      let b := run f C j t (k+1) (update j.bits k m q d)
      (b.1, a.2+b.2)

variable {f : Gen I} {g : Generator I}

theorem iter_eq (e : ∀ q, f q = g (vector q)) (C : ℕ) (j : Ticket I) (k : ℕ) (m : State I) :
    roundStep g C j k (castState m) = (view (iter f C j k m).1,(iter f C j k m).2) := by
  simp only [roundStep,iter,answer_eq,e,clamp_eq,linear_eq]
  rfl

theorem run_eq (e : ∀ q, f q = g (vector q)) (C : ℕ) (j : Ticket I) (t k : ℕ) (m : State I) :
    run f C j t k m = cutLoop g C j t k (castState m) := by
  induction t generalizing k m with
  | zero => rfl
  | succ t ih =>
    simp only [run,cutLoop,iter_eq e]
    cases a : (iter f C j k m).1 with
    | yes | no => rfl
    | plane q d => simp only [view,ih,update_eq]

def decideRows (f : Gen I) (C : ℕ) (j : Ticket I) :=
  let z := run f C j (iterations (Fintype.card I) j.bits) 0 (init I)
  (z.1,Fintype.card I+1+z.2)

theorem test_eq (e : ∀ q, f q = g (vector q)) (C : ℕ) (j : Ticket I) :
    decideRows f C j = LP.test g C j := by
  rw [decideRows,run_eq e,init_eq];rfl

end PathTSP.Exact
end

-- QOptimize
open Finset Matrix
open scoped Classical
noncomputable section
namespace PathTSP.Exact
open LP Ell

variable {I : Type} [Fintype I] [DecidableEq I] {B D L k : ℕ}


variable {f : Gen I} {g : Generator I}

def reconstruct : ℕ → ℚ → ℚ → ℕ × ℕ
  | 0, _, _ => (0,1)
  | n+1, l, u =>
    if (⌈l⌉₊:ℚ) ≤ u then (⌈l⌉₊,1)
    else
      let k := ⌊l⌋₊
      let r := reconstruct n (1 / (u-k)) (1 / (l-k))
      (k*r.1 + r.2,r.1)

theorem reconstruct_eq (n : ℕ) (l u : ℚ) :
    reconstruct n l u = recover n l u := by
  induction n generalizing l u with
  | zero => rfl
  | succ n ih =>
    simp only [reconstruct,recover,ih]
    have e : ((⌈l⌉₊:ℚ) ≤ u) ↔ (⌈l⌉₊:ℝ) ≤ u := by rw [← Rat.cast_le (K:=ℝ)];push_cast;rfl
    rw [if_congr e rfl rfl]
    simp only [← Int.ceil_toNat,← Int.floor_toNat,Rat.ceil_cast,Rat.floor_cast,
      Rat.cast_div,Rat.cast_one,Rat.cast_sub,Rat.cast_natCast]

def binary (f : Gen I) (D C : ℕ) (U : Finset (LP.Row I)) (w : I → ℤ) : ℕ → ℕ → ℕ × ℕ
  | 0, start => (start,0)
  | k+1, start =>
    let mid := start + 2^k
    let a := decideRows f C (testAt D U w mid)
    let r := binary f D C U w k (if a.1 then start else mid)
    (r.1, a.2 + r.2)

theorem binary_eq (e : ∀ q, f q = g (vector q)) (D C : ℕ) (U : Finset (LP.Row I))
    (w : I → ℤ) (k i : ℕ) : binary f D C U w k i = bisectEval g D C U w k i := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih => simp only [binary,bisectEval,test_eq e,ih]

def valueAt (f : Gen I) (D C : ℕ) (U : Finset (LP.Row I)) (w : I → ℤ) :=
  let n := Fintype.card I
  let d := factor (vertexBits n D)
  let t := binary f D C U w (bisections n D) d
  (reconstruct (bisections n D) (t.1/(d:ℚ)) (((t.1:ℚ)+1)/d), t.2)

theorem value_eq (e : ∀ q, f q = g (vector q)) (D C : ℕ) (U : Finset (LP.Row I)) (w : I → ℤ) :
    valueAt f D C U w = selectEval g D C U w := by
  simp [valueAt,selectEval,binary_eq e,reconstruct_eq]

def pinAll (f : Gen I) (D C : ℕ) : List I → Finset (LP.Row I) → (I → ℚ) × ℕ
  | [], _ => (0,0)
  | i :: l, U =>
    let w := coordinate i
    let z := valueAt f D C U w
    let t := pinAll f D C l (pinned D U w z.1)
    (Function.update t.1 i ((z.1.1:ℚ)/z.1.2 - offset (Fintype.card I) D),z.2 + t.2)

theorem pinAll_eq (e : ∀ q, f q = g (vector q)) (D C : ℕ) (l : List I) (U : Finset (LP.Row I)) :
    fillEval g D C l U = (vector (pinAll f D C l U).1,(pinAll f D C l U).2) := by
  induction l generalizing U with
  | nil => simp only [fillEval,pinAll,Prod.mk.injEq,and_true];funext i;simp [vector]
  | cons i l ih =>
    simp only [pinAll,fillEval,ih,value_eq e,Prod.mk.injEq,and_true]
    funext j
    by_cases m : j = i <;> simp [vector,m,Function.update,LP.scalar]

def integerize (c : I → ℚ) := fun i => ⌊|∏ j, ((c j).den:ℚ)| * c i⌋

omit [DecidableEq I] in
theorem integerize_eq (c : I → ℚ) :
    integerize c = encode (vector c) (denominators (vector c)) := by
  funext i
  rw [integerize,← Rat.floor_cast (α := ℝ)]
  simp only [encode,denominators,vector,scaleBy,stored_cast,Rat.cast_mul,Rat.cast_abs,
    Rat.cast_prod,Rat.cast_natCast]

def solveQ (f : Gen I) (H B L C : ℕ) (c : I → ℚ) :=
  let n := Fintype.card I
  let D := inputSize n H B
  let w := integerize c
  let a := decideRows f C ⟨D,∅⟩
  let base := storeSize n D L + recoveryWork n D
  if a.1 then
    let z := valueAt f D C ∅ w
    let t := pinAll f D C univ.toList (pinned D ∅ w z.1)
    (some t.1,base+(a.2+(z.2+t.2)))
  else (none,base+a.2)

def liftPair (r : Option (I → ℚ) × ℕ) := (r.1.map vector,r.2)

theorem solveQ_eq (e : ∀ q, f q = g (vector q)) (H B L C : ℕ) (c : I → ℚ) :
    liftPair (solveQ f H B L C c) = numeric g H B L C (vector c) := by
  simp only [liftPair,solveQ,numeric,launch,test_eq e,value_eq e,integerize_eq,pinAll_eq e]
  split <;> rfl

end PathTSP.Exact
end

-- QTrace
open Finset Matrix
open scoped Classical
noncomputable section
namespace PathTSP.Exact
open LP Ell

variable {I : Type} [Fintype I] [DecidableEq I] {B D L k : ℕ}


variable {R : Finset (LP.Row I)} {o : Probe R} {Z : (I → ℝ) → Prop}
  {j : Ticket I} {m : State I} {f : Gen I} {g : Generator I}
  {w : I → ℤ} {r : Option (I → ℝ)} {C : ℕ}

def history (f : Gen I) (C : ℕ) (j : Ticket I) :
    ℕ → ℕ → State I → List (ℕ × State I)
  | 0, _, _ => []
  | t+1, k, m =>
    (k,m) :: match (iter f C j k m).1 with
    | .plane q d => history f C j t (k+1) (update j.bits k m q d)
    | _ => []

def logQ (f : Gen I) (C : ℕ) (j : Ticket I) :=
  history f C j (iterations (Fintype.card I) j.bits) 0 (init I)

def lift (p : ℕ × State I) := (p.1,castState p.2)

theorem history_eq (e : ∀ q, f q = g (vector q)) (a : Agrees o D g) (b : GoodTicket R D j)
    (u : Reached (o.add j.rows) j.bits k (castState m)) {t : ℕ}
    (l : t+k ≤ iterations (Fintype.card I) j.bits) (C : ℕ) :
    (history f C j t k m).map lift = track (o.add j.rows) j.bits t k (castState m) := by
  induction t generalizing k m with
  | zero => rfl
  | succ t ih =>
    have z := congrArg Prod.fst ((round_eq a b k u C).symm.trans (iter_eq e C j k m))
    dsimp only at z
    rw [history,track,List.map_cons,z]
    cases y : (iter f C j k m).1 with
    | yes | no => rfl
    | plane q d =>
      rw [y,view] at z
      have r : castState (update j.bits k m q d) =
          move j.bits k (castState m) (vector q) d :=
        (update_eq ..).trans (next_eq (u.sized b.2.2).1.proper ..)
      have t' := ih (m:=update j.bits k m q d) (k:=k+1)
        (by rw [r];exact u.next (by omega) z) (by omega)
      rw [r] at t'
      simp only [view,t',lift]

theorem log_eq (e : ∀ q, f q = g (vector q)) (a : Agrees o D g) (b : GoodTicket R D j) (C : ℕ) :
    (logQ f C j).map lift = tour o j := by
  rw [logQ,history_eq e a b (by rw [init_eq];exact .initial) (by simp),init_eq];rfl

theorem log_charge (f : Gen I) (C : ℕ) (j : Ticket I) (t k : ℕ) (m : State I) :
    (run f C j t k m).2 =
      ((history f C j t k m).map (fun z => (iter f C j z.1 z.2).2)).sum := by
  induction t generalizing k m with
  | zero => rfl
  | succ t ih =>
    rw [run,history]
    dsimp only
    cases y : (iter f C j k m).1 <;> simp [ih]

theorem log_count (e : ∀ q, f q = g (vector q)) (a : Agrees o D g) (u : Run o D L Z w r)
    (C : ℕ) :
    ((record o D w).2.map fun j => (logQ f C j).length).sum ≤ callsBound (Fintype.card I) D := by
  refine le_trans (le_of_eq ?_) u.probes
  rw [queries]
  congr 1
  apply List.map_congr_left
  intro h v
  rw [← List.length_map (f:=lift),log_eq e a (u.individual _ v).1,(tour_count o h).1]

theorem actual_state (e : ∀ q, f q = g (vector q)) (a : Agrees o D g) (u : Run o D L Z w r)
    (v : j ∈ (record o D w).2) (z : (k,m) ∈ logQ f C j) :
    Reached (o.add j.rows) j.bits k (castState m) ∧ Frame o D L Z j k (castState m) ∧
    (∀ i l, fit (solveLevels (Fintype.card I) D) (m.p i l)) ∧
    (∀ i, fit (solveLevels (Fintype.card I) D) (m.r i)) ∧
    ∀ q : I → ℚ, inputOK (solveLevels (Fintype.card I) D) (vector q) →
      ∀ l : List I, l.Nodup → ∀ y ∈ array m.p q l, fit (tableBits (Fintype.card I) D) y.2 := by
  obtain ⟨b,p⟩ := u.individual _ v
  have j' := List.mem_map_of_mem (f:=lift) z
  rw [log_eq e a b] at j'
  have t : Reached (o.add j.rows) j.bits k (castState m) := (tour_count o j).2 _ j'
  have h := p _ _ t
  exact ⟨t,h,fun i l => fit_of_size (h.state.1 i l),fun i => fit_of_size (h.state.2 i),
    fun q q' l n => array_fit m.p q l n (t.sized b.2.2).1.proper h.state.1 q'⟩

end PathTSP.Exact
end
