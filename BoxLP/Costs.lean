import BoxLP.Runs

/- Adapted from the local PathTSP-Lean project, Lean 4.19. See the provenance index. -/
-- Charges
open Finset Matrix
open scoped Classical
noncomputable section
namespace PathTSP.LP
open Ell

variable {I : Type} [Fintype I] [DecidableEq I] {B H n : ℕ}
    {x y z d c : I → ℝ} {r : Row I} {R U T : Finset (Row I)}


/-- Enumeration of the ellipsoid calls made by a single feasibility test.
The enumeration is for accounting, and includes the last probe. -/
def track (o : Probe R) (B : ℕ) : ℕ → ℕ → Shape I → List (ℕ × Shape I)
  | 0, _, _ => []
  | t+1, k, m =>
    (k,m) :: match query o B m.center with
    | .plane q d => track o B t (k+1) (move B k m q d)
    | _ => []

variable {o : Probe R} {k t D L C : ℕ} {m : Shape I}
  {Z : (I → ℝ) → Prop} {w : I → ℤ} {r' : Option (I → ℝ)}

theorem track_ok (e : Reached o B k m) (b : t+k ≤ iterations (Fintype.card I) B) :
    (track o B t k m).length = (runCuts (query o B) B t k m).2 ∧
    ∀ a ∈ track o B t k m, Reached o B a.1 a.2 := by
  induction t generalizing k m with
  | zero => simp [track,runCuts]
  | succ t ih =>
    rw [track,runCuts]
    cases a : query o B m.center with
    | yes | no => simp [e]
    | plane q d =>
      have u := ih (.next e (by omega) a) (by omega)
      refine ⟨congrArg Nat.succ u.1,fun z l => ?_⟩
      rcases List.mem_cons.mp l with rfl | l
      · exact e
      exact u.2 _ l

def tour (o : Probe R) (j : Ticket I) :=
  track (o.add j.rows) j.bits (iterations (Fintype.card I) j.bits) 0 (Shape.start I)

theorem tour_count (o : Probe R) (j : Ticket I) :
    (tour o j).length = (fire o j).2 ∧
    ∀ a ∈ tour o j, Reached (o.add j.rows) j.bits a.1 a.2 :=
  track_ok .initial (by simp)

theorem sum_bound {A : Type} (l : List A) {f : A → ℕ} {a : ℕ} (h : ∀ j ∈ l, f j ≤ a) :
    (l.map f).sum ≤ l.length * a := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.length_cons,add_mul,one_mul,add_comm]
    exact Nat.add_le_add (h _ (List.mem_cons_self ..))
      (ih fun j m => h _ (List.mem_cons_of_mem _ m))

/-- In the finite array model, dot products are evaluated by a scan.
Each of the two solves starts at the all-zero table and uses n extension
steps, with n+1 right hand sides. We reserve both even on the last query. -/
def linCells (n : ℕ) := (n+1)*(n+1)*n
theorem poly_linCells : Poly linCells :=
  ((fun a : Poly (fun i => i) => (Poly.mul (Poly.mul (Poly.add a (Poly.num 1)) (Poly.add a (Poly.num 1))) a)) Poly.id)

def linWork (n : ℕ) := linCells n * (2*n+4)
theorem poly_linWork : Poly linWork :=
  ((fun a : Poly (fun i => i) => (Poly.mul (poly_linCells.comp a) (Poly.add (Poly.mul (Poly.num 2) a) (Poly.num 4)))) Poly.id)

def stepWork (n : ℕ) := 2*linWork n + n*n + n + 1
theorem poly_stepWork : Poly stepWork :=
  ((fun a : Poly (fun i => i) => (Poly.add (Poly.add (Poly.add (Poly.mul (Poly.num 2) (poly_linWork.comp a)) (Poly.mul a a)) a) (Poly.num 1))) Poly.id)

def localWork (n D L : ℕ) := stepWork n + scaleCount n D + (n+1)*rowCount n L
theorem poly_localWork : Poly₃ localWork :=
  fun a b c => (Poly.add (Poly.add (poly_stepWork.comp a) (poly_scaleCount a b)) (Poly.mul (Poly.add a (Poly.num 1)) (poly_rowCount a c)))

def recoveryWork (n D : ℕ) := (n+1)*(bisections n D+1)
theorem poly_recoveryWork : Poly₂ recoveryWork :=
  fun a b => (Poly.mul (Poly.add a (Poly.num 1)) (Poly.add (poly_bisections a b) (Poly.num 1)))

def storeSize (n D L : ℕ) := n + D + L + reconBits (digits n D) (vertexBits n D) + queryBits n D + peak n D + solveLevels n D + tableBits n D + scoreBits n D + scaleCount n D + tolerance n (queryBits n D) + 1
theorem poly_storeSize : Poly₃ storeSize :=
  fun a b c => (Poly.add (Poly.add (Poly.add (Poly.add (Poly.add (Poly.add (Poly.add (Poly.add (Poly.add (Poly.add (Poly.add a b) c) (poly_reconBits (poly_digits a b) (poly_vertexBits a b))) (poly_queryBits a b)) (poly_peak a b)) (poly_solveLevels a b)) (poly_tableBits a b)) (poly_scoreBits a b)) (poly_scaleCount a b)) (poly_tolerance a (poly_queryBits a b))) (Poly.num 1))

def solveWork (n D L C : ℕ) := storeSize n D L + recoveryWork n D + (n+1)*tickets n D + callsBound n D*(localWork n D L+C)
theorem poly_solveWork : Poly₄ solveWork :=
  fun a b c d => (Poly.add (Poly.add (Poly.add (poly_storeSize a b c) (poly_recoveryWork a b)) (Poly.mul (Poly.add a (Poly.num 1)) (poly_tickets a b))) (Poly.mul (poly_callsBound a b) (Poly.add (poly_localWork a b c) d)))

/-- A local generator may itself invoke other programs. Its entire
recursive allocation at x is additional to the linear algebra and row scan. -/
def cutWork (o : Probe R) (j : Ticket I) (C : ℕ) (a : ℕ × Shape I) :=
  let n := Fintype.card I
  stepWork n + (2 * height n j.bits a.1 + 1) +
    (n+1) * (tested (o.add j.rows) a.2.center).card + C

def chargeTest (o : Probe R) (C : ℕ) (j : Ticket I) :=
  ((tour o j).map (cutWork o j C)).sum

def billed (o : Probe R) (D L C : ℕ) (w : I → ℤ) :=
  let n := Fintype.card I
  let l := (record o D w).2
  storeSize n D L + recoveryWork n D + (n+1) * l.length + (l.map (chargeTest o C)).sum

theorem Run.line (u : Run o D L Z w r') (C : ℕ)
    (j) (a : j ∈ (record o D w).2) :
    chargeTest o C j ≤ (fire o j).2 * (localWork (Fintype.card I) D L + C) := by
  rw [← (tour_count o j).1]
  apply sum_bound
  intro m k
  have b := (u.individual _ a).2 _ _ ((tour_count o j).2 m k)
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add_left b.scale _)
    (Nat.mul_le_mul_left _ b.localSize)) _

theorem Run.bill (u : Run o D L Z w r') (C : ℕ) :
    billed o D L C w ≤ solveWork (Fintype.card I) D L C := by
  have go (l : List (Ticket I)) (h : ∀ j ∈ l, j ∈ (record o D w).2) :
      (l.map (chargeTest o C)).sum ≤ queries o l * (localWork (Fintype.card I) D L+C) := by
    induction l with
    | nil => simp [queries]
    | cons j l ih =>
      simp only [queries,List.map_cons,List.sum_cons,add_mul]
      exact Nat.add_le_add (u.line C _ (h _ (List.mem_cons_self ..)))
        (ih fun _ k => h _ (List.mem_cons_of_mem _ k))
  exact Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left _ u.tests) _)
    ((go _ (fun _ k => k)).trans (Nat.mul_le_mul_right _ u.probes))

end PathTSP.LP
end

-- Account
open Finset Matrix
open scoped Classical
noncomputable section
namespace PathTSP.LP
open Ell

variable {I : Type} [Fintype I] [DecidableEq I] {B H n : ℕ}
    {x y z d c : I → ℝ} {r : Row I} {R U T : Finset (Row I)}


variable {o : Probe R} {r' : Option (I → ℝ)} {Z Y : (I → ℝ) → Prop} {L : ℕ}

/-- The charge includes a reservation C at every call of the local
generator. Subcalls must meet Y at the actual query, even if the solver
would return early after checking the box. -/
def Account (o : Probe R) (H B L C T : ℕ) (c : I → ℝ)
    (r : Option (I → ℝ)) (Y : (I → ℝ) → Prop) :=
  inputOK B c ∧ (∀ d, Denoms B c d →
    let D := inputSize (Fintype.card I) H B
    let w := encode c d
    Run o D L Y w r ∧ billed o D L C w ≤ T ∧
      ∀ j ∈ (record o D w).2, ∀ a ∈ tour o j, Y (clip a.2.center)) ∧
  (∀ x, r = some x → inputOK (vertexBits (Fintype.card I) H) x)

theorem transport {D k : ℕ} {m : Shape I} {j : Ticket I} (h : ∀ x, Z x → Y x)
    (a : Frame o D L Z j k m) : Frame o D L Y j k m :=
  ⟨a.state,a.solves,a.direction,a.scale,a.value,a.clipped,a.localSize,a.costs,h _ a.deeper⟩

theorem Certified.account (p : Certified o H B L Z c r') (C : ℕ)
    (h : ∀ x, Z x → Y x) :
    Account o H B L C (solveWork (Fintype.card I) (inputSize (Fintype.card I) H B) L C) c r' Y := by
  refine ⟨p.1,fun d m => ?_,p.2.2⟩
  have r := p.2.1 d m
  refine ⟨⟨r.result,r.integerInput,r.tests,r.probes,fun j k =>
    ⟨(r.individual j k).1,fun i z b => transport h ((r.individual j k).2 i z b)⟩⟩,r.bill C,?_⟩
  exact fun j a i b => h _ ((r.individual j a).2 _ _ ((tour_count _ _).2 i b)).deeper

theorem Account.run {C T : ℕ} (a : Account o H B L C T c r' Y) :
    let D := inputSize (Fintype.card I) H B
    ∃ d, Denoms B c d ∧ (record o D (encode c d)).1 = r' ∧ billed o D L C (encode c d) ≤ T := by
  obtain ⟨d,g⟩ := denoms_iff.mp a.1
  exact ⟨_,g,(a.2.1 _ g).1.result,(a.2.1 _ g).2.1⟩

end PathTSP.LP
end

-- Fraction
open Finset Matrix
open scoped Classical
noncomputable section
namespace PathTSP.LP
open Ell

variable {I : Type} [Fintype I] [DecidableEq I] {B H n : ℕ}
    {x y z d c : I → ℝ} {r : Row I} {R U T : Finset (Row I)}


/-- Canonical storage of a rational scalar. The fallback is unreachable
under a size invariant. -/
def stored (a : ℝ) : ℚ :=
  if h : ∃ q : ℚ, (q:ℝ) = a then h.choose else 0

@[simp] theorem stored_cast (q : ℚ) : stored (q:ℝ) = q := by
  have m : ∃ u : ℚ, (u:ℝ) = q := ⟨q,rfl⟩
  rw [stored,dif_pos m]
  exact Rat.cast_injective (α := ℝ) m.choose_spec

theorem Size.frac {a : ℝ} (h : Size B a) : (stored a:ℝ) = a ∧
    ((stored a).den:ℝ) ≤ 2^B ∧ |((stored a).num:ℝ)| ≤ 2^B := by
  obtain ⟨v,⟨d,rfl⟩,p,t,⟨n,e⟩,m⟩ := h
  let z := Rat.divInt n d
  have k : (z:ℝ) = a := by
    rw [Rat.cast_divInt,div_eq_iff p,← e,mul_comm]
  have l : ((z.den:ℤ):ℝ) ≤ |(d:ℝ)| := by
    have l : z.den ≤ d.natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr (by exact_mod_cast p)) (by
      simpa using (Int.natAbs_dvd_natAbs.mpr (Rat.den_dvd n d)))
    have u := Int.ofNat_le.mpr l
    rw [Int.natCast_natAbs] at u
    exact_mod_cast u
  rw [Int.cast_natCast] at l
  have prod : (z.num:ℝ) = z.den * a := by
    have r : (z.den:ℝ) ≠ 0 := by exact_mod_cast z.den_ne_zero
    rw [Rat.cast_def,div_eq_iff r] at k
    exact k.trans (mul_comm _ _)
  have j : stored a = z := by rw [← k,stored_cast]
  rw [j]
  refine ⟨k,l.trans t,?_⟩
  rw [prod,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
  rw [abs_mul] at m
  exact (mul_le_mul_of_nonneg_right l (abs_nonneg _)).trans m

def denominators (c : I → ℝ) := fun i => ((stored (c i)).den:ℝ)

omit [Fintype I] [DecidableEq I] in
theorem inputOK.denoms (s : inputOK B c) : Denoms B c (denominators c) := by
  intro i
  let q := stored (c i)
  obtain ⟨k,t,u⟩ := (s i).frac
  have p : (q.den:ℝ) ≠ 0 := by exact_mod_cast q.den_ne_zero
  have m : denominators c i * c i = q.num := by
    rw [Rat.cast_def,div_eq_iff p] at k
    exact (mul_comm _ _).trans k.symm
  exact ⟨⟨(q.den:ℤ),by simp [denominators,q]⟩,p,
    by rwa [abs_of_nonneg (Nat.cast_nonneg _)],⟨q.num,m⟩,m.symm ▸ u⟩

theorem rat_size {q : ℚ} (a : q.den ≤ 2^B) (b : q.num.natAbs ≤ 2^B) : Size B (q:ℝ) := by
  have p : (q.den:ℝ) ≠ 0 := by exact_mod_cast q.den_ne_zero
  have z : (q.den:ℝ) * (q:ℝ) = q.num := by rw [Rat.cast_def,mul_div_cancel₀ _ p]
  refine ⟨q.den,⟨(q.den:ℤ),by simp⟩,p,?_,⟨q.num,z⟩,?_⟩
  · rw [abs_of_nonneg (Nat.cast_nonneg _)];exact_mod_cast a
  rw [z]
  have u := Int.ofNat_le.mpr b
  rw [Int.natCast_natAbs] at u
  exact_mod_cast u


end PathTSP.LP
end

-- Execute
open Finset Matrix
open scoped Classical
noncomputable section
namespace PathTSP.LP
open Ell

variable {I : Type} [Fintype I] [DecidableEq I] {B H n : ℕ}
    {x y z d c : I → ℝ} {r : Row I} {R U T : Finset (Row I)}


/-- A generator here has no input R and no soundness proof. -/
abbrev Generator (I : Type) := (I → ℝ) → Finset (Row I)
variable {o : Probe R} {f : Generator I} {D L C k t : ℕ}
    {m : Shape I} {j : Ticket I} {w : I → ℤ}
def Agrees (o : Probe R) (D : ℕ) (f : Generator I) :=
  ∀ x, Box x → inputOK (peak (Fintype.card I) D) x → f x = o.localRows x

def gauss (m : Shape I) (q : I → ℝ) := systems m.P q univ.toList none
def nextShape (B k : ℕ) (m : Shape I) (q : I → ℝ) (d : ℝ) :=
  m.update q d (scale (height (Fintype.card I) B k) (q ⬝ᵥ gauss m q))

def answerAt (B : ℕ) (x : I → ℝ) (U : Finset (Row I)) : Response I :=
  let t := tolerance (Fintype.card I) B
  if h : (fails (border I) x t).Nonempty then respond t (selectRow h)
  else if k : (fails U (clip x) (precision (Fintype.card I) B)).Nonempty then
    respond t (selectRow k)
  else .yes

def roundStep (f : Generator I) (C : ℕ) (j : Ticket I) (k : ℕ) (m : Shape I) :=
  let n := Fintype.card I
  let y := gauss m m.r
  let A := f (clip y) ∪ j.rows
  let fee := stepWork n + (2 * height n j.bits k + 1) + (n+1)*(border I ∪ A).card + C
  (answerAt j.bits y A,fee)

def cutLoop (f : Generator I) (C : ℕ) (j : Ticket I) : ℕ → ℕ → Shape I → Bool × ℕ
  | 0, _, _ => (false,0)
  | t+1, k, m =>
    let a := roundStep f C j k m
    match a.1 with
    | .yes => (true,a.2)
    | .no => (false,a.2)
    | .plane q d =>
      let b := cutLoop f C j t (k+1) (nextShape j.bits k m q d)
      (b.1, a.2+b.2)

theorem next_eq (h : Proper m.P) (B k : ℕ) (q : I → ℝ) (d : ℝ) :
    nextShape B k m q d = move B k m q d := by
  unfold move axis beta nextShape gauss
  rw [solve_eq h q]

theorem round_eq (a : Agrees o D f) (b : GoodTicket R D j)
    (k : ℕ) (e : Reached (o.add j.rows) j.bits k m) (C : ℕ) :
    roundStep f C j k m = (query (o.add j.rows) j.bits m.center,cutWork o j C (k,m)) := by
  have y : gauss m m.r = m.center := (solve_eq (e.sized b.2.2).1.proper _).symm
  have z := a _ (clip_box m.center) (fun i => (e.clip b.2.2 i).mono
    (poly_querySize.mono le_rfl b.1))
  dsimp only [roundStep]
  rw [y,z];rfl

theorem loop_eq (a : Agrees o D f) (b : GoodTicket R D j)
    (e : Reached (o.add j.rows) j.bits k m)
    (l : t+k ≤ iterations (Fintype.card I) j.bits) (C : ℕ) :
    cutLoop f C j t k m =
      ((runCuts (query (o.add j.rows) j.bits) j.bits t k m).1,
       ((track (o.add j.rows) j.bits t k m).map (cutWork o j C)).sum) := by
  induction t generalizing k m with
  | zero => rfl
  | succ t ih =>
    rw [cutLoop,round_eq a b k e,runCuts,track]
    cases z : query (o.add j.rows) j.bits m.center with
    | yes | no => simp
    | plane q d =>
      have y := ih (.next e (by omega) z) (by omega)
      simp only [next_eq (e.sized b.2.2).1.proper,y,List.map_cons,List.sum_cons]

def test (f : Generator I) (C : ℕ) (j : Ticket I) :=
  let z := cutLoop f C j (iterations (Fintype.card I) j.bits) 0 (Shape.start I)
  (z.1,Fintype.card I+1+z.2)

theorem test_eq (a : Agrees o D f) (b : GoodTicket R D j) (C : ℕ) :
    test f C j = ((fire o j).1,Fintype.card I+1+chargeTest o C j) := by
  rw [test,loop_eq a b .initial (by simp)];rfl

end PathTSP.LP
end

-- Numeric
open Finset Matrix
open scoped Classical
noncomputable section
namespace PathTSP.LP
open Ell

variable {I : Type} [Fintype I] [DecidableEq I] {B H n : ℕ}
    {x y z d c : I → ℝ} {r : Row I} {R U T : Finset (Row I)}


variable {o : Probe R} {f : Generator I} {D L C k i : ℕ} {w : I → ℤ} {l : List I}

def fee (o : Probe R) (C : ℕ) (l : List (Ticket I)) :=
  (Fintype.card I+1) * l.length + (l.map (chargeTest o C)).sum

theorem fee_append (o : Probe R) (C : ℕ) (u v : List (Ticket I)) :
    fee o C (u++v) = fee o C u + fee o C v := by
  simp only [fee,List.length_append,List.map_append,List.sum_append,mul_add];omega
theorem fee_cons (o : Probe R) (C : ℕ) (j : Ticket I) (l : List (Ticket I)) :
    fee o C (j::l) = Fintype.card I+1+chargeTest o C j+fee o C l := by
  simp only [fee,List.length_cons,List.map_cons,List.sum_cons,mul_add,mul_one];omega

def bisectEval (f : Generator I) (D C : ℕ) (U : Finset (Row I)) (w : I → ℤ) : ℕ → ℕ → ℕ × ℕ
  | 0, start => (start,0)
  | k+1, start =>
    let mid := start + 2^k
    let a := test f C (testAt D U w mid)
    let r := bisectEval f D C U w k (if a.1 then start else mid)
    (r.1, a.2 + r.2)

theorem bisect_eval (a : Agrees o D f) (C : ℕ)
    (h : ∀ j ∈ (trialRun o D U w k i).2, GoodTicket R D j) :
    bisectEval f D C U w k i =
      ((trialRun o D U w k i).1,fee o C (trialRun o D U w k i).2) := by
  induction k generalizing i with
  | zero => simp [bisectEval,trialRun,fee]
  | succ k ih =>
    simp only [trialRun] at h
    have e := test_eq a (h _ (List.mem_cons_self ..)) C
    have t := ih (fun j m => h j (List.mem_cons_of_mem _ m))
    simp only [bisectEval,e,t,trialRun,fee_cons]

def selectEval (f : Generator I) (D C : ℕ) (U : Finset (Row I)) (w : I → ℤ) :=
  let n := Fintype.card I
  let d := factor (vertexBits n D)
  let t := bisectEval f D C U w (bisections n D) d
  (recover (bisections n D) (t.1/(d:ℝ)) (((t.1:ℝ)+1)/d), t.2)

theorem select_eval (a : Agrees o D f) (C : ℕ)
    (h : ∀ j ∈ (selectRun o D U w).2, GoodTicket R D j) :
    selectEval f D C U w = ((selectRun o D U w).1,fee o C (selectRun o D U w).2) := by
  dsimp only [selectRun] at h
  rw [selectEval,bisect_eval a C h];rfl

def fillEval (f : Generator I) (D C : ℕ) : List I → Finset (Row I) → (I → ℝ) × ℕ
  | [], _ => (0,0)
  | i :: l, U =>
    let w := coordinate i
    let z := selectEval f D C U w
    let t := fillEval f D C l (pinned D U w z.1)
    (Function.update t.1 i (scalar (Fintype.card I) D z.1),z.2 + t.2)

theorem fill_eval (a : Agrees o D f) (C : ℕ)
    (h : ∀ j ∈ (fillRun o D l U).2, GoodTicket R D j) :
    fillEval f D C l U = ((fillRun o D l U).1,fee o C (fillRun o D l U).2) := by
  induction l generalizing U with
  | nil => simp [fillEval,fillRun,fee]
  | cons i l ih =>
    simp only [fillRun] at h
    have z := select_eval a C (U:=U) (w:=coordinate i)
      (fun j m => h j (List.mem_append.mpr (Or.inl m)))
    have t := ih (U:=pinned D U (coordinate i) (selectRun o D U (coordinate i)).1)
      (fun j m => h j (List.mem_append.mpr (Or.inr m)))
    simp only [fillEval,fillRun,z,t,fee_append]

def launch (f : Generator I) (D C : ℕ) (w : I → ℤ) :=
  let a := test f C ⟨D,∅⟩
  if a.1 then
    let z := selectEval f D C ∅ w
    let t := fillEval f D C univ.toList (pinned D ∅ w z.1)
    (some t.1,a.2+(z.2+t.2))
  else (none,a.2)

theorem launch_ok (a : Agrees o D f) (C : ℕ)
    (h : ∀ j ∈ (record o D w).2, GoodTicket R D j) :
    launch f D C w = ((record o D w).1,fee o C (record o D w).2) := by
  let j : Ticket I := ⟨D,∅⟩
  have m : j ∈ (record o D w).2 := by dsimp only [record];split <;> exact List.mem_cons_self ..
  have e := test_eq a (h _ m) C
  dsimp only [record] at h
  dsimp only [record,launch]
  unfold j at e
  rw [e]
  split at h
  · rename_i k
    have z := select_eval a C (U:=∅) (w:=w) (fun r g =>
      h r (List.mem_cons_of_mem _ (List.mem_append.mpr (Or.inl g))))
    have t := fill_eval a C (l:=univ.toList) (U:=pinned D ∅ w (selectRun o D ∅ w).1)
      (fun r g => h r (List.mem_cons_of_mem _ (List.mem_append.mpr (Or.inr g))))
    simp only [k,if_true,z,t,fee_append,fee_cons]
  · rename_i k
    simp [k,fee_cons,show fee o C [] = 0 by simp [fee]]

/-- Only local rows and the objective are supplied as data. -/
def numeric (f : Generator I) (H B L C : ℕ) (c : I → ℝ) :=
  let n := Fintype.card I
  let D := inputSize n H B
  let z := launch f D C (encode c (denominators c))
  (z.1,storeSize n D L + recoveryWork n D + z.2)

theorem numeric_eq {r : Option (I → ℝ)} {Y : (I → ℝ) → Prop} {time : ℕ}
    (p : Account o H B L C time c r Y) (a : Agrees o (inputSize (Fintype.card I) H B) f) :
    numeric f H B L C c = (r,billed o (inputSize (Fintype.card I) H B) L C
      (encode c (denominators c))) := by
  have k := (p.2.1 _ p.1.denoms).1
  have e := launch_ok a C (w:=encode c (denominators c)) (fun j m => (k.individual j m).1)
  simp only [numeric,e,k.result,billed,fee,add_assoc]

end PathTSP.LP
end
