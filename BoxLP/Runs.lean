import BoxLP.Widths

/- Adapted from the local PathTSP-Lean project, Lean 4.19. See the provenance index. -/
-- Polynomial
open Finset Matrix
open scoped Classical
noncomputable section
namespace PathTSP.LP
open Ell

variable {I : Type} [Fintype I] [DecidableEq I] {B H n : ℕ}
    {x y z d c : I → ℝ} {r : Row I} {R U T : Finset (Row I)}


/-- Only addition and multiplication of nonnegative integer polynomials.
In particular there is no exponentiation by the input size. -/
inductive Poly : (ℕ → ℕ) → Prop where
  | id : Poly (fun i => i)
  | num (n : ℕ) : Poly (fun _ => n)
  | add {u v} : Poly u → Poly v → Poly (fun i => u i + v i)
  | mul {u v} : Poly u → Poly v → Poly (fun i => u i * v i)

variable {u v w : ℕ → ℕ}

theorem Poly.pow (h : Poly u) (k : ℕ) : Poly (fun i => u i ^ k) := by
  induction k with
  | zero => simp only [pow_zero]; exact num _
  | succ k ih => simp only [pow_succ];exact ih.mul h

theorem Poly.mono (h : Poly u) : Monotone u := by
  induction h with
  | id => exact monotone_id
  | num n => exact monotone_const
  | add _ _ a b => exact fun _ _ l => Nat.add_le_add (a l) (b l)
  | mul _ _ a b => exact fun _ _ l => Nat.mul_le_mul (a l) (b l)

theorem Poly.comp (f : Poly u) (g : Poly v) : Poly (fun i => u (v i)) := by
  induction f with
  | id => exact g
  | num n => exact num n
  | add _ _ a b => exact a.add b
  | mul _ _ a b => exact a.mul b

theorem Poly.bound (h : Poly u) : ∃ a k : ℕ, ∀ i, u i ≤ a * (i+1)^k := by
  induction h with
  | id => exact ⟨1,1,fun i => by simp⟩
  | num n => exact ⟨n,0,by simp⟩
  | add _ _ a b =>
    obtain ⟨c,k,u⟩ := a
    obtain ⟨d,l,v⟩ := b
    refine ⟨c+d,k+l,fun i => ?_⟩
    rw [add_mul]
    exact Nat.add_le_add ((u i).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right
      (Nat.succ_pos _) (Nat.le_add_right ..)))) ((v i).trans (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_add_left ..))))
  | mul _ _ a b =>
    obtain ⟨c,k,u⟩ := a
    obtain ⟨d,l,v⟩ := b
    refine ⟨c*d,k+l,fun i => ?_⟩
    rw [pow_add,mul_mul_mul_comm c d]
    exact Nat.mul_le_mul (u i) (v i)

def Poly₂ (f : ℕ → ℕ → ℕ) : Prop :=
  ∀ {u v}, Poly u → Poly v → Poly (fun i => f (u i) (v i))
def Poly₃ (f : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ {u v w}, Poly u → Poly v → Poly w → Poly (fun i => f (u i) (v i) (w i))
def Poly₄ (f : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ {u v w z}, Poly u → Poly v → Poly w → Poly z → Poly (fun i => f (u i) (v i) (w i) (z i))

def line (s t i : ℕ) := s + i*(t-s)
theorem linear (s t : ℕ) : Poly (line s t) := (Poly.num _).add (Poly.id.mul (.num _))
theorem endpoints {s t : ℕ} (h : s ≤ t) : line s t 0 = s ∧ line s t 1 = t := by simp [line,h]

theorem Poly₂.mono {f : ℕ → ℕ → ℕ} (h : Poly₂ f) {s S t T : ℕ}
    (a : s ≤ S) (b : t ≤ T) : f s t ≤ f S T := by
  have p := (h (linear s S) (linear t T)).mono (show 0 ≤ 1 by decide)
  simpa only [(endpoints a).1,(endpoints a).2,(endpoints b).1,(endpoints b).2] using p

theorem Poly₃.mono {f : ℕ → ℕ → ℕ → ℕ} (h : Poly₃ f) {s S t T r R : ℕ}
    (a : s ≤ S) (b : t ≤ T) (e : r ≤ R) : f s t r ≤ f S T R := by
  have p := (h (linear s S) (linear t T) (linear r R)).mono (show 0 ≤ 1 by decide)
  simpa only [(endpoints a).1,(endpoints a).2,(endpoints b).1,(endpoints b).2,
    (endpoints e).1,(endpoints e).2] using p

end PathTSP.LP
end

-- Parameters
open Finset Matrix
open scoped Classical
noncomputable section
namespace PathTSP.LP
open Ell

variable {I : Type} [Fintype I] [DecidableEq I] {B H n : ℕ}
    {x y z d c : I → ℝ} {r : Row I} {R U T : Finset (Row I)}


theorem poly_detBits : Poly₂ detBits :=
  fun a b => (Poly.mul (Poly.add a b) a)

theorem poly_startBits : Poly startBits :=
  ((fun a : Poly (fun i => i) => (Poly.mul (Poly.add a (Poly.num 2)) a)) Poly.id)

theorem poly_budget : Poly₂ Ell.budget :=
  fun a b => (Poly.mul (Poly.mul (Poly.num 128) a) (Poly.add (Poly.add (poly_detBits a (Poly.mul (Poly.num 2) b)) (poly_startBits.comp a)) (Poly.num 1)))

theorem poly_height : Poly₃ height :=
  fun a b c => (Poly.add (Poly.add (Poly.add a (Poly.num 2)) c) (Poly.add a (Poly.mul b (Poly.num 2))))

theorem poly_rowBits : Poly₂ rowBits :=
  fun a b => (Poly.mul (Poly.add b (Poly.num 2)) (Poly.add a (Poly.num 1)))

theorem poly_matrixBits : Poly₂ matrixBits :=
  fun a b => (Poly.add (poly_rowBits a b) (Poly.add b b))

theorem poly_vertexBits : Poly₂ vertexBits :=
  fun a b => (poly_detBits a (poly_matrixBits a b))

theorem poly_precision : Poly₂ precision :=
  fun a b => (Poly.add (poly_vertexBits (Poly.add a (Poly.num 1)) b) (Poly.num 1))

theorem poly_tolerance : Poly₂ tolerance :=
  fun a b => (Poly.add (Poly.add (poly_precision a b) (Poly.num 1)) (Poly.add a b))

theorem poly_padding : Poly₂ padding :=
  fun a b => (Poly.add (poly_tolerance a b) b)

theorem poly_iterations : Poly₂ iterations :=
  fun a b => (Poly.add (poly_budget a (poly_padding a b)) (Poly.num 1))

theorem poly_precisionBits : Poly precisionBits :=
  ((fun a : Poly (fun i => i) => (Poly.add (Poly.add a a) (Poly.num 1))) Poly.id)

theorem poly_stages : Poly₂ stages :=
  fun a b => (Poly.add a (poly_precisionBits.comp b))

theorem poly_digits : Poly₂ digits :=
  fun a b => (Poly.add (Poly.add a b) (Poly.num 2))

theorem poly_extra : Poly₃ extra :=
  fun a b c => (Poly.add (poly_stages (poly_digits a c) b) (Poly.num 2))

theorem poly_queryBits : Poly₂ queryBits :=
  fun a b => (Poly.add b (poly_extra a (poly_vertexBits a b) b))

theorem poly_clearBits : Poly₂ clearBits :=
  fun a b => (Poly.add (Poly.mul (Poly.mul a (Poly.add a (Poly.num 1))) b) b)

theorem poly_solutionBits : Poly₂ solutionBits :=
  fun a b => (poly_detBits a (poly_clearBits a b))

theorem poly_initSize : Poly₂ initSize :=
  fun a b => (Poly.add (Poly.add a (Poly.num 2)) b)

theorem poly_invSize : Poly invSize :=
  ((fun a : Poly (fun i => i) => (Poly.add (Poly.num 6) a)) Poly.id)

theorem poly_shrinkSize : Poly shrinkSize :=
  ((fun a : Poly (fun i => i) => (Poly.add (Poly.add (Poly.num 3) (Poly.add (poly_invSize.comp a) (poly_invSize.comp a))) (Poly.num 1))) Poly.id)

theorem poly_scaleSize : Poly₂ scaleSize :=
  fun a b => (Poly.mul (Poly.num 3) (poly_height a b (poly_iterations a b)))

theorem poly_addSize : Poly₂ addSize :=
  fun a b => (Poly.add (Poly.add (Poly.add (Poly.add (poly_shrinkSize.comp a) (Poly.add (Poly.add (poly_invSize.comp a) (Poly.add (poly_scaleSize a b) (poly_scaleSize a b))) (Poly.add b b))) (Poly.num 1)) (Poly.add (Poly.add (Poly.add (Poly.add (Poly.add (poly_invSize.comp a) (Poly.add (Poly.add b (poly_tolerance a b)) (Poly.num 1))) (Poly.add (poly_scaleSize a b) (poly_scaleSize a b))) (Poly.add (poly_invSize.comp a) (poly_scaleSize a b))) (Poly.num 1)) b)) (Poly.num 1))

theorem poly_atSize : Poly₃ atSize :=
  fun a b c => (Poly.add (poly_initSize a b) (Poly.mul c (poly_addSize a b)))

theorem poly_engineBits : Poly₂ engineBits :=
  fun a b => (poly_atSize a b (poly_iterations a b))

theorem poly_querySize : Poly₂ querySize :=
  fun a b => (poly_solutionBits a (poly_engineBits a b))

theorem poly_reconBits : Poly₂ reconBits :=
  fun a b => (Poly.add (Poly.add (poly_stages a b) (Poly.num 1)) (poly_precisionBits.comp b))

theorem poly_encBits : Poly₂ encBits :=
  fun a b => (Poly.add (Poly.mul a b) b)

end PathTSP.LP
end

-- Ledger
open Finset Matrix
open scoped Classical
noncomputable section
namespace PathTSP.LP
open Ell

variable {I : Type} [Fintype I] [DecidableEq I] {B H n : ℕ}
    {x y z d c : I → ℝ} {r : Row I} {R U T : Finset (Row I)}


/-- One feasibility test. The original constraint collection is supplied by
a local generator. Only the additional rows are materialized. -/
structure Ticket (I : Type) where
  bits : ℕ
  rows : Finset (Row I)

def fire (o : Probe R) (j : Ticket I) := askFeas (o.add j.rows) j.bits

theorem first_test (o : Probe R) (B : ℕ) : fire o ⟨B,∅⟩ = askFeas o B := by
  have k : query (o.add ∅) B = query o B := by
    funext x
    simp only [query,Probe.add,union_empty]
  unfold fire askFeas
  rw [k]

def testAt (B : ℕ) (U : Finset (Row I)) (w : I → ℤ) (i : ℕ) : Ticket I :=
  ⟨queryBits (Fintype.card I) B, insert (over B w i (factor (vertexBits (Fintype.card I) B))) U⟩

variable {o : Probe R} {w : I → ℤ} {k i : ℕ}

def GoodTicket (R : Finset (Row I)) (B : ℕ) (j : Ticket I) :=
  j.bits ≤ queryBits (Fintype.card I) B ∧ j.rows.card ≤ Fintype.card I+1 ∧
  Bounds (R ∪ j.rows) j.bits

theorem test_ok (h : Stage R U B) (c : U.card ≤ Fintype.card I) (f : Fits w B)
    (m : i ≤ bound (digits (Fintype.card I) B) (vertexBits (Fintype.card I) B)) :
    GoodTicket R B (testAt B U w i) := by
  let a := vertexBits (Fintype.card I) B
  have z := over_fits f (index_size _ _ m)
    (by simp [factor] : (factor a:ℝ) ≤ 2^precisionBits a)
  exact ⟨le_rfl,(card_insert_le ..).trans (Nat.add_le_add_right c 1),
    (h.original.mono (Nat.le_add_right ..)).join
      (h.extraRows.append (z.up (Nat.le_add_left ..)))⟩

def bisections (n B : ℕ) := stages (digits n B) (vertexBits n B)

def trialRun (o : Probe R) (B : ℕ) (U : Finset (Row I)) (w : I → ℤ) :
    ℕ → ℕ → ℕ × List (Ticket I)
  | 0, start => (start,[])
  | k+1, start =>
    let mid := start + 2^k
    let j := testAt B U w mid
    let t := trialRun o B U w k (if (fire o j).1 then start else mid)
    (t.1,j :: t.2)

theorem trialRun_ok (o : Probe R) (h : Stage R U B) (c : U.card ≤ Fintype.card I)
    (f : Fits w B) (m : i + 2^k ≤ bound (digits (Fintype.card I) B) (vertexBits (Fintype.card I) B)) :
    let t := trialRun o B U w k i
    t.1 = bisect (pinTest o B U w) k i ∧ t.2.length = k ∧ ∀ j ∈ t.2, GoodTicket R B j := by
  induction k generalizing i with
  | zero => simp [trialRun,bisect]
  | succ k ih =>
    rw [pow_succ] at m
    have inc : i + 2^k ≤ bound (digits (Fintype.card I) B) (vertexBits (Fintype.card I) B) := by omega
    let z := if pinTest o B U w (i+2^k) then i else i + 2^k
    have t := ih (i:=z) (by unfold z;split <;> omega)
    have val : bisect (pinTest o B U w) (k+1) i = bisect (pinTest o B U w) k z := by
      unfold z;rw [bisect];split <;> rfl
    rw [trialRun,val]
    exact ⟨t.1,congrArg Nat.succ t.2.1,fun j a => (List.mem_cons.mp a).elim
      (fun e => e.symm ▸ test_ok h c f inc) (t.2.2 _)⟩

def selectRun (o : Probe R) (B : ℕ) (U : Finset (Row I)) (w : I → ℤ) :=
  let n := Fintype.card I
  let d := factor (vertexBits n B)
  let t := trialRun o B U w (bisections n B) d
  (recover (bisections n B) (t.1/(d:ℝ)) (((t.1:ℝ)+1)/d), t.2)

theorem select_ok (o : Probe R) (h : Stage R U B) (c : U.card ≤ Fintype.card I) (f : Fits w B) :
    let t := selectRun o B U w
    t.1 = selectRat o B U w ∧ t.2.length = bisections (Fintype.card I) B ∧
      ∀ j ∈ t.2, GoodTicket R B j := by
  obtain ⟨e,a⟩ := trialRun_ok o h c f (i:=factor (vertexBits (Fintype.card I) B))
    (k:=bisections (Fintype.card I) B) le_rfl
  refine ⟨?_,a⟩
  dsimp only [selectRun]
  rw [e];rfl

end PathTSP.LP
end

-- Transcript
open Finset Matrix
open scoped Classical
noncomputable section
namespace PathTSP.LP
open Ell

variable {I : Type} [Fintype I] [DecidableEq I] {B H n : ℕ}
    {x y z d c : I → ℝ} {r : Row I} {R U T : Finset (Row I)}


variable {o : Probe R} {w : I → ℤ}

def fillRun (o : Probe R) (B : ℕ) : List I → Finset (Row I) → (I → ℝ) × List (Ticket I)
  | [], _ => (0,[])
  | i :: l, U =>
    let w := coordinate i
    let z := selectRun o B U w
    let t := fillRun o B l (pinned B U w z.1)
    (Function.update t.1 i (scalar (Fintype.card I) B z.1),z.2 ++ t.2)

theorem fillRun_ok (o : Probe R) (h : Stage R U B) (l : List I)
    (c : U.card + l.length ≤ Fintype.card I + 1) :
    let t := fillRun o B l U
    t.1 = fill o B l U ∧ t.2.length = l.length * bisections (Fintype.card I) B ∧
      ∀ j ∈ t.2, GoodTicket R B j := by
  induction l generalizing U with
  | nil => simp [fillRun,fill]
  | cons i l ih =>
    simp only [List.length_cons] at c
    have f := coordinate_fit i B
    have z := select_ok o h (by omega) f
    have u := (pin_face o h f).1
    have y := ih u (by
      unfold pinned
      have k := card_insert_le (over B (coordinate i) (selectRat o B U (coordinate i)).1
        (selectRat o B U (coordinate i)).2) U
      omega)
    simp only [fillRun,fill,z.1,y.1,List.length_append,z.2.1,y.2.1,List.length_cons]
    exact ⟨trivial,by rw [add_mul,one_mul,add_comm],fun j m =>
      (List.mem_append.mp m).elim (z.2.2 _) (y.2.2 _)⟩

def tickets (n B : ℕ) := 1 + (n+1) * bisections n B

def record (o : Probe R) (B : ℕ) (w : I → ℤ) :=
  let j : Ticket I := ⟨B,∅⟩
  if (fire o j).1 then
    let z := selectRun o B ∅ w
    let t := fillRun o B univ.toList (pinned B ∅ w z.1)
    (some t.1,j :: (z.2 ++ t.2))
  else (none,[j])

theorem record_ok (o : Probe R) (h : Bounds R B) (f : Fits w B) :
    let t := record o B w
    t.1 = optimize o B w ∧ t.2.length ≤ tickets (Fintype.card I) B ∧
    ∀ j ∈ t.2, GoodTicket R B j := by
  have first : GoodTicket R B ⟨B,∅⟩ :=
    ⟨Nat.le_add_right ..,by simp,by simpa⟩
  simp only [record,first_test,optimize]
  split
  · rename_i k
    have m := Stage.start h ((ask_ok o h).1.mp k)
    have z := select_ok o m (by simp) f
    have u := (pin_face o m f).1
    have a := fillRun_ok o u univ.toList (by simp [pinned,add_comm])
    simp only [z.1,a.1,List.length_cons,List.length_append,z.2.1,a.2.1,
      length_toList,card_univ]
    refine ⟨trivial,by rw [tickets,add_mul,one_mul];omega,?_⟩
    intro j l
    rcases List.mem_cons.mp l with rfl|l
    · exact first
    exact (List.mem_append.mp l).elim (z.2.2 _) (a.2.2 _)
  · exact ⟨rfl,Nat.le_add_right ..,fun j l => (List.mem_singleton.mp l).symm ▸ first⟩

def queries (o : Probe R) (l : List (Ticket I)) :=
  (l.map (fun j => (fire o j).2)).sum

theorem query_time (o : Probe R) {l : List (Ticket I)} (k : ∀ j ∈ l, GoodTicket R B j) :
    queries o l ≤ l.length * iterations (Fintype.card I) (queryBits (Fintype.card I) B) := by
  induction l with
  | nil => simp [queries]
  | cons a l ih =>
    have p := k _ (List.mem_cons_self ..)
    have t := (ask_ok (o.add a.rows) p.2.2).2.trans (poly_iterations.mono le_rfl p.1)
    rw [List.length_cons,add_mul,one_mul,add_comm]
    exact Nat.add_le_add t (ih fun j h => k j (List.mem_cons_of_mem _ h))

theorem poly_bisections : Poly₂ bisections :=
  fun a b => (poly_stages (poly_digits a b) (poly_vertexBits a b))

theorem poly_tickets : Poly₂ tickets :=
  fun a b => (Poly.add (Poly.num 1) (Poly.mul (Poly.add a (Poly.num 1)) (poly_bisections a b)))

def callsBound (n B : ℕ) := tickets n B * iterations n (queryBits n B)
theorem poly_callsBound : Poly₂ callsBound :=
  fun a b => (Poly.mul (poly_tickets a b) (poly_iterations a (poly_queryBits a b)))

end PathTSP.LP
end

-- Machine
open Finset Matrix
open scoped Classical
noncomputable section
namespace PathTSP.LP
open Ell

variable {I : Type} [Fintype I] [DecidableEq I] {B H n : ℕ}
    {x y z d c : I → ℝ} {r : Row I} {R U T : Finset (Row I)}


def inputSize (n H B : ℕ) := H + encBits n B
theorem poly_inputSize : Poly₃ inputSize :=
  fun a b c => (Poly.add b (poly_encBits a c))

def peak (n D : ℕ) := querySize n (queryBits n D)
theorem poly_peak : Poly₂ peak :=
  fun a b => (poly_querySize a (poly_queryBits a b))

def solveLevels (n D : ℕ) := engineBits n (queryBits n D) + queryBits n D
theorem poly_solveLevels : Poly₂ solveLevels :=
  fun a b => (Poly.add (poly_engineBits a (poly_queryBits a b)) (poly_queryBits a b))

def tableBits (n D : ℕ) := solutionBits n (solveLevels n D)
theorem poly_tableBits : Poly₂ tableBits :=
  fun a b => (poly_solutionBits a (poly_solveLevels a b))

def rowCount (n L : ℕ) := n+n+L+(n+1)
theorem poly_rowCount : Poly₂ rowCount :=
  fun a b => (Poly.add (Poly.add (Poly.add a a) b) (Poly.add a (Poly.num 1)))

def scaleCount (n D : ℕ) := 2*height n (queryBits n D) (iterations n (queryBits n D))+1
theorem poly_scaleCount : Poly₂ scaleCount :=
  fun a b => (Poly.add (Poly.mul (Poly.num 2) (poly_height a (poly_queryBits a b) (poly_iterations a (poly_queryBits a b)))) (Poly.num 1))

def scoreBits (n D : ℕ) := n*(queryBits n D + peak n D + 1)+queryBits n D+1
theorem poly_scoreBits : Poly₂ scoreBits :=
  fun a b => (Poly.add (Poly.add (Poly.mul a (Poly.add (Poly.add (poly_queryBits a b) (poly_peak a b)) (Poly.num 1))) (poly_queryBits a b)) (Poly.num 1))

variable {D L k : ℕ} {o : Probe R} {j : Ticket I} {m : Shape I} {Z : (I → ℝ) → Prop}

def inputOK (q : ℕ) (x : I → ℝ) := ∀ i, Size q (x i)

def Local (o : Probe R) (D L : ℕ) (Z : (I → ℝ) → Prop) :=
  ∀ x, Box x → inputOK (peak (Fintype.card I) D) x →
    (o.localRows x).card ≤ L ∧ Z x

def tested (o : Probe R) (x : I → ℝ) := border I ∪ o.localRows (clip x)

theorem border_count (I : Type) [Fintype I] [DecidableEq I] :
    (border I).card ≤ Fintype.card I + Fintype.card I := by
  unfold border
  exact (card_union_le ..).trans (Nat.add_le_add (card_image_le.trans card_univ.le)
    (card_image_le.trans card_univ.le))

theorem small_tested (o : Probe R) (h : Bounds R B) (x : I → ℝ) :
    Bounds (tested o x) B := by
  intro r m
  rcases mem_union.mp m with a|a
  · apply h.all
    rcases mem_union.mp a with b|b
    · exact mem_union_left _ (mem_union_right _ b)
    exact mem_union_right _ b
  exact h r (o.sound _ (clip_box _) a)

theorem row_eval (a : r.small (queryBits (Fintype.card I) D))
    (h : inputOK (peak (Fintype.card I) D) x) :
    Size (scoreBits (Fintype.card I) D) (r.score x) :=
  (size_dot (fun i => Size.ofInt ⟨r.a i,rfl⟩ (a.2 i)) h).sub (Size.ofInt ⟨r.b,rfl⟩ a.1)

/-- The local list and every partial table for the two systems in a cut.
The postcondition Z refers to any subroutine used by the generator. -/
structure Frame (o : Probe R) (D L : ℕ) (Z : (I → ℝ) → Prop) (j : Ticket I)
    (k : ℕ) (m : Shape I) : Prop where
  state : stateSize m (solveLevels (Fintype.card I) D)
  solves : ∀ q, inputOK (solveLevels (Fintype.card I) D) q →
    solve m.P q = systems m.P q univ.toList none ∧
    ∀ l : List I, l.Nodup → ∀ y i, Size (tableBits (Fintype.card I) D) (systems m.P q l y i)
  direction : ∀ q b, query (o.add j.rows) j.bits m.center = .plane q b →
    inputOK (solveLevels (Fintype.card I) D) q ∧
      Size (queryBits (Fintype.card I) D + tolerance (Fintype.card I)
        (queryBits (Fintype.card I) D) + 1) b
  scale : 2*height (Fintype.card I) j.bits k + 1 ≤ scaleCount (Fintype.card I) D
  value : inputOK (peak (Fintype.card I) D) m.center
  clipped : inputOK (peak (Fintype.card I) D) (clip m.center)
  localSize : (tested (o.add j.rows) m.center).card ≤ rowCount (Fintype.card I) L
  costs : ∀ r ∈ tested (o.add j.rows) m.center,
    Size (scoreBits (Fintype.card I) D) (r.score m.center) ∧
    Size (scoreBits (Fintype.card I) D) (r.score (clip m.center))
  deeper : Z (clip m.center)

theorem frame (l : Local o D L Z) (h : GoodTicket R D j)
    (e : Reached (o.add j.rows) j.bits k m) : Frame o D L Z j k m := by
  let n := Fintype.card I
  have a := e.uniform h.2.2
  have b : engineBits n j.bits ≤ solveLevels n D :=
    (poly_engineBits.mono le_rfl h.1).trans (Nat.le_add_right ..)
  have p : stateSize m (solveLevels n D) :=
    ⟨fun i t => (a.1 i t).mono b,fun i => (a.2 i).mono b⟩
  have f := e.sized h.2.2
  have lim := poly_querySize.mono (le_refl n) h.1
  have v : inputOK (peak n D) m.center := fun i => (e.center h.2.2 i).mono lim
  have c : inputOK (peak n D) (clip m.center) := fun i => (e.clip h.2.2 i).mono lim
  obtain ⟨r,u⟩ := l _ (clip_box _) c
  refine ⟨p,fun q w => ⟨solve_eq f.1.proper _,fun _ no => systems_small f.1.proper p.1 w no⟩,
    ?_,?_,v,c,?_,?_,u⟩
  · intro q t eq
    have y := query_size (o.add j.rows) h.2.2 m.center
    rw [eq,sizedResponse] at y
    exact ⟨fun i => (y.1 i).mono (h.1.trans (Nat.le_add_left ..)),y.2.mono
      (Nat.add_le_add_right (Nat.add_le_add h.1 (poly_tolerance.mono le_rfl h.1)) _)⟩
  · exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (poly_height.mono le_rfl h.1
      (f.2.1.trans (poly_iterations.mono le_rfl h.1)))) _
  · have s := (card_union_le (o.localRows (clip m.center)) j.rows).trans
      (Nat.add_le_add r h.2.1)
    rw [rowCount,Nat.add_assoc (Fintype.card I + Fintype.card I)]
    exact (card_union_le ..).trans (Nat.add_le_add (border_count _) s)
  intro r m'
  have y := (small_tested _ h.2.2 _ r m').up h.1
  exact ⟨row_eval y v,row_eval y c⟩

/-- Bounds for a run with arbitrary valid input denominators. -/
structure Run (o : Probe R) (D L : ℕ) (Z : (I → ℝ) → Prop) (w : I → ℤ)
    (r : Option (I → ℝ)) : Prop where
  result : (record o D w).1 = r
  integerInput : Fits w D
  tests : (record o D w).2.length ≤ tickets (Fintype.card I) D
  probes : queries o (record o D w).2 ≤ callsBound (Fintype.card I) D
  individual : ∀ j ∈ (record o D w).2, GoodTicket R D j ∧
    ∀ k m, Reached (o.add j.rows) j.bits k m → Frame o D L Z j k m

def Certified (o : Probe R) (H B L : ℕ) (Z : (I → ℝ) → Prop) (c : I → ℝ)
    (r : Option (I → ℝ)) :=
  inputOK B c ∧ (∀ d, Denoms B c d →
    Run o (inputSize (Fintype.card I) H B) L Z (encode c d) r) ∧
  (∀ x, r = some x → inputOK (vertexBits (Fintype.card I) H) x)

theorem certified (h : Bounds R H) (s : inputOK B c)
    (l : Local o (inputSize (Fintype.card I) H B) L Z) :
    Certified o H B L Z c (ideal R c) := by
  refine ⟨s,fun d v => ?_,fun x e => output_size h e⟩
  let a := inputSize (Fintype.card I) H B
  have f : Fits (encode c d) a := fun i => (v.valid.1 i).trans
    (pow_le_pow_right₀ (by norm_num) (Nat.le_add_left ..))
  have b : Bounds R a := h.mono (Nat.le_add_right ..)
  obtain ⟨e,t,k⟩ := record_ok o b f
  refine ⟨e.trans (implement o h v).symm,f,t,(query_time o k).trans (Nat.mul_le_mul_right _ t),?_⟩
  exact fun j m => ⟨k j m,fun _ _ r => frame l (k j m) r⟩

theorem Certified.exists_run {r : Option (I → ℝ)} (h : Certified o H B L Z c r) :
    ∃ d, Denoms B c d ∧ Run o (inputSize (Fintype.card I) H B) L Z (encode c d) r := by
  obtain ⟨d,a⟩ := denoms_iff.mp h.1
  exact ⟨_,a,h.2.1 _ a⟩

end PathTSP.LP
end
