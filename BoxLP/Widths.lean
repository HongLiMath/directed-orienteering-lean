import BoxLP.Optimization

/- Adapted from the local PathTSP-Lean project, Lean 4.19. See the provenance index. -/
-- Partial
open Finset Matrix
open scoped Classical
noncomputable section
namespace PathTSP.LP
open Ell

variable {I : Type} [Fintype I] [DecidableEq I] {B H n : ℕ}
    {x y z d c : I → ℝ} {r : Row I} {R U T : Finset (Row I)}


variable {S : Finset I} {P : Matrix I I ℝ} {i : I} {w : I → ℝ}

/-- A partial solution sets all unprocessed coordinates to zero. -/
def Partial (P : Matrix I I ℝ) (S : Finset I) (d x : I → ℝ) :=
  (∀ i ∈ S, (P *ᵥ x) i = d i) ∧ (∀ i ∉ S, x i = 0)

theorem strict_form (p : Proper P) (z : x ≠ 0) : 0 < form P x := by
  have k : 0 < x ⬝ᵥ x := by
    apply lt_of_le_of_ne (dotpos x)
    intro e
    apply z
    funext i
    have w := (Finset.sum_eq_zero_iff_of_nonneg (s := univ)
      (fun j _ => mul_self_nonneg (x j))).mp e.symm i (mem_univ i)
    simpa using w
  have v := p.cauchy z x
  exact lt_of_not_ge fun e => (not_le.mpr (pow_pos k 2))
    (v.trans (mul_nonpos_of_nonneg_of_nonpos (p.beta_pos z).le e))

theorem zero_partial (p : Proper P) (h : Partial P S 0 x) : x = 0 := by
  by_contra z
  have eq : form P x = 0 := by
    apply sum_eq_zero
    intro j _
    by_cases m : j ∈ S
    · simp [h.1 _ m]
    · simp [h.2 _ m]
  exact (strict_form p z).ne' eq

def col (P : Matrix I I ℝ) (i : I) := P *ᵥ Ell.unit i
def direction (i : I) (z : I → ℝ) := Ell.unit i - z

theorem frees (h : Partial P S (col P i) z) (ne : i ∉ S) :
    (∀ j ∈ S, (P *ᵥ direction i z) j = 0) ∧ direction i z i = 1 ∧
    ∀ j ∉ insert i S, direction i z j = 0 := by
  refine ⟨fun j m => ?_,?_,?_⟩
  · rw [direction,mulVec_sub,Pi.sub_apply,h.1 j m,col,sub_self]
  · simp [direction,Ell.unit,h.2 _ ne]
  intro j m
  simp only [mem_insert,not_or] at m
  simp [direction,Ell.unit,h.2 _ m.2,m.1]

theorem pivot (p : Proper P) (h : Partial P S (col P i) z) (ne : i ∉ S) :
    (P *ᵥ direction i z) i ≠ 0 := by
  intro t
  obtain ⟨u,e,b⟩ := frees h ne
  have k : Partial P (insert i S) 0 (direction i z) := by
    refine ⟨fun j m => ?_,b⟩
    rcases mem_insert.mp m with rfl|m
    · exact t
    exact u j m
  rw [zero_partial p k,Pi.zero_apply] at e;norm_num at e

def eliminate (P : Matrix I I ℝ) (i : I) (z d x : I → ℝ) :=
  let v := direction i z
  x + ((d i - (P *ᵥ x) i) / (P *ᵥ v) i) • v

theorem extend_solution (p : Proper P) (h : Partial P S (col P i) z) (ne : i ∉ S)
    (u : Partial P S d x) : Partial P (insert i S) d (eliminate P i z d x) := by
  obtain ⟨v,_,out⟩ := frees h ne
  constructor
  · intro j m
    simp only [eliminate,mulVec_add,mulVec_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    rcases mem_insert.mp m with rfl|m
    · rw [div_mul_cancel₀ _ (pivot p h ne)];ring
    rw [u.1 j m,v j m,mul_zero,add_zero]
  intro j m
  simp [eliminate,out j m,u.2 j (fun t => m (mem_insert_of_mem t))]

def column (P : Matrix I I ℝ) (d : I → ℝ) : Option I → I → ℝ
  | none => d
  | some i => col P i

def systems (P : Matrix I I ℝ) (d : I → ℝ) : List I → Option I → I → ℝ
  | [] => fun _ => 0
  | i::l =>
    let table := systems P d l
    fun j => eliminate P i (table (some i)) (column P d j) (table j)

theorem systems_ok (p : Proper P) (d : I → ℝ) {l : List I} (k : l.Nodup) :
    ∀ j, Partial P l.toFinset (column P d j) (systems P d l j) := by
  induction l with
  | nil => simp [Partial,systems]
  | cons i l ih =>
    obtain ⟨m,t⟩ := List.nodup_cons.mp k
    rw [List.toFinset_cons]
    exact fun j => extend_solution p (ih t (some i)) (by simpa) (ih t j)

theorem solve_eq (p : Proper P) (d : I → ℝ) :
    solve P d = systems P d univ.toList none := by
  have k := systems_ok p d (nodup_toList (univ : Finset I)) none
  have eq : P *ᵥ systems P d univ.toList none = d := funext fun i => k.1 i (by simp)
  unfold solve
  exact (congrArg (fun y => P⁻¹ *ᵥ y) eq).symm.trans (by
    rw [mulVec_mulVec,nonsing_inv_mul _ (IsUnit.mk0 _ p.pos.ne'),one_mulVec])

end PathTSP.LP
end

-- BitSize
open Finset Matrix
open scoped Classical
noncomputable section
namespace PathTSP.LP
open Ell

variable {I : Type} [Fintype I] [DecidableEq I] {B H n : ℕ}
    {x y z d c : I → ℝ} {r : Row I} {R U T : Finset (Row I)}


variable {a b t : ℝ} {j k : ℕ}

/-- Both numerator and nonzero denominator fit in signed magnitude with
at most B+1 magnitude bits. A reduced fraction is not required. -/
def Size (B : ℕ) (x : ℝ) :=
  ∃ v : ℝ, Integral v ∧ v ≠ 0 ∧ |v| ≤ 2^B ∧ Integral (v*x) ∧ |v*x| ≤ 2^B

theorem int_one : Integral 1 := ⟨1,by simp⟩
theorem int_zero : Integral 0 := ⟨0,by simp⟩

theorem prodBound (ha : |a| ≤ 2^j) (hb : |b| ≤ 2^k) : |a*b| ≤ 2^(j+k) := by
  rw [abs_mul,pow_add];exact mul_le_mul ha hb (abs_nonneg _) (by positivity)

theorem sumBound (ha : |a| ≤ 2^j) (hb : |b| ≤ 2^j) : |a+b| ≤ 2^(j+1) := by
  rw [pow_succ];linarith [abs_add_le a b]

theorem Size.ofInt (h : Integral a) (le : |a| ≤ 2^B) : Size B a :=
  ⟨1,int_one,one_ne_zero,by simpa using (one_le_pow₀ (n:=B) (by norm_num : (1:ℝ) ≤ 2)),
    by simpa using h,by simpa using le⟩
theorem Size.natCast {i : ℕ} (e : (i:ℝ) ≤ 2^B) : Size B (i:ℝ) :=
  Size.ofInt ⟨(i:ℤ),by simp⟩ (by rwa [abs_of_nonneg (Nat.cast_nonneg _)])
theorem Size.zero (B : ℕ) : Size B 0 := Size.ofInt int_zero (by rw [abs_zero];positivity)
theorem Size.one (B : ℕ) : Size B 1 := Size.ofInt int_one (by rw [abs_one];exact one_le_pow₀ (by norm_num))
theorem Size.pow (k : ℕ) : Size k (2^k) := by
  apply Size.ofInt ⟨(2:ℤ)^k,by simp⟩
  rw [abs_of_pos (by positivity : 0 < (2:ℝ)^k)]
theorem Size.mono (h : Size B a) (m : B ≤ H) : Size H a := by
  obtain ⟨v,k,n,s,e,t⟩ := h
  have u := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) m
  exact ⟨v,k,n,s.trans u,e,t.trans u⟩

theorem Size.abs (h : Size B a) : |a| ≤ 2^B := by
  obtain ⟨v,k,n,_,_,t⟩ := h
  rw [abs_mul] at t
  exact (le_mul_of_one_le_left (abs_nonneg _) (int_nonzero k n)).trans t

theorem Size.neg (h : Size B a) : Size B (-a) := by
  obtain ⟨v,k,n,s,e,t⟩ := h
  exact ⟨v,k,n,s,by simpa using int_zero.sub e,by simpa using t⟩

theorem Size.inv (h : Size B a) : Size B a⁻¹ := by
  by_cases m : a = 0
  · rw [m,_root_.inv_zero];exact Size.zero _
  obtain ⟨v,k,n,s,e,t⟩ := h
  refine ⟨v*a,e,mul_ne_zero n m,t,?_⟩
  rw [mul_inv_cancel_right₀ m]
  exact ⟨k,s⟩

theorem Size.mul (h : Size j a) (g : Size k b) : Size (j+k) (a*b) := by
  obtain ⟨v,r,n,s,e,t⟩ := h
  obtain ⟨w,l,m,u,f,z⟩ := g
  refine ⟨v*w,int_mul r l,mul_ne_zero n m,prodBound s u,?_⟩
  rw [show v*w*(a*b) = (v*a)*(w*b) from by ring]
  exact ⟨int_mul e f,prodBound t z⟩

theorem Size.div (h : Size j a) (g : Size k b) : Size (j+k) (a/b) := by
  rw [div_eq_mul_inv];exact h.mul g.inv

theorem Size.add (h : Size j a) (g : Size k b) : Size (j+k+1) (a+b) := by
  obtain ⟨v,r,n,s,e,t⟩ := h
  obtain ⟨w,l,m,u,f,z⟩ := g
  refine ⟨v*w,int_mul r l,mul_ne_zero n m,
    (prodBound s u).trans (pow_le_pow_right₀ (by norm_num) (Nat.le_succ _)),?_⟩
  rw [show v*w*(a+b) = (v*a)*w+v*(w*b) from by ring]
  exact ⟨(int_mul e l).add (int_mul r f),sumBound (prodBound t u) (prodBound s z)⟩

theorem Size.sub (h : Size j a) (g : Size k b) : Size (j+k+1) (a-b) := by
  rw [sub_eq_add_neg];exact h.add g.neg

theorem Size.sq (h : Size j a) : Size (j+j) (a^2) := by rw [_root_.sq];exact h.mul h

theorem sum_size {J : Type} {S : Finset J} {f : J → ℝ} (k : ∀ i ∈ S, Size B (f i)) :
    Size (S.card * (B+1)) (∑ i ∈ S, f i) := by
  induction S using Finset.induction_on with
  | empty => rw [sum_empty];exact Size.zero _
  | @insert i S h ih =>
    rw [sum_insert h,card_insert_of_notMem h,add_mul,one_mul]
    exact ((k i (mem_insert_self ..)).add (ih fun j m => k j (mem_insert_of_mem m))).mono (by omega)

omit [DecidableEq I] in
theorem size_dot (a : ∀ i, Size B (x i)) (b : ∀ i, Size H (y i)) :
    Size (Fintype.card I * (B+H+1)) (x ⬝ᵥ y) := by
  rw [← card_univ]
  exact sum_size (f := fun i => x i*y i) fun i _ => (a i).mul (b i)

end PathTSP.LP
end

-- SmallSolve
open Finset Matrix
open scoped Classical
noncomputable section
namespace PathTSP.LP
open Ell

variable {I : Type} [Fintype I] [DecidableEq I] {B H n : ℕ}
    {x y z d c : I → ℝ} {r : Row I} {R U T : Finset (Row I)}


variable {S : Finset I} {P : Matrix I I ℝ} {i : I} {w : I → ℝ}

theorem common {J : Type} (S : Finset J) (f : J → ℝ) (h : ∀ i ∈ S, Size B (f i)) :
    ∃ v : ℝ, Integral v ∧ v ≠ 0 ∧ |v| ≤ 2^(S.card*B) ∧ ∀ i ∈ S, Integral (v*f i) := by
  induction S using Finset.induction_on with
  | empty => exact ⟨1,int_one,one_ne_zero,by simp,by simp⟩
  | @insert i S m ih =>
    obtain ⟨v,z,n,l,k⟩ := ih fun i s => h i (mem_insert_of_mem s)
    obtain ⟨w,t,q,r,e,_⟩ := h i (mem_insert_self ..)
    rw [card_insert_of_notMem m,add_mul,one_mul]
    refine ⟨v*w,int_mul z t,mul_ne_zero n q,prodBound l r,?_⟩
    intro j s
    rcases mem_insert.mp s with rfl|s
    · rw [mul_assoc];exact int_mul z e
    rw [mul_right_comm];exact int_mul (k j s) t

def clearBits (n B : ℕ) := n * (n+1) * B + B
def solutionBits (n B : ℕ) := detBits n (clearBits n B)
omit [DecidableEq I] in
theorem scaled {M : Matrix I I ℝ} (p : ∀ i j, Size B (M i j)) (r : ∀ i, Size B (y i)) :
    ∃ v : ℝ, v ≠ 0 ∧
      (∀ i j, Integral ((v • M) i j) ∧ |(v • M) i j| ≤ 2^clearBits (Fintype.card I) B) ∧
      (∀ i, Integral ((v • y) i) ∧ |(v • y) i| ≤ 2^clearBits (Fintype.card I) B) := by
  let f := fun z : I × Option I => match z.2 with
    | none => y z.1
    | some j => M z.1 j
  have t (i) : Size B (f i) := by
    rcases i with ⟨i,_|j⟩
    · exact r i
    · exact p i j
  obtain ⟨v,_,n,m,k⟩ := common univ f (fun i _ => t i)
  rw [card_univ,Fintype.card_prod,Fintype.card_option] at m
  exact ⟨v,n,fun i j => ⟨k (i,some j) (mem_univ _),prodBound m (p i j).abs⟩,
    fun i => ⟨k (i,none) (mem_univ _),prodBound m (r i).abs⟩⟩

theorem small_linear {M : Matrix I I ℝ} (p : ∀ i j, Size B (M i j)) (r : ∀ i, Size B (y i))
    (h : M.det ≠ 0) (e : M *ᵥ x = y) (i : I) :
    Size (solutionBits (Fintype.card I) B) (x i) := by
  obtain ⟨v,n,s,t⟩ := scaled p r
  have eq : (v • M) *ᵥ x = v • y := by rw [act_scale,e]
  refine ⟨(v • M).det,int_det (fun a b => (s a b).1),
    by rw [det_smul];exact mul_ne_zero (pow_ne_zero _ n) h,det_bound (fun a b => (s a b).2),?_⟩
  rw [solve_product eq]
  constructor
  · apply int_det
    intro a b
    rw [updateCol_apply];split
    · exact (t a).1
    exact (s a b).1
  · apply det_bound
    intro a b
    rw [updateCol_apply];split
    · exact (t a).2
    exact (s a b).2

def masked (P : Matrix I I ℝ) (S : Finset I) :=
  Matrix.of fun i j => if i ∈ S then P i j else (1 : Matrix I I ℝ) i j
def mask (d : I → ℝ) (S : Finset I) := fun i => if i ∈ S then d i else 0

theorem masked_eq : masked P S *ᵥ x = mask d S ↔ Partial P S d x := by
  have f (i) : (masked P S *ᵥ x) i = if i ∈ S then (P *ᵥ x) i else x i := by
    by_cases a : i ∈ S
    · simp [masked,mulVec,dotProduct,a]
    · have k : (masked P S *ᵥ x) i = ((1 : Matrix I I ℝ) *ᵥ x) i := by
        simp [masked,mulVec,dotProduct,a]
      rw [k,one_mulVec,if_neg a]
  rw [funext_iff]
  simp only [f,mask,Partial]
  constructor
  · intro h
    exact ⟨fun i t => by simpa [t] using h i,fun i t => by simpa [t] using h i⟩
  rintro ⟨a,b⟩ i
  split
  · exact a i ‹_›
  exact b i ‹_›

theorem Partial.small (p : Proper P) (s : ∀ i j, Size B (P i j)) (t : ∀ i, Size B (d i))
    (h : Partial P S d x) (i : I) : Size (solutionBits (Fintype.card I) B) (x i) := by
  have n : (masked P S).det ≠ 0 := by
    intro z
    obtain ⟨x,ne,k⟩ := exists_mulVec_eq_zero_iff.mpr z
    have e : mask (0:I → ℝ) S = 0 := by ext j;simp [mask]
    exact ne (zero_partial p (masked_eq.mp (k.trans e.symm)))
  apply small_linear _ _ n (masked_eq.mpr h)
  · intro a b
    simp only [masked,of_apply,one_apply]
    split
    · exact s _ _
    split
    · exact Size.one _
    exact Size.zero _
  intro a;unfold mask;split
  · exact t a
  exact Size.zero _

theorem column_size (s : ∀ i j, Size B (P i j)) (t : ∀ i, Size B (d i)) (j : Option I) (i : I) :
    Size B (column P d j i) := by
  cases j with
  | none => exact t _
  | some z =>
    rw [column,col,Ell.unit,mulVec_single_one]
    exact s i z

theorem systems_small (p : Proper P) (s : ∀ i j, Size B (P i j)) (t : ∀ i, Size B (d i))
    {l : List I} (k : l.Nodup) (j : Option I) (i : I) :
    Size (solutionBits (Fintype.card I) B) (systems P d l j i) :=
  Partial.small p s (column_size s t j) (systems_ok p d k j) i

theorem solve_small (p : Proper P) (s : ∀ i j, Size B (P i j)) (t : ∀ i, Size B (d i))
    (i : I) : Size (solutionBits (Fintype.card I) B) (solve P d i) := by
  rw [solve_eq p];exact systems_small p s t (nodup_toList _) none _

end PathTSP.LP
end

-- StateSize
open Finset Matrix
open scoped Classical
noncomputable section
namespace PathTSP.LP
open Ell

variable {I : Type} [Fintype I] [DecidableEq I] {B H n : ℕ}
    {x y z d c : I → ℝ} {r : Row I} {R U T : Finset (Row I)}


variable {k D : ℕ} {q : I → ℝ} {m : Shape I} {d₀ : ℝ}

def stateSize (m : Shape I) (D : ℕ) :=
  (∀ i j, Size D (m.P i j)) ∧ (∀ i, Size D (m.r i))

def initSize (n B : ℕ) := n + 2 + B
def invSize (n : ℕ) := 6+n
def shrinkSize (n : ℕ) := 3+(invSize n+invSize n)+1
def scaleSize (n B : ℕ) := 3 * height n B (iterations n B)
def addSize (n B : ℕ) :=
  let l := scaleSize n B
  let w := invSize n
  let a := shrinkSize n
  let f := tolerance n B
  a + (w+(l+l)+(B+B)) + 1 + ((w+(B+f+1)+(l+l))+(w+l)+1+B) + 1
def atSize (n B k : ℕ) := initSize n B + k*addSize n B
def engineBits (n B : ℕ) := atSize n B (iterations n B)

theorem initial_size (I : Type) [Fintype I] [DecidableEq I] (B : ℕ) :
    stateSize (Shape.start I) (initSize (Fintype.card I) B) := by
  refine ⟨?_,fun _ => Size.zero _⟩
  intro i j
  simp only [Shape.start,radius,smul_apply,smul_eq_mul,one_apply]
  split
  · rw [mul_one,one_div]
    exact (Size.pow _).inv.mono (Nat.le_add_right ..)
  rw [mul_zero];exact Size.zero _

theorem rate_small (n : ℕ) : Size (invSize n) (rate n) := by
  have s : Size 6 (64:ℝ) := Size.ofInt ⟨64,by norm_num⟩ (by norm_num)
  rw [rate,one_div]
  exact (s.mul (Size.natCast (power_bound n))).inv
theorem retain_small (n : ℕ) : Size (shrinkSize n) (retain n) := by
  have s : Size 3 (8:ℝ) := Size.ofInt ⟨8,by norm_num⟩ (by norm_num)
  exact ((Size.one 0).sub (s.mul (rate_small n).sq)).mono (by unfold shrinkSize;omega)

theorem axis_small (m : Shape I) (q : I → ℝ) (t : k ≤ iterations (Fintype.card I) B) :
    Size (scaleSize (Fintype.card I) B) (axis m q B k) := by
  let n := Fintype.card I
  let z := height n B k
  have v : z ≤ height n B (iterations n B) := by unfold z height n;omega
  have s := index_le z (beta m.P q)
  exact ((Size.pow _).div (Size.pow _)).mono (by
    change index z (beta m.P q) + z ≤ 3 * height n B (iterations n B)
    omega)

theorem update_size (a : stateSize m D) (t : k ≤ iterations (Fintype.card I) B)
    (u : ∀ i, Size B (q i)) (v : Size (B+tolerance (Fintype.card I) B+1) d₀) :
    stateSize (move B k m q d₀) (D + addSize (Fintype.card I) B) := by
  let n := Fintype.card I
  have l := axis_small m q t
  have w := rate_small n
  have e := retain_small n
  refine ⟨?_,?_⟩
  · intro i j
    simp only [move,Shape.update]
    exact ((e.mul (a.1 i j)).add ((w.div l.sq).mul ((u i).mul (u j)))).mono (by
      unfold addSize;dsimp only [n];omega)
  intro i
  simp only [move,Shape.update,adjust,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  exact ((e.mul (a.2 i)).add ((((w.mul v).div l.sq).sub (w.div l)).mul (u i))).mono (by
    unfold addSize;dsimp only [n];omega)

def sizedResponse (B : ℕ) : Response I → Prop
  | .plane q d => (∀ i, Size B (q i)) ∧ Size (B+tolerance (Fintype.card I) B+1) d
  | _ => True

omit [DecidableEq I] in
theorem respond_size (h : r.small B) :
    sizedResponse B (respond (tolerance (Fintype.card I) B) r) := by
  unfold respond
  split
  · trivial
  exact ⟨fun i => Size.ofInt ⟨r.a i,rfl⟩ (h.2 i),(Size.ofInt ⟨r.b,rfl⟩ h.1).add
    (by rw [radius,one_div];exact (Size.pow _).inv)⟩

theorem query_size (o : Probe R) (h : Bounds R B) (x : I → ℝ) :
    sizedResponse B (query o B x) := by
  dsimp only [query]
  split
  · rename_i e
    apply respond_size
    apply h.all
    rcases mem_union.mp (mem_filter.mp (selectRow_mem e)).1 with a|a
    · exact mem_union_left _ (mem_union_right _ a)
    exact mem_union_right _ a
  split
  · rename_i k
    exact respond_size (h _ (o.sound _ (clip_box x) (mem_filter.mp (selectRow_mem k)).1))
  trivial

/-- All successive query states of the loop, including the initial state. -/
inductive Reached (o : Probe R) (B : ℕ) : ℕ → Shape I → Prop where
  | initial : Reached o B 0 (.start I)
  | next {k : ℕ} {m : Shape I} {q : I → ℝ} {d : ℝ} :
      Reached o B k m → k < iterations (Fintype.card I) B →
      query o B m.center = .plane q d → Reached o B (k+1) (move B k m q d)

variable {o : Probe R}

theorem Reached.sized (h : Bounds R B) (e : Reached o B k m) :
    m.Progress k ∧ k ≤ iterations (Fintype.card I) B ∧ stateSize m (atSize (Fintype.card I) B k) := by
  induction e with
  | initial => exact ⟨Shape.init _,Nat.zero_le _,by simpa [atSize] using initial_size I B⟩
  | @next k m q d _ l eq ih =>
    have a := query_size o h m.center
    have b := query_ok o h m.center
    rw [eq,sizedResponse] at a
    rw [eq,Correct] at b
    refine ⟨ih.1.advance (ih.1.step b.1 b.2.1),l,?_⟩
    rw [atSize,add_mul,one_mul,← Nat.add_assoc]
    exact update_size ih.2.2 l.le a.1 a.2

def querySize (n B : ℕ) := solutionBits n (engineBits n B)

theorem Reached.uniform (h : Bounds R B) (e : Reached o B k m) :
    stateSize m (engineBits (Fintype.card I) B) := by
  obtain ⟨_,l,s⟩ := e.sized h
  have z : atSize (Fintype.card I) B k ≤ engineBits (Fintype.card I) B :=
    Nat.add_le_add_left (Nat.mul_le_mul_right _ l) _
  exact ⟨fun i j => (s.1 i j).mono z,fun i => (s.2 i).mono z⟩

theorem Reached.center (h : Bounds R B) (e : Reached o B k m) (i : I) :
    Size (querySize (Fintype.card I) B) (m.center i) :=
  solve_small (e.sized h).1.proper (e.uniform h).1 (e.uniform h).2 i

theorem Reached.clip (h : Bounds R B) (e : Reached o B k m) (i : I) :
    Size (querySize (Fintype.card I) B) (PathTSP.LP.clip m.center i) := by
  unfold PathTSP.LP.clip
  rcases min_choice (max (m.center i) 0) 1 with t|t
  · rw [t]
    rcases max_choice (m.center i) 0 with z|z
    · rw [z];exact e.center h _
    rw [z];exact Size.zero _
  rw [t];exact Size.one _

end PathTSP.LP
end

-- ReconBits
open Finset Matrix
open scoped Classical
noncomputable section
namespace PathTSP.LP
open Ell

variable {I : Type} [Fintype I] [DecidableEq I] {B H n : ℕ}
    {x y z d c : I → ℝ} {r : Row I} {R U T : Finset (Row I)}


variable {l u v : ℝ} {a b k i j : ℕ}

theorem inv_frac (h : Size B v) (p : (k:ℝ) < v) (t : v < (k:ℝ) + 1) :
    Size B (1 / (v-k)) := by
  obtain ⟨d,z,n,u,e,_⟩ := h
  have q := sub_pos.mpr p
  have j : Integral (d*(v-k)) := by
    rw [mul_sub];exact e.sub (int_mul z ⟨(k:ℤ),by simp⟩)
  refine ⟨_,j,mul_ne_zero n q.ne',?_,?_⟩
  · rw [abs_mul,abs_of_pos q]
    exact (mul_le_of_le_one_right (abs_nonneg _) (by linarith : v-(k:ℝ) ≤ 1)).trans u
  rw [mul_assoc,mul_one_div,div_self q.ne',mul_one]
  exact ⟨z,u⟩

inductive Visits : ℕ → ℝ → ℝ → ℝ → ℝ → Prop where
  | root (n : ℕ) (l u : ℝ) : Visits n l u l u
  | tail {n : ℕ} {l u y z : ℝ} : u < (⌈l⌉₊:ℝ) →
      Visits n (1/(u-⌊l⌋₊)) (1/(l-⌊l⌋₊)) y z → Visits (n+1) l u y z

theorem visits_small {s t : ℝ} (h : Visits n l u s t) (p : 1 ≤ l) (m : l ≤ u)
    (a : Size B l) (b : Size B u) : 1 ≤ s ∧ s ≤ t ∧ Size B s ∧ Size B t := by
  induction h with
  | root => exact ⟨p,m,a,b⟩
  | @tail n l u y z e _ ih =>
    obtain ⟨_,j,k⟩ := reciprocal p e m
    have v := j.trans_le m
    exact ih ((le_div_iff₀ (sub_pos.mpr v)).mpr (by linarith))
      (one_div_le_one_div_of_le (sub_pos.mpr j) (sub_le_sub_right m _))
      (inv_frac b v k) (inv_frac a j (m.trans_lt k))

theorem bisect_limits (check : ℕ → Bool) (n k : ℕ) :
    k ≤ bisect check n k ∧ bisect check n k + 1 ≤ k+2^n := by
  induction n generalizing k with
  | zero => simp [bisect]
  | succ n ih =>
    rw [bisect,pow_succ]
    split
    · have := ih k;omega
    have := ih (k + 2^n);omega

def reconBits (H B : ℕ) := stages H B + 1 + precisionBits B

theorem recon_bound (check : ℕ → Bool) (H B : ℕ) {s t : ℝ} :
    let n := stages H B
    let d := factor B
    let j := bisect check n d
    Visits n (j/(d:ℝ)) (((j:ℝ)+1)/d) s t →
      1 ≤ s ∧ s ≤ t ∧ Size (reconBits H B) s ∧ Size (reconBits H B) t := by
  intro n d j h
  obtain ⟨m,k⟩ := bisect_limits check n d
  have p := factor_pos B
  have l : (j:ℝ)+1 ≤ 2^(n+1) := by simpa using index_size H B k
  have q : Size (precisionBits B) (d:ℝ) := Size.natCast (by simp [d,factor])
  exact visits_small h ((le_div_iff₀ p).mpr (by rw [one_mul];exact_mod_cast m))
    (div_le_div_of_nonneg_right (by linarith) p.le)
    ((Size.natCast (show (j:ℝ) ≤ 2^(n+1) by linarith)).div q)
    ((Size.ofInt ⟨(j:ℤ)+1,by simp⟩ (by rw [abs_of_nonneg (by positivity)];exact l)).div q)

end PathTSP.LP
end

-- Canonical
open Finset Matrix
open scoped Classical
noncomputable section
namespace PathTSP.LP
open Ell

variable {I : Type} [Fintype I] [DecidableEq I] {B H n : ℕ}
    {x y z d c : I → ℝ} {r : Row I} {R U T : Finset (Row I)}


def first : List I → ((I → ℝ) → Prop) → (I → ℝ) → Prop
  | [], P, x => P x
  | i::l, P, x => Minimum P (fun y => y i) x ∧ first l (fun y => P y ∧ y i = x i) x

variable {P : (I → ℝ) → Prop} {l : List I}

omit [Fintype I] [DecidableEq I] in
theorem first_mem (a : first l P x) : P x := by
  cases l with
  | nil => exact a
  | cons _ _ => exact a.1.valid

theorem first_exists (h : Face R P) (k : ∃ x, P x) (l : List I) : ∃ x, first l P x := by
  induction l generalizing P with
  | nil => exact k
  | cons i l ih =>
    obtain ⟨z,m,_⟩ := h.optimal k (coeff (coordinate i))
    have t := h.restrict m
    have u : (fun y => coeff (coordinate i) ⬝ᵥ y) = (fun y => y i) :=
      funext (coordinate_dot i)
    rw [u] at m
    have eq : refineBy P (coeff (coordinate i)) (coeff (coordinate i) ⬝ᵥ z) =
        fun y => P y ∧ y i = z i := by funext y;rw [refineBy,coordinate_dot,coordinate_dot]
    rw [eq] at t
    obtain ⟨y,j⟩ := ih t ⟨z,m.valid,rfl⟩
    obtain ⟨v,e⟩ := first_mem j
    rw [← e] at j
    exact ⟨y,⟨v,fun w u => e.le.trans (m.le _ u)⟩,j⟩

omit [Fintype I] in
theorem first_rank (no : l.Nodup) (h : first l P x) :
    ∃ p : I → ℕ, ∀ i ∈ l, ∀ y, P y →
      (∀ j ∈ l, p j < p i → y j = x j) → x i ≤ y i := by
  induction l generalizing P with
  | nil => exact ⟨fun _ => 0,by simp⟩
  | cons i l ih =>
    rw [first] at h
    obtain ⟨ne,n⟩ := List.nodup_cons.mp no
    obtain ⟨p,r⟩ := ih n h.2
    let f := fun j => if j = i then 0 else p j+1
    refine ⟨f,fun j m y u k => ?_⟩
    rcases List.mem_cons.mp m with e|e
    · rw [e];exact h.1.le _ u
    have ji : j ≠ i := fun z => ne (z ▸ e)
    have a := k _ (List.mem_cons_self ..) (by simp [f,ji])
    apply r _ e _ ⟨u,a⟩
    intro z w t
    have zi : z ≠ i := fun b => ne (b ▸ w)
    exact k z (List.mem_cons_of_mem _ w) (by simp [f,ji,zi,t])

def Canon (P : (I → ℝ) → Prop) (c x : I → ℝ) :=
  Minimum P (cost c) x ∧ first univ.toList (fun y => P y ∧ cost c y = cost c x) x

theorem Canon.ok (h : Canon P c x) : Opt.LexMin P c x := by
  obtain ⟨p,k⟩ := first_rank (nodup_toList _) h.2
  exact ⟨h.1,p,fun i y a b e => k i (by simp) y ⟨a,b⟩ (fun j _ l => e j l)⟩

theorem canonical (R : Finset (Row I)) (c : I → ℝ) (k : ∃ x, Feas R x) :
    ∃ x, Canon (Feas R) c x := by
  obtain ⟨x,m,_⟩ := (whole R).optimal k c
  obtain ⟨y,f⟩ := first_exists ((whole R).restrict m) ⟨x,m.valid,rfl⟩ univ.toList
  obtain ⟨v,e⟩ := first_mem f
  unfold refineBy at f
  rw [← e] at f
  exact ⟨y,⟨v,fun z u => e.le.trans (m.le z u)⟩,f⟩

def ideal (R : Finset (Row I)) (c : I → ℝ) : Option (I → ℝ) :=
  if h : ∃ x, Feas R x then some (canonical R c h).choose else none

theorem ideal_ok (R : Finset (Row I)) (c : I → ℝ) : Opt.Answer (Feas R) c (ideal R c) := by
  rw [ideal]
  split
  · rename_i k
    exact (canonical R c k).choose_spec.ok
  assumption

theorem first_fill (o : Probe R) (s : Stage R U B) (h : first l (Feas (R ∪ U)) x) :
    ∀ i ∈ l, fill o B l U i = x i := by
  induction l generalizing U with
  | nil => simp
  | cons j l ih =>
    rw [first] at h
    let v := coordinate j
    let z := selectRat o B U v
    let W := pinned B U v z
    let t := scalar (Fintype.card I) B z
    have a : Stage R W B ∧ (∀ y, Feas (R ∪ W) y ↔ Feas (R ∪ U) y ∧ y j = t) ∧
        ∀ y, Feas (R ∪ U) y → t ≤ y j := by
      simpa only [coordinate_dot] using pin_face o s (coordinate_fit j B)
    obtain ⟨y,m⟩ := a.1.existsPoint
    obtain ⟨u,e⟩ := (a.2.1 y).mp m
    have b : t = x j := le_antisymm (a.2.2 _ h.1.valid) ((h.1.le _ u).trans_eq e)
    have f : (fun y => Feas (R ∪ U) y ∧ y j = x j) = Feas (R ∪ W) := by
      funext y;rw [← b];exact propext (a.2.1 y).symm
    have k := h.2
    rw [f] at k
    intro i mi
    change Function.update (fill o B l W) j t i = _
    by_cases q : i = j
    · rw [q,Function.update_self,b]
    rw [Function.update_of_ne q]
    exact ih a.1 k _ ((List.mem_cons.mp mi).resolve_left q)

def Encodes (w : I → ℤ) (c : I → ℝ) := ∃ v : ℝ, 0 < v ∧ ∀ i, coeff w i = v*c i

omit [DecidableEq I] in
theorem Encodes.dot {w : I → ℤ} (h : Encodes w c) (x y : I → ℝ) :
    coeff w ⬝ᵥ x ≤ coeff w ⬝ᵥ y ↔ cost c x ≤ cost c y := by
  obtain ⟨v,p,e⟩ := h
  simp only [cost,dotProduct,e,mul_assoc,← mul_sum]
  exact ⟨fun j => le_of_mul_le_mul_left j p,fun j => mul_le_mul_of_nonneg_left j p.le⟩

/-- All positive integer rescalings give *the same* answer, including ties. -/
theorem ideal_eq (o : Probe R) {w : I → ℤ} (h : Bounds R B) (f : Fits w B)
    (e : Encodes w c) : ideal R c = optimize o B w := by
  rw [ideal,optimize]
  split
  · rename_i a
    rw [if_pos ((ask_ok o h).1.mpr a)]
    let x := (canonical R c a).choose
    have k : Canon (Feas R) c x := (canonical R c a).choose_spec
    let z := selectRat o B ∅ w
    let V := pinned B ∅ w z
    let v := scalar (Fintype.card I) B z
    have p : Stage R V B ∧ (∀ y, Feas (R ∪ V) y ↔ Feas R y ∧ coeff w ⬝ᵥ y = v) ∧
        ∀ y, Feas R y → v ≤ coeff w ⬝ᵥ y := by
      simpa only [union_empty] using pin_face o (Stage.start h a) f
    obtain ⟨u,m⟩ := p.1.existsPoint
    obtain ⟨l,t⟩ := (p.2.1 u).mp m
    have val : coeff w ⬝ᵥ x = v := le_antisymm (((e.dot x u).mpr (k.1.le _ l)).trans_eq t)
      (p.2.2 x k.1.valid)
    have eq : (fun y => Feas R y ∧ cost c y = cost c x) = Feas (R ∪ V) := by
      funext y
      apply propext
      rw [p.2.1 y,← val,le_antisymm_iff,le_antisymm_iff (a := coeff w ⬝ᵥ y),e.dot,e.dot]
    have b := k.2
    rw [eq] at b
    exact congrArg some (funext fun i => (first_fill o p.1 b i (by simp)).symm)
  · rename_i a
    rw [if_neg (mt (ask_ok o h).1.mp a)]

end PathTSP.LP
end

-- ScaleInput
open Finset Matrix
open scoped Classical
noncomputable section
namespace PathTSP.LP
open Ell

variable {I : Type} [Fintype I] [DecidableEq I] {B H n : ℕ}
    {x y z d c : I → ℝ} {r : Row I} {R U T : Finset (Row I)}


def Denoms (B : ℕ) (c d : I → ℝ) :=
  ∀ i, Integral (d i) ∧ d i ≠ 0 ∧ |d i| ≤ 2^B ∧ Integral (d i*c i) ∧ |d i*c i| ≤ 2^B

omit [Fintype I] [DecidableEq I] in
theorem denoms_iff : (∀ i, Size B (c i)) ↔ ∃ d, Denoms B c d := by
  constructor
  · intro k
    unfold Size at k
    choose d h using k
    exact ⟨d,h⟩
  rintro ⟨d,h⟩ i
  exact ⟨d i,h i⟩

omit [Fintype I] in
theorem iprod (d : I → ℝ) (m : ∀ i, Integral (d i)) (S : Finset I) : Integral (∏ i ∈ S, d i) := by
  induction S using Finset.induction_on with
  | empty => simpa using int_one
  | @insert i S k ih => rw [prod_insert k];exact int_mul (m _) ih

def scaleBy (d : I → ℝ) := |∏ i, d i|
def encode (c d : I → ℝ) := fun i => ⌊scaleBy d * c i⌋
def encBits (n B : ℕ) := n*B + B

theorem Denoms.valid (h : Denoms B c d) :
    Fits (encode c d) (encBits (Fintype.card I) B) ∧ Encodes (encode c d) c := by
  have ex : (∏ i, d i) ≠ 0 := prod_ne_zero_iff.mpr (fun i _ => (h i).2.1)
  have v : scaleBy d ≤ 2^(Fintype.card I * B) := by
    rw [scaleBy,abs_prod,Nat.mul_comm,pow_mul]
    exact (prod_le_prod (fun _ _ => abs_nonneg _) (fun i _ => (h i).2.2.1)).trans_eq (by simp)
  have e (i) : coeff (encode c d) i = scaleBy d * c i := by
    have k : Integral ((∏ j, d j) * c i) := by
      rw [← prod_erase_mul _ d (mem_univ i),mul_assoc]
      exact int_mul (iprod d (fun j => (h j).1) _) (h i).2.2.2.1
    have t : Integral (scaleBy d*c i) := by
      unfold scaleBy
      rcases le_total 0 (∏ j, d j) with l|l
      · rwa [abs_of_nonneg l]
      rw [abs_of_nonpos l,neg_mul]
      simpa using int_zero.sub k
    obtain ⟨a,z⟩ := t
    simp [coeff,encode,z]
  refine ⟨fun i => ?_,_,abs_pos.mpr ex,e⟩
  rw [e,encBits]
  exact prodBound (by simpa [scaleBy] using v) (Size.abs ⟨d i,h i⟩)

theorem implement (o : Probe R) (m : Bounds R H) (h : Denoms B c d) :
    ideal R c = optimize o (H + encBits (Fintype.card I) B) (encode c d) := by
  obtain ⟨f,e⟩ := h.valid
  exact ideal_eq o (m.mono (Nat.le_add_right ..))
    (fun i => (f i).trans (pow_le_pow_right₀ (by norm_num) (Nat.le_add_left ..))) e

theorem first_corner {P : (I → ℝ) → Prop} (h : Face R P) (f : first univ.toList P x) : Corner R x := by
  have e (l : List I) (P : (I → ℝ) → Prop) (a : Face R P) (k : first l P x) :
      ∃ y, P y ∧ Corner R y ∧ ∀ i ∈ l, x i = y i := by
    induction l generalizing P with
    | nil =>
      obtain ⟨y,j,z⟩ := a.corner ⟨x,k⟩
      exact ⟨y,j,z,by simp⟩
    | cons i l ih =>
      rw [first] at k
      have w : Minimum P (fun y => coeff (coordinate i) ⬝ᵥ y) x := by
        rw [show (fun y => coeff (coordinate i) ⬝ᵥ y) = fun y => y i from funext (coordinate_dot i)]
        exact k.1
      have m : Face R (fun y => P y ∧ y i = x i) := by
        have z := a.restrict w
        rw [show refineBy P (coeff (coordinate i)) (coeff (coordinate i) ⬝ᵥ x) =
          (fun y => P y ∧ y i = x i) from by funext y;rw [refineBy,coordinate_dot,coordinate_dot]] at z
        exact z
      obtain ⟨y,⟨t,u⟩,r,j⟩ := ih _ m k.2
      exact ⟨y,t,r,fun i mi => (List.mem_cons.mp mi).elim (fun z => by rw [z,u]) (j i)⟩
  obtain ⟨y,_,k,j⟩ := e _ P h f
  rw [show x = y from funext fun i => j _ (by simp)]
  exact k

theorem output_size (h : Bounds R B) (e : ideal R c = some x) (i : I) :
    Size (vertexBits (Fintype.card I) B) (x i) := by
  have a : Canon (Feas R) c x := by
    rw [ideal] at e
    split at e
    · rename_i k
      rw [← Option.some.inj e];exact (canonical R c k).choose_spec
    contradiction
  have m : Minimum (Feas R) (fun y => c ⬝ᵥ y) x := a.1
  have t := first_corner ((whole R).restrict m) a.2
  obtain ⟨v,j,l,u,f⟩ := t.grid h
  have z := zero_le_one.trans l
  refine ⟨v,j,ne_of_gt (zero_lt_one.trans_le l),by rwa [abs_of_nonneg z],f i,?_⟩
  obtain ⟨p,k⟩ := m.valid.1 i
  rw [abs_of_nonneg (mul_nonneg z p)]
  exact (mul_le_of_le_one_right z k).trans u

end PathTSP.LP
end
