import BoxLP.Feasible

/- Adapted from the local PathTSP-Lean project, Lean 4.19. See the provenance index. -/
-- Recover
open Finset Matrix
open scoped Classical
noncomputable section
namespace PathTSP.LP
open Ell

variable {I : Type} [Fintype I] [DecidableEq I] {B H n : ℕ}
    {x y z d c : I → ℝ} {r : Row I} {R U T : Finset (Row I)}


variable {l u v : ℝ} {a b k i j : ℕ}

structure Located (l u : ℝ) (a b : ℕ) : Prop where
  pos : 0 < b
  left : l * b ≤ a
  right : (a:ℝ) ≤ u * b

theorem Located.order (h : Located l u a b) : l ≤ u :=
  le_of_mul_le_mul_right (h.left.trans h.right) (by exact_mod_cast h.pos : (0:ℝ) < b)

theorem Located.num (h : Located l u a b) (p : 1 ≤ l) : b ≤ a := by
  exact_mod_cast (le_trans (le_mul_of_one_le_left (Nat.cast_nonneg b) p) h.left)

theorem Located.down (h : Located l u a b) (p : (k:ℝ) < l) (t : u < k+1) :
    0 < a - k*b ∧ a-k*b < b ∧
      Located (1 / (u-k)) (1 / (l-k)) b (a-k*b) := by
  have q : (0:ℝ) < b := by exact_mod_cast h.pos
  have m : k*b < a := by
    exact_mod_cast (mul_lt_mul_of_pos_right p q).trans_le h.left
  have e : ((a-k*b : ℕ):ℝ) = a-(k:ℝ)*b := by rw [Nat.cast_sub m.le,Nat.cast_mul]
  have z : (0:ℝ) < l-k := sub_pos.mpr p
  have z' : (0:ℝ) < u-k := sub_pos.mpr (p.trans_le h.order)
  have r : a-k*b < b := by
    have w := h.right.trans_lt (mul_lt_mul_of_pos_right t q)
    have s : ((a-k*b : ℕ):ℝ) < b := by rw [e];linarith
    exact_mod_cast s
  refine ⟨Nat.sub_pos_of_lt m,r,Nat.sub_pos_of_lt m,?_,?_⟩
  · rw [e,div_mul_eq_mul_div,div_le_iff₀ z'];linarith [h.right]
  · rw [e,div_mul_eq_mul_div,le_div_iff₀ z];linarith [h.left]

theorem Located.up (h : Located (1 / (u-k)) (1 / (l-k)) i j) (p : (k:ℝ) < l)
    (t : l ≤ u) : Located l u (k*i+j) i := by
  have z : (0:ℝ) < l-k := sub_pos.mpr p
  have z' : (0:ℝ) < u-k := sub_pos.mpr (p.trans_le t)
  have r := h.right
  have s := h.left
  rw [div_mul_eq_mul_div,le_div_iff₀ z] at r
  rw [div_mul_eq_mul_div,div_le_iff₀ z'] at s
  have q : (0:ℝ) < j := by exact_mod_cast h.pos
  refine ⟨?_,?_,?_⟩
  · have e : 0 < (i:ℝ) := by
      by_contra! no
      linarith [mul_nonpos_of_nonpos_of_nonneg no z'.le]
    exact_mod_cast e
  · push_cast;linarith
  · push_cast;linarith

def recover : ℕ → ℝ → ℝ → ℕ × ℕ
  | 0, _, _ => (0,1)
  | n+1, l, u =>
    if (⌈l⌉₊:ℝ) ≤ u then (⌈l⌉₊,1)
    else
      let k := ⌊l⌋₊
      let r := recover n (1 / (u-k)) (1 / (l-k))
      (k*r.1 + r.2,r.1)

theorem reciprocal (p : 1 ≤ l) (t : u < (⌈l⌉₊:ℝ)) (le : l ≤ u) :
    1 ≤ ⌊l⌋₊ ∧ (⌊l⌋₊:ℝ) < l ∧ u < (⌊l⌋₊:ℝ) + 1 := by
  have z := Nat.floor_le (zero_le_one.trans p)
  have k : ⌈l⌉₊ ≤ ⌊l⌋₊ + 1 := Nat.ceil_le.mpr (by push_cast; exact (Nat.lt_floor_add_one l).le)
  have e : (⌈l⌉₊:ℝ) ≤ (⌊l⌋₊:ℝ) + 1 := by exact_mod_cast k
  refine ⟨Nat.le_floor (by simpa using p),lt_of_le_of_ne z (fun q => ?_),t.trans_le e⟩
  have a : ⌈l⌉₊ ≤ ⌊l⌋₊ := Nat.ceil_le.mpr q.ge
  exact not_le.mpr t ((show (⌈l⌉₊:ℝ) ≤ ⌊l⌋₊ by exact_mod_cast a).trans (z.trans le))

theorem recover_small (h : Located l u a b) (p : 1 ≤ l) (depth : a*b < 2^n) :
    let r := recover n l u
    Located l u r.1 r.2 ∧ r.1 ≤ a ∧ r.2 ≤ b := by
  induction n generalizing a b l u with
  | zero =>
    have := Nat.mul_pos (h.pos.trans_le (h.num p)) h.pos
    rw [pow_zero] at depth;omega
  | succ n ih =>
    rw [recover]
    split
    · rename_i m
      have z : l ≤ (a:ℝ) := (le_mul_of_one_le_right (by linarith : 0 ≤ l)
        (by exact_mod_cast h.pos : (1:ℝ) ≤ b)).trans h.left
      exact ⟨⟨by simp,by simpa using Nat.le_ceil l,by simpa using m⟩,Nat.ceil_le.mpr z,h.pos⟩
    · rename_i no
      let k := ⌊l⌋₊
      obtain ⟨pos,left,right⟩ := reciprocal p (not_le.mp no) h.order
      obtain ⟨nz,small,t⟩ := h.down left right
      have d : b*(a-k*b) < 2^n := by
        have eq : a-k*b + k*b = a := Nat.sub_add_cancel (by change 0 < a-k*b at nz;omega)
        have u : a-k*b < k*b := small.trans_le (Nat.le_mul_of_pos_left b pos)
        have m := Nat.mul_le_mul_left b (show 2*(a-k*b) ≤ a from by omega)
        rw [pow_succ] at depth
        rw [mul_left_comm,mul_comm b a] at m
        omega
      have low : 1 ≤ 1/(u-k) := (le_div_iff₀ (sub_pos.mpr (left.trans_le h.order))).mpr
        (by change u < (k:ℝ)+1 at right;linarith)
      obtain ⟨m,i,j⟩ := ih t low d
      refine ⟨m.up left h.order,?_,i⟩
      apply le_trans (Nat.add_le_add (Nat.mul_le_mul_left k i) j)
      exact (Nat.add_sub_of_le (show k*b ≤ a from Nat.le_of_lt (Nat.sub_pos_iff_lt.mp nz))).le

end PathTSP.LP
end

-- Bisect
open Finset Matrix
open scoped Classical
noncomputable section
namespace PathTSP.LP
open Ell

variable {I : Type} [Fintype I] [DecidableEq I] {B H n : ℕ}
    {x y z d c : I → ℝ} {r : Row I} {R U T : Finset (Row I)}


variable {l u v : ℝ} {a b k i j : ℕ}

theorem cross_bound (h : Located l u a b) (w : Located l u i j) {D : ℕ}
    (small : u-l < radius (D+D)) (b1 : (b:ℝ) ≤ 2^D) (b2 : (j:ℝ) ≤ 2^D) :
    a*j ≤ i*b := by
  have t := mul_le_mul b1 b2 (Nat.cast_nonneg _) (by positivity)
  have s : (u-l) * b * j < 1 := by
    have p := h.pos
    have q := w.pos
    rw [mul_assoc]
    have n : (0:ℝ) < (b:ℝ) * j := by positivity
    refine (mul_lt_mul_of_pos_right small n).trans_le ?_
    apply (mul_le_mul_of_nonneg_left t (rad_pos _).le).trans_eq
    rw [radius,pow_add];field_simp
  have e : (a:ℝ)*j < i*b + 1 := by
    linarith [mul_le_mul_of_nonneg_right h.right (Nat.cast_nonneg j),
      mul_le_mul_of_nonneg_right w.left (Nat.cast_nonneg b)]
  exact Nat.le_of_lt_succ (by exact_mod_cast e : a*j < i*b+1)

theorem recover_exact (h : Located l u a b) (p : 1 ≤ l) (depth : a*b < 2^n)
    (small : u-l < radius (B+B)) (q : (b:ℝ) ≤ 2^B) :
    let r := recover n l u
    r.1 * b = a * r.2 ∧ 0 < r.2 ∧ r.1 ≤ a ∧ r.2 ≤ b := by
  obtain ⟨m,i,j⟩ := recover_small h p depth
  have b' := (Nat.cast_le.mpr j).trans q
  exact ⟨le_antisymm (cross_bound m h small b' q) (cross_bound h m small q b'),m.pos,i,j⟩

def bisect (check : ℕ → Bool) : ℕ → ℕ → ℕ
  | 0, start => start
  | k+1, start =>
    let mid := start + 2^k
    if check mid then bisect check k start else bisect check k mid

theorem bisect_ok {check : ℕ → Bool} {N : ℕ} (ok : ∀ i ≤ N, check i = true ↔ v ≤ i)
    (range : k + 2^n ≤ N) (left : k ≤ v) (right : v ≤ k + (2:ℝ)^n) :
    let s := bisect check n k
    k ≤ s ∧ (s:ℝ) ≤ v ∧ v ≤ s+1 := by
  induction n generalizing k with
  | zero => simpa [bisect] using And.intro left right
  | succ n ih =>
    rw [pow_succ] at range right
    have e : k + 2^n ≤ N := by omega
    rw [bisect]
    split
    · rename_i h
      exact ih e left (by simpa using (ok _ e).mp h)
    · rename_i h
      have r : (↑(k+2^n : ℕ):ℝ) ≤ v := (lt_of_not_ge (mt (ok _ e).mpr h)).le
      obtain ⟨a,b⟩ := ih (by omega : k+2^n + 2^n ≤ N) r (by push_cast;linarith)
      exact ⟨le_trans (Nat.le_add_right _ _) a,b⟩

def precisionBits (B : ℕ) := B+B+1
def factor (B : ℕ) : ℕ := 2^precisionBits B
def stages (H B : ℕ) := H + precisionBits B
def bound (H B : ℕ) := factor B + (2:ℕ)^stages H B

def findRat (H B : ℕ) (check : ℕ → Bool) : ℕ × ℕ :=
  let m := bisect check (stages H B) (factor B)
  recover (stages H B) (m/(factor B:ℝ)) (((m:ℝ)+1)/factor B)

theorem factor_pos (B : ℕ) : 0 < (factor B:ℝ) := by unfold factor;positivity
theorem width (B : ℕ) : 1 / (factor B:ℝ) < radius (B+B) := by
  simp only [factor,precisionBits,Nat.cast_pow,Nat.cast_ofNat]
  change radius (B+B+1) < _
  rw [rad_succ]
  linarith [rad_pos (B+B)]

theorem findRat_ok {check : ℕ → Bool} (p : 1 ≤ v) (z : v ≤ 2^H) (m : 0 < b)
    (q : (b:ℝ) ≤ 2^B) (e : v*b = a)
    (ok : ∀ i ≤ bound H B, check i = true ↔ v * (factor B:ℝ) ≤ i) :
    let r := findRat H B check
    r.1 * b = a * r.2 ∧ 0 < r.2 ∧ r.1 ≤ a ∧ r.2 ≤ b := by
  have w := factor_pos B
  have b' : (0:ℝ) < b := by positivity
  have t : v * (factor B:ℝ) ≤ (factor B:ℝ) + 2 ^ stages H B := by
    rw [stages,pow_add]
    have k := mul_le_mul_of_nonneg_right z w.le
    simp only [factor,Nat.cast_pow,Nat.cast_ofNat] at k w ⊢
    linarith
  obtain ⟨i,u,j⟩ := bisect_ok (n := stages H B) (k := factor B) ok (le_refl _)
    (le_mul_of_one_le_left w.le p) t
  let k := bisect check (stages H B) (factor B)
  have h : Located (k/(factor B:ℝ)) (((k:ℝ)+1)/factor B) a b := by
    refine ⟨m,?_,?_⟩
    · rw [← e];exact mul_le_mul_of_nonneg_right ((div_le_iff₀ w).mpr u) b'.le
    rw [← e];exact mul_le_mul_of_nonneg_right ((le_div_iff₀ w).mpr j) b'.le
  have dep : a*b < 2^stages H B := by
    have u1 : (a:ℝ)*b ≤ 2^(H+(B+B)) := by
      rw [← e,mul_assoc,pow_add,pow_add]
      exact mul_le_mul z (mul_le_mul q q b'.le (by positivity)) (by positivity) (by positivity)
    have s : H+(B+B) < stages H B := by unfold stages precisionBits;omega
    exact_mod_cast u1.trans_lt (pow_lt_pow_right₀ (by norm_num : (1:ℝ)<2) s)
  apply recover_exact h ((le_div_iff₀ w).mpr (by rw [one_mul];exact_mod_cast i)) dep _ q
  rw [← sub_div,add_sub_cancel_left]
  exact width B

end PathTSP.LP
end

-- AppendRows
open Finset Matrix
open scoped Classical
noncomputable section
namespace PathTSP.LP
open Ell

variable {I : Type} [Fintype I] [DecidableEq I] {B H n : ℕ}
    {x y z d c : I → ℝ} {r : Row I} {R U T : Finset (Row I)}


/-- Program with the mathematical certificate erased. -/
def runCuts (ask : (I → ℝ) → Response I) (C : ℕ) : ℕ → ℕ → Shape I → Bool × ℕ
  | 0, _, _ => (false,0)
  | t+1, k, m =>
    match ask m.center with
    | .yes => (true,1)
    | .no => (false,1)
    | .plane q d =>
      let v := runCuts ask C t (k+1) (move C k m q d)
      (v.1,v.2+1)

theorem runCuts_eq {W : (I → ℝ) → Prop} (s : Separator W B H) (n k : ℕ) (m : Shape I) :
    runCuts s.ask B n k m = loop s n k m := by
  induction n generalizing k m with
  | zero => rfl
  | succ n ih => cases h : s.ask m.center <;> simp only [runCuts,loop,ih,h]

def askFeas (o : Probe R) (B : ℕ) :=
  runCuts (query o B) B (iterations (Fintype.card I) B) 0 (Shape.start I)

theorem ask_ok (o : Probe R) (h : Bounds R B) :
    ((askFeas o B).1 = true ↔ ∃ x, Feas R x) ∧
    (askFeas o B).2 ≤ iterations (Fintype.card I) B := by
  have e : askFeas o B = decision o h := runCuts_eq (sep o h) _ _ _
  rw [e]
  exact feasibility o h

def Probe.add (o : Probe R) (U : Finset (Row I)) : Probe (R ∪ U) where
  localRows x := o.localRows x ∪ U
  sound x k := union_subset_union (o.sound x k) (Subset.refl _)
  detect x k r m p := by
    rcases mem_union.mp m with l|l
    · obtain ⟨j,a,b⟩ := o.detect x k r l p
      exact ⟨j,mem_union_left _ a,b⟩
    exact ⟨r,mem_union_right _ l,le_rfl⟩

omit [Fintype I] [DecidableEq I] in
theorem Bounds.mono (h : Bounds R B) (k : B ≤ H) : Bounds R H := by
  have l := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) k
  exact fun r m => ⟨(h r m).1.trans l,fun i => ((h r m).2 i).trans l⟩

omit [Fintype I] [DecidableEq I] in
theorem Bounds.join (h : Bounds R B) (k : Bounds U B) : Bounds (R ∪ U) B :=
  fun r m => (mem_union.mp m).elim (h r) (k r)

omit [Fintype I] [DecidableEq I] in
theorem Bounds.append (h : Bounds U B) (k : r.small B) : Bounds (insert r U) B := by
  intro j m
  rcases mem_insert.mp m with rfl|a
  · exact k
  exact h _ a

omit [DecidableEq I] in
theorem append_iff : Feas (R ∪ insert r U) x ↔ Feas (R ∪ U) x ∧ r.score x ≤ 0 := by
  simp only [Feas,mem_union,mem_insert]
  constructor
  · rintro ⟨m,h⟩
    exact ⟨⟨m,fun j t => h j (t.imp_right Or.inr)⟩,h _ (Or.inr (Or.inl rfl))⟩
  · rintro ⟨⟨m,h⟩,k⟩
    refine ⟨m,fun j t => ?_⟩
    rcases t with a|rfl|b
    · exact h j (Or.inl a)
    · exact k
    exact h j (Or.inr b)

end PathTSP.LP
end

-- Objective
open Finset Matrix
open scoped Classical
noncomputable section
namespace PathTSP.LP
open Ell

variable {I : Type} [Fintype I] [DecidableEq I] {B H n : ℕ}
    {x y z d c : I → ℝ} {r : Row I} {R U T : Finset (Row I)}


variable {w : I → ℤ} {a b : ℕ}

def coeff (w : I → ℤ) := fun i => (w i : ℝ)
def Fits (w : I → ℤ) (H : ℕ) := ∀ i, |coeff w i| ≤ 2 ^ H
def offset (n H : ℕ) : ℕ := 2^(n+H) + 1
def digits (n H : ℕ) := n+H+2
def value (H : ℕ) (w : I → ℤ) (x : I → ℝ) :=
  coeff w ⬝ᵥ x + offset (Fintype.card I) H

theorem offset_bound (n H : ℕ) : (offset n H:ℝ) ≤ 2^digits n H := by
  simp only [offset,Nat.cast_add,Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat,digits]
  rw [pow_add _ _ 2]
  linarith [one_le_pow₀ (n:=n+H) (by norm_num : (1:ℝ) ≤ 2)]

omit [DecidableEq I] in
theorem value_bound (f : Fits w H) (box : Box x) :
    1 ≤ value H w x ∧ value H w x ≤ 2 ^ digits (Fintype.card I) H := by
  have u : |coeff w ⬝ᵥ x| ≤ (2:ℝ) ^ (Fintype.card I + H) := by
    rw [dotProduct]
    apply (abs_sum_le_sum_abs ..).trans
    refine (sum_le_sum (g := fun _ => (2:ℝ)^H) fun i _ => ?_).trans ?_
    · rw [abs_mul,abs_of_nonneg (box i).1]
      exact (mul_le_of_le_one_right (abs_nonneg _) (box i).2).trans (f i)
    rw [sum_const,nsmul_eq_mul,card_univ,pow_add]
    exact mul_le_mul_of_nonneg_right (power_bound _) (by positivity)
  obtain ⟨l,r⟩ := abs_le.mp u
  simp only [value,offset,Nat.cast_add,Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat,digits]
  rw [pow_add _ _ 2]
  constructor <;> linarith [one_le_pow₀ (n:=Fintype.card I+H) (by norm_num : (1:ℝ) ≤ 2)]

theorem value_grid (q : GridAt B x) (f : Fits w H) (box : Box x) :
    ∃ a b : ℕ, 0 < b ∧ (b:ℝ) ≤ 2^B ∧ value H w x * b = a := by
  obtain ⟨v,⟨d,rfl⟩,l,u,m⟩ := q
  have k : Integral (value H w x * (d:ℝ)) := by
    rw [value,add_mul,dotProduct,sum_mul]
    apply Integral.add
    · apply int_sum
      intro i
      rw [mul_assoc,mul_comm (x i)]
      exact int_mul ⟨w i,rfl⟩ (m i)
    exact int_mul ⟨↑(offset (Fintype.card I) H),by simp⟩ ⟨d,rfl⟩
  obtain ⟨a,h⟩ := k
  have p : 0 ≤ (a:ℝ) := h ▸ mul_nonneg (zero_le_one.trans (value_bound f box).1) (zero_le_one.trans l)
  have dn : (1:ℤ) ≤ d := by exact_mod_cast l
  have an : 0 ≤ a := by exact_mod_cast p
  have e : (d.toNat:ℝ) = d := by exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ d)
  have j : (a.toNat:ℝ) = a := by exact_mod_cast Int.toNat_of_nonneg an
  exact ⟨a.toNat,d.toNat,by omega,by rw [e];exact u,by rw [e,j,h]⟩

def over (H : ℕ) (w : I → ℤ) (a b : ℕ) : Row I :=
  ⟨fun i => b*w i,a - (b:ℤ)*offset (Fintype.card I) H⟩

omit [DecidableEq I] in
theorem over_score (H : ℕ) (w : I → ℤ) (a b : ℕ) (x : I → ℝ) :
    (over H w a b).score x ≤ 0 ↔ value H w x * b ≤ a := by
  have eq : (over H w a b).normal = (b:ℝ) • coeff w := by
    funext i; simp [Row.normal,over,coeff]
  rw [Row.score,eq,smul_dotProduct,smul_eq_mul,value]
  simp only [over,Int.cast_sub,Int.cast_mul,Int.cast_natCast]
  constructor <;> intro h <;> linarith

def extra (n B H : ℕ) := stages (digits n H) B + 2

omit [DecidableEq I] in
theorem over_fits (f : Fits w H)
    (l : (a:ℝ) ≤ 2^(stages (digits (Fintype.card I) H) B + 1))
    (u : (b:ℝ) ≤ 2^precisionBits B) :
    (over H w a b).small (extra (Fintype.card I) B H) := by
  let n := Fintype.card I
  have k := mul_le_mul (offset_bound n H) u (Nat.cast_nonneg _) (by positivity)
  rw [← pow_add] at k
  have m : (b:ℝ) * offset n H ≤ 2^stages (digits n H) B := by rw [mul_comm];exact k
  constructor
  · simp only [over,Int.cast_sub,Int.cast_mul,Int.cast_natCast,extra]
    rw [pow_add _ _ 2,abs_le]
    rw [pow_succ] at l
    unfold n at *
    constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) a,
      mul_nonneg (Nat.cast_nonneg (α:=ℝ) b) (Nat.cast_nonneg (α:=ℝ) (offset (Fintype.card I) H))]
  · intro i
    simp only [over,Row.normal,Int.cast_mul,Int.cast_natCast,abs_mul,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) b)]
    apply (mul_le_mul u (f i) (abs_nonneg _) (by positivity)).trans
    rw [← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by unfold extra stages digits;omega)

end PathTSP.LP
end

-- Pin
open Finset Matrix
open scoped Classical
noncomputable section
namespace PathTSP.LP
open Ell

variable {I : Type} [Fintype I] [DecidableEq I] {B H n : ℕ}
    {x y z d c : I → ℝ} {r : Row I} {R U T : Finset (Row I)}


variable {w : I → ℤ} {a b : ℕ}

def queryBits (n B : ℕ) := B + extra n (vertexBits n B) B
def pinTest (o : Probe R) (B : ℕ) (U : Finset (Row I)) (w : I → ℤ) (i : ℕ) :=
  (askFeas (o.add (insert (over B w i (factor (vertexBits (Fintype.card I) B))) U))
    (queryBits (Fintype.card I) B)).1

def selectRat (o : Probe R) (B : ℕ) (U : Finset (Row I)) (w : I → ℤ) :=
  findRat (digits (Fintype.card I) B) (vertexBits (Fintype.card I) B) (pinTest o B U w)

def pinned (B : ℕ) (U : Finset (Row I)) (w : I → ℤ) (r : ℕ × ℕ) :=
  insert (over B w r.1 r.2) U

structure Stage (R U : Finset (Row I)) (B : ℕ) : Prop where
  original : Bounds R B
  extraRows : Bounds U (queryBits (Fintype.card I) B)
  face : Face R (Feas (R ∪ U))
  existsPoint : ∃ x, Feas (R ∪ U) x

theorem Stage.start (h : Bounds R B) (ex : ∃ x, Feas R x) : Stage R ∅ B :=
  ⟨h,fun r m => (notMem_empty _ m).elim,by simpa using whole R,by simpa using ex⟩

variable (o : Probe R) {v : ℝ}

theorem index_size (n B : ℕ) {i : ℕ} (k : i ≤ bound n B) :
    (i:ℝ) ≤ 2^(stages n B + 1) := by
  have t : precisionBits B ≤ stages n B := Nat.le_add_left ..
  have z : i ≤ (2:ℕ)^(stages n B + 1) := by
    have e := Nat.pow_le_pow_right (by norm_num : 0 < 2) t
    rw [pow_succ];unfold bound factor at k;omega
  exact_mod_cast z

omit [Fintype I] [DecidableEq I] in
theorem Row.small.up {D : ℕ} (h : r.small B) (k : B ≤ D) : r.small D := by
  have l := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) k
  exact ⟨h.1.trans l,fun i => (h.2 i).trans l⟩

theorem pin_test (h : Stage R U B) (f : Fits w B)
    (k : Minimum (Feas (R ∪ U)) (fun y => coeff w ⬝ᵥ y) x) {i : ℕ}
    (z : i ≤ bound (digits (Fintype.card I) B) (vertexBits (Fintype.card I) B)) :
    pinTest o B U w i = true ↔
      value B w x * factor (vertexBits (Fintype.card I) B) ≤ i := by
  let m := vertexBits (Fintype.card I) B
  have sz := over_fits f (index_size _ _ z)
    (by simp [factor] : ((factor m):ℝ) ≤ 2^precisionBits m)
  have e := h.original.mono (Nat.le_add_right B (extra (Fintype.card I) m B))
  have w1 := (e.join (h.extraRows.append
    (show (over B w i (factor m)).small (queryBits (Fintype.card I) B) from
      sz.up (Nat.le_add_left ..))))
  unfold pinTest
  refine Iff.trans (ask_ok _ w1).1 ?_
  constructor
  · rintro ⟨y,j⟩
    obtain ⟨a,b⟩ := append_iff.mp j
    have u := k.le y a
    exact (mul_le_mul_of_nonneg_right (show value B w x ≤ value B w y from add_le_add u le_rfl) (factor_pos m).le).trans
      ((over_score ..).mp b)
  exact fun p => ⟨x,append_iff.mpr ⟨k.valid,(over_score ..).mpr p⟩⟩

def scalar (n B : ℕ) (z : ℕ × ℕ) := (z.1:ℝ)/z.2 - offset n B

theorem pin_value (h : Stage R U B) (f : Fits w B)
    (k : Minimum (Feas (R ∪ U)) (fun y => coeff w ⬝ᵥ y) x) (m : Corner R x) :
    let z := selectRat o B U w
    0 < z.2 ∧ scalar (Fintype.card I) B z = coeff w ⬝ᵥ x ∧
      (over B w z.1 z.2).small (queryBits (Fintype.card I) B) := by
  let n := Fintype.card I
  let D := vertexBits n B
  let z := selectRat o B U w
  obtain ⟨l,r⟩ := value_bound f k.valid.1
  obtain ⟨a,b,bp,bl,e⟩ := value_grid (m.grid h.original) f k.valid.1
  obtain ⟨eq,p,i,j⟩ := findRat_ok l r bp bl e (fun _ t => pin_test o h f k t)
  change z.1*b = a*z.2 at eq
  change 0 < z.2 at p
  have val : (z.1:ℝ)/z.2 = value B w x := by
    have sq : (z.1:ℝ)*b = a*z.2 := by exact_mod_cast eq
    apply (div_eq_iff (by positivity : (z.2:ℝ) ≠ 0)).mpr
    apply mul_right_cancel₀ (by positivity : (b:ℝ) ≠ 0)
    rw [sq,mul_right_comm,e]
  refine ⟨p,?_,?_⟩
  · change scalar n B z = _
    rw [scalar,val,value,add_sub_cancel_right]
  have l1 : (z.1:ℝ) ≤ 2^(stages (digits n B) D+1) := by
    have a1 : (a:ℝ) ≤ 2^(digits n B + D) := by
      rw [← e,pow_add]
      exact mul_le_mul r bl (by positivity) (by positivity)
    exact (Nat.cast_le.mpr i).trans (a1.trans (pow_le_pow_right₀
      (by norm_num) (by unfold stages precisionBits;omega)))
  have l2 : (z.2:ℝ) ≤ 2^precisionBits D := (Nat.cast_le.mpr j).trans
    (bl.trans (pow_le_pow_right₀ (by norm_num) (by change D ≤ precisionBits D;unfold precisionBits;omega)))
  exact (over_fits f l1 l2).up (Nat.le_add_left ..)

theorem pin_face (h : Stage R U B) (f : Fits w B) :
    let z := selectRat o B U w
    let V := pinned B U w z
    Stage R V B ∧ (∀ y, Feas (R ∪ V) y ↔
      Feas (R ∪ U) y ∧ coeff w ⬝ᵥ y = scalar (Fintype.card I) B z) ∧
      ∀ y, Feas (R ∪ U) y → scalar (Fintype.card I) B z ≤ coeff w ⬝ᵥ y := by
  obtain ⟨x,m,k⟩ := h.face.optimal h.existsPoint (coeff w)
  let z := selectRat o B U w
  let V := pinned B U w z
  obtain ⟨p,v,bd⟩ := pin_value o h f m k
  change 0 < z.2 at p
  have e : Feas (R ∪ V) = refineBy (Feas (R ∪ U)) (coeff w) (coeff w ⬝ᵥ x) := by
    funext y
    apply propext
    rw [show V = insert (over B w z.1 z.2) U from rfl,append_iff,over_score,refineBy]
    rw [← le_div_iff₀ (by positivity : (0:ℝ) < z.2),value,← le_sub_iff_add_le]
    change (Feas _ _ ∧ coeff w ⬝ᵥ y ≤ scalar _ _ z) ↔ _
    rw [show scalar (Fintype.card I) B z = _ from v]
    exact ⟨fun t => ⟨t.1,le_antisymm t.2 (m.le y t.1)⟩,fun t => ⟨t.1,t.2.le⟩⟩
  refine ⟨⟨h.original,h.extraRows.append bd,?_,?_⟩,?_,?_⟩
  · rw [e];exact h.face.restrict m
  · rw [e];exact ⟨x,m.valid,rfl⟩
  · intro y;rw [e,refineBy,v]
  · intro y t;rw [v];exact m.le _ t

end PathTSP.LP
end

-- Optimize
open Finset Matrix
open scoped Classical
noncomputable section
namespace PathTSP.LP
open Ell

variable {I : Type} [Fintype I] [DecidableEq I] {B H n : ℕ}
    {x y z d c : I → ℝ} {r : Row I} {R U T : Finset (Row I)}


variable {w : I → ℤ} {a b : ℕ}

def coordinate (i : I) : I → ℤ := Pi.single i 1

omit [Fintype I] in
theorem coordinate_fit (i : I) (B : ℕ) : Fits (coordinate i) B := by
  intro j
  have t : (1:ℝ) ≤ 2^B := one_le_pow₀ (by norm_num)
  by_cases k : j = i <;> simp [coeff,coordinate,k,Pi.single_apply]; linarith

theorem coordinate_dot (i : I) (x : I → ℝ) : coeff (coordinate i) ⬝ᵥ x = x i := hi_dot i x

variable (o : Probe R)

def fill (o : Probe R) (B : ℕ) : List I → Finset (Row I) → I → ℝ
  | [], _ => 0
  | i :: l, U =>
    let w := coordinate i
    let z := selectRat o B U w
    let t := fill o B l (pinned B U w z)
    Function.update t i (scalar (Fintype.card I) B z)

structure Filled (R : Finset (Row I)) (l : List I) (x : I → ℝ) : Prop where
  extendsTo : ∃ z, Feas R z ∧ ∀ i ∈ l, x i = z i
  first : ∃ p : I → ℕ, ∀ i ∈ l, ∀ y, Feas R y →
    (∀ j ∈ l, p j < p i → y j = x j) → x i ≤ y i

theorem fill_ok (h : Stage R U B) (l : List I) (no : l.Nodup) :
    Filled (R ∪ U) l (fill o B l U) := by
  induction l generalizing U with
  | nil =>
    obtain ⟨z,e⟩ := h.existsPoint
    exact ⟨⟨z,e,by simp⟩,fun _ => 0,by simp⟩
  | cons i l ih =>
    obtain ⟨ne,no⟩ := List.nodup_cons.mp no
    let w := coordinate i
    let z := selectRat o B U w
    let v := scalar (Fintype.card I) B z
    let V := pinned B U w z
    let t := fill o B l V
    let f := Function.update t i v
    have eq : fill o B (i::l) U = f := rfl
    have ei : f i = v := Function.update_self ..
    have other (j) (m : j ∈ l) : j ≠ i := fun e => ne (e ▸ m)
    have ef (j) (m : j ∈ l) : f j = t j := Function.update_of_ne (other j m) _ _
    have a : Stage R V B ∧ (∀ y, Feas (R ∪ V) y ↔ Feas (R ∪ U) y ∧ y i = v) ∧
        ∀ y, Feas (R ∪ U) y → v ≤ y i := by
      simpa only [coordinate_dot] using pin_face o h (coordinate_fit i B)
    obtain ⟨⟨y,k,e⟩,p,g⟩ := ih a.1 no
    obtain ⟨m,b⟩ := (a.2.1 y).mp k
    rw [eq]
    let r := fun j => if j = i then 0 else p j + 1
    refine ⟨⟨y,m,?_⟩,r,?_⟩
    · intro j hj
      rcases List.mem_cons.mp hj with rfl|c
      · exact ei.trans b.symm
      exact (ef _ c).trans (e j c)
    intro j hj u hu before
    rcases List.mem_cons.mp hj with q|c
    · rw [q,ei];exact a.2.2 _ hu
    have lt : r i < r j := by simp [r,other _ c]
    have same := (before i (List.mem_cons_self ..) lt).trans ei
    rw [ef _ c]
    apply g j c u ((a.2.1 u).mpr ⟨hu,same⟩)
    intro k hk lkj
    have lt : r k < r j := by simp [r,other _ c,other _ hk,lkj]
    exact (before _ (List.mem_cons_of_mem _ hk) lt).trans (ef _ hk)

def optimize (o : Probe R) (B : ℕ) (w : I → ℤ) :=
  if (askFeas o B).1 then
    let z := selectRat o B ∅ w
    some (fill o B univ.toList (pinned B ∅ w z))
  else none

theorem optimize_ok (h : Bounds R B) (f : Fits w B) :
    Opt.Answer (Feas R) (coeff w) (optimize o B w) := by
  unfold optimize
  split
  · rename_i a
    have ex := (ask_ok o h).1.mp a
    let z := selectRat o B ∅ w
    let V := pinned B ∅ w z
    let v := scalar (Fintype.card I) B z
    let x := fill o B (univ.toList : List I) V
    have p : Stage R V B ∧ (∀ y, Feas (R ∪ V) y ↔ Feas R y ∧ coeff w ⬝ᵥ y = v) ∧
        ∀ y, Feas R y → v ≤ coeff w ⬝ᵥ y := by
      simpa only [union_empty] using pin_face o (Stage.start h ex) f
    obtain ⟨⟨y,m,k⟩,t,j⟩ := fill_ok o p.1 univ.toList (nodup_toList _)
    have e : x = y := funext fun i => k i (by simp)
    have r := (p.2.1 x).mp (e.symm ▸ m)
    change Opt.LexMin (Feas R) (coeff w) x
    refine ⟨⟨r.1,fun u hu => r.2.le.trans (p.2.2 u hu)⟩,t,fun i u hu q before => ?_⟩
    exact j i (by simp) u ((p.2.1 u).mpr ⟨hu,q.trans r.2⟩) fun l _ lt => before l lt
  · rename_i n
    exact mt (ask_ok o h).1.mpr n

end PathTSP.LP
end
