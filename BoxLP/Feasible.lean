import BoxLP.Geometry

/- Adapted from the local PathTSP-Lean project, Lean 4.19. See the provenance index. -/
-- Atoms
open Finset
open scoped Classical
noncomputable section
namespace PathTSP

variable {E : Type} [Fintype E]

def Integral (a : ℝ) := ∃ n : ℤ, a = n
theorem Integral.add {a b} (ha : Integral a) (hb : Integral b) : Integral (a+b) := by
  obtain ⟨n,rfl⟩ := ha
  obtain ⟨m,rfl⟩ := hb
  exact ⟨n+m,by simp⟩
theorem Integral.sub {a b} (ha : Integral a) (hb : Integral b) : Integral (a-b) := by
  obtain ⟨n,rfl⟩ := ha
  obtain ⟨m,rfl⟩ := hb
  exact ⟨n-m,by simp⟩
theorem Integral.endpt {a} (h : Integral a) (z : 0 ≤ a) (o : a ≤ 1) :
    a = 0 ∨ a = 1 := by
  obtain ⟨n,rfl⟩ := h
  have nn : (0:ℤ) ≤ n := by exact_mod_cast z
  have le : n ≤ (1:ℤ) := by exact_mod_cast o
  have e : n = 0 ∨ n = 1 := by omega
  rcases e with rfl|rfl <;> simp
omit [Fintype E] in
theorem integral_sum (S : Finset E) {x : E → ℝ} (h : ∀ e ∈ S, Integral (x e)) :
    Integral (mass x S) := by
  induction S using Finset.induction_on with
  | empty => exact ⟨0,by simp [mass]⟩
  | @insert i S hi ih =>
    rw [mass,sum_insert hi]
    exact (h i (mem_insert_self ..)).add (ih (fun e he => h e (mem_insert_of_mem he)))
end PathTSP
end

-- Segment
open Finset
open scoped Classical
noncomputable section
namespace PathTSP

variable {I : Type} [Fintype I]

def active (u : I → ℝ) := univ.filter fun i => u i = 0

theorem bump {u d : I → ℝ} (hn : ∀ i, 0 ≤ u i)
    (he : ∀ i, u i = 0 → d i = 0) (neg : ∃ i, d i < 0) :
    ∃ t : ℝ, 0 < t ∧ (∀ i, 0 ≤ u i + t * d i) ∧
      (active u).card < (active (fun i => u i + t * d i)).card := by
  let S := univ.filter fun i => d i < 0
  obtain ⟨k,hk⟩ := neg
  have ne : S.Nonempty := ⟨k,mem_filter.mpr ⟨mem_univ _,hk⟩⟩
  obtain ⟨i,hi,hmin⟩ := exists_min_image S (fun j => u j / (-d j)) ne
  have dn := (mem_filter.mp hi).2
  have pos := (hn i).lt_of_ne fun e => dn.ne (he i e.symm)
  let t := u i / (-d i)
  have ht : 0 < t := div_pos pos (neg_pos.mpr dn)
  refine ⟨t,ht,?_,card_lt_card ?_⟩
  · intro j
    rcases lt_or_ge (d j) 0 with e|e
    · have b : t * -d j ≤ u j :=
        (le_div_iff₀ (neg_pos.mpr e)).mp (hmin _ (mem_filter.mpr ⟨mem_univ _,e⟩))
      linarith
    · exact add_nonneg (hn j) (mul_nonneg ht.le e)
  · constructor
    · intro j hj
      have val := (mem_filter.mp hj).2
      exact mem_filter.mpr ⟨mem_univ _,by dsimp; rw [he _ val,val];ring⟩
    · intro h
      have z : t * -d i = u i := div_mul_cancel₀ _ (ne_of_gt (neg_pos.mpr dn))
      have mem : i ∈ active (fun j => u j + t * d j) :=
        mem_filter.mpr ⟨mem_univ _,by dsimp; linarith⟩
      exact pos.ne' (mem_filter.mp (h mem)).2

theorem segment {u d : I → ℝ} (hn : ∀ i, 0 ≤ u i)
    (he : ∀ i, u i = 0 → d i = 0) (neg : ∃ i, d i < 0) (pos : ∃ i, 0 < d i) :
    ∃ l r : ℝ, l < 0 ∧ 0 < r ∧
      (∀ i, 0 ≤ u i + l * d i) ∧ (∀ i, 0 ≤ u i + r * d i) ∧
      (active u).card < (active (fun i => u i + l*d i)).card ∧
      (active u).card < (active (fun i => u i + r*d i)).card := by
  obtain ⟨r,hr,pr,er⟩ := bump hn he neg
  obtain ⟨j,hj⟩ := pos
  obtain ⟨l,hl,pl,el⟩ := bump (d := fun i => -d i) hn
    (fun i h => by dsimp; rw [he i h, neg_zero]) ⟨j,neg_neg_of_pos hj⟩
  refine ⟨-l,r,neg_neg_of_pos hl,hr,?_,pr,?_,er⟩
  · simpa [neg_mul] using pl
  · simpa [neg_mul] using el

theorem between {l r : ℝ} (hl : l < 0) (hr : 0 < r) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ ∀ a d : ℝ, (1-t)*(a+l*d)+t*(a+r*d) = a := by
  have h : 0 < r-l := by linarith
  let t := -l/(r-l)
  have eq : t*(r-l) = -l := div_mul_cancel₀ _ h.ne'
  refine ⟨t,(div_pos (neg_pos.mpr hl) h).le,(div_le_iff₀ h).mpr (by linarith),?_⟩
  intro a d
  linear_combination d * eq

theorem last_face {X : Type} (F : X → I → ℝ) (bad : X → Prop)
    (hex : ∃ x, bad x) :
    ∃ x, bad x ∧ ∀ y, (active (F x)).card < (active (F y)).card → ¬ bad y := by
  let S := univ.filter (fun A : Finset I => ∃ x, bad x ∧ active (F x) = A)
  obtain ⟨x,hx⟩ := hex
  have ne : S.Nonempty := ⟨active (F x),mem_filter.mpr ⟨mem_univ _,x,hx,rfl⟩⟩
  obtain ⟨A,hA,hm⟩ := exists_max_image S Finset.card ne
  obtain ⟨z,hz,eq⟩ := (mem_filter.mp hA).2
  refine ⟨z,hz,fun y gt hy => ?_⟩
  rw [eq] at gt
  exact (not_le_of_gt gt) (hm _ (mem_filter.mpr ⟨mem_univ _,y,hy,rfl⟩))

end PathTSP
end

-- Select
open Finset
open scoped Classical
noncomputable section
namespace PathTSP.Scan
variable {A I : Type} {S : Finset A} {β : Type} [LinearOrder β]

def minima (S : Finset A) (f : A → β) :=
  S.filter fun a => ∀ b ∈ S, f a ≤ f b

theorem minima_ok {a : A} {f : A → β} (k : a ∈ minima S f) :
    a ∈ S ∧ ∀ b ∈ S, f a ≤ f b := mem_filter.mp k

theorem minima_ne (h : S.Nonempty) (f : A → β) : (minima S f).Nonempty := by
  obtain ⟨x,m,k⟩ := exists_min_image S f h
  exact ⟨x,mem_filter.mpr ⟨m,k⟩⟩

def screen (f : A → I → β) : List I → Finset A → Finset A
  | [], S => S
  | i :: l, S => screen f l (minima S fun a => f a i)

theorem screen_ok (f : A → I → β) (l : List I) (h : S.Nonempty) :
    (screen f l S).Nonempty ∧ screen f l S ⊆ S ∧
    ∀ a ∈ screen f l S, ∀ b ∈ screen f l S, ∀ i ∈ l, f a i = f b i := by
  induction l generalizing S with
  | nil => exact ⟨h,Subset.refl _,by simp⟩
  | cons i l ih =>
    obtain ⟨e,sub,k⟩ := ih (minima_ne h (fun a => f a i))
    rw [screen]
    refine ⟨e,sub.trans (filter_subset ..),fun a ma b mb j m => ?_⟩
    rcases List.mem_cons.mp m with rfl|m
    · obtain ⟨u,v⟩ := mem_filter.mp (sub ma)
      obtain ⟨w,y⟩ := mem_filter.mp (sub mb)
      exact le_antisymm (v _ w) (y _ u)
    exact k _ ma _ mb _ m

variable [Fintype I]

def lex (f : A → I → β) (h : S.Nonempty) :=
  let l := (screen f univ.toList S).toList
  have ne : l ≠ [] := by
    have m := (screen_ok f univ.toList h).1
    simpa [l] using m.ne_empty
  l.head ne

theorem lex_in (f : A → I → β) (h : S.Nonempty) :
    lex f h ∈ screen f univ.toList S := by
  rw [← mem_toList]
  exact List.head_mem _

theorem lex_mem (f : A → I → β) (h : S.Nonempty) : lex f h ∈ S :=
  (screen_ok f _ h).2.1 (lex_in f h)

theorem lex_unique {f : A → I → β} (inj : Function.Injective f) (h : S.Nonempty) :
    screen f univ.toList S = {lex f h} := by
  ext a
  rw [mem_singleton]
  exact ⟨fun m => inj (funext fun i => (screen_ok f _ h).2.2 _ m _ (lex_in f h) i (by simp)),
    fun e => e.symm ▸ lex_in f h⟩

def bits (K : Finset I) (i : I) : ℕ := if i ∈ K then 1 else 0

omit [Fintype I] in
theorem bits_inj : Function.Injective (bits (I := I)) := by
  intro s t e
  ext i
  have a := congrFun e i
  by_cases k : i ∈ s <;> by_cases m : i ∈ t <;> simp [bits,k,m] at a ⊢

def pickSet {N : Finset (Finset I)} (h : N.Nonempty) := lex bits h
theorem pickSet_mem {N : Finset (Finset I)} (h : N.Nonempty) : pickSet h ∈ N :=
  lex_mem _ _

def label {S : Finset I} (h : S.Nonempty) : I :=
  let p := Fintype.equivFin I
  p.symm ((S.image p).min' (h.image p))

theorem label_mem {S : Finset I} (h : S.Nonempty) : label h ∈ S := by
  let p := Fintype.equivFin I
  obtain ⟨a,m,e⟩ := mem_image.mp (min'_mem (S.image p) (h.image p))
  unfold label
  dsimp only
  rw [← e,p.symm_apply_apply];exact m

def best {S : Finset I} (h : S.Nonempty) (f : I → β) := label (minima_ne h f)
theorem best_spec {S : Finset I} (h : S.Nonempty) (f : I → β) :
    best h f ∈ S ∧ ∀ b ∈ S, f (best h f) ≤ f b := minima_ok (label_mem (minima_ne h f))

def bestSet {N : Finset (Finset I)} (h : N.Nonempty) (f : Finset I → β) :=
  pickSet (minima_ne h f)
theorem bestSet_spec {N : Finset (Finset I)} (h : N.Nonempty) (f : Finset I → β) :
    bestSet h f ∈ N ∧ ∀ b ∈ N, f (bestSet h f) ≤ f b := minima_ok (pickSet_mem (minima_ne h f))

end PathTSP.Scan
end

-- Poly
open Finset Matrix
open scoped Classical
noncomputable section
namespace PathTSP.LP
open Ell

structure Row (I : Type) where
  a : I → ℤ
  b : ℤ

variable {I : Type} [Fintype I] [DecidableEq I] {B H n : ℕ}
    {x y z d c : I → ℝ} {r : Row I} {R U T : Finset (Row I)}


def Row.normal (r : Row I) : I → ℝ := fun i => r.a i
def Row.score (r : Row I) (x : I → ℝ) := r.normal ⬝ᵥ x - r.b
def Row.small (r : Row I) (B : ℕ) :=
  |(r.b:ℝ)| ≤ 2^B ∧ ∀ i, |r.normal i| ≤ 2^B

def Bounds (R : Finset (Row I)) (B : ℕ) := ∀ r ∈ R, r.small B
def Box (x : I → ℝ) := ∀ i, 0 ≤ x i ∧ x i ≤ 1
def Feas (R : Finset (Row I)) (x : I → ℝ) := Box x ∧ ∀ r ∈ R, r.score x ≤ 0

def hi (i : I) : Row I := ⟨Pi.single i 1,1⟩
def lo (i : I) : Row I := ⟨Pi.single i (-1),0⟩
def allRows (R : Finset (Row I)) := R ∪ univ.image hi ∪ univ.image lo

theorem hi_dot (i : I) (x : I → ℝ) : (hi i).normal ⬝ᵥ x = x i := by
  have e : (hi i).normal = Pi.single i 1 := by
    funext j;by_cases m : j = i <;> simp [Row.normal,hi,Pi.single_apply,m]
  rw [e,single_dotProduct,one_mul]
theorem lo_dot (i : I) (x : I → ℝ) : (lo i).normal ⬝ᵥ x = -x i := by
  have e : (lo i).normal = Pi.single i (-1) := by
    funext j;by_cases m : j = i <;> simp [Row.normal,lo,Pi.single_apply,m]
  rw [e,single_dotProduct,neg_one_mul]

theorem hi_in (R : Finset (Row I)) (i : I) : hi i ∈ allRows R :=
  mem_union_left _ (mem_union_right _ (mem_image_of_mem _ (mem_univ _)))
theorem lo_in (R : Finset (Row I)) (i : I) : lo i ∈ allRows R :=
  mem_union_right _ (mem_image_of_mem _ (mem_univ _))

theorem Bounds.all (h : Bounds R B) : Bounds (allRows R) B := by
  intro r m
  have e : (1:ℝ) ≤ 2^B := one_le_pow₀ (by norm_num)
  simp only [allRows,mem_union,mem_image,mem_univ,true_and] at m
  rcases m with (s|⟨i,rfl⟩)|⟨i,rfl⟩
  · exact h r s
  · refine ⟨by simpa [hi] using e,fun j => ?_⟩
    by_cases m : j = i <;> simp [Row.normal,hi,m]; linarith
  · refine ⟨by simp [lo],fun j => ?_⟩
    by_cases m : j = i <;> simp [Row.normal,lo,m]; linarith

theorem feasible : Feas R x ↔ ∀ r ∈ allRows R, r.score x ≤ 0 := by
  constructor
  · rintro ⟨k,j⟩ r m
    simp only [allRows,mem_union,mem_image,mem_univ,true_and] at m
    rcases m with (s|⟨i,rfl⟩)|⟨i,rfl⟩
    · exact j _ s
    · rw [Row.score,hi_dot];simpa [hi] using sub_nonpos.mpr (k i).2
    · rw [Row.score,lo_dot];simpa [lo] using (k i).1
  · intro h
    refine ⟨fun i => ?_,fun r m => h r (mem_union_left _ (mem_union_left _ m))⟩
    have u := h _ (hi_in R i)
    have l := h _ (lo_in R i)
    rw [Row.score,hi_dot] at u
    rw [Row.score,lo_dot] at l
    simp only [hi,lo,Int.cast_zero,Int.cast_one] at u l
    constructor <;> linarith

theorem compact (R : Finset (Row I)) : IsCompact {x | Feas R x} := by
  have eq : {x | Feas R x} = {x | ∀ r ∈ allRows R, r.score x ≤ 0} := by ext;exact feasible
  have closed : IsClosed {x | Feas R x} := by
    rw [eq]
    simp only [Set.setOf_forall]
    refine isClosed_iInter fun i => isClosed_iInter fun _ => isClosed_le ?_ continuous_const
    unfold Row.score dotProduct
    fun_prop
  exact (isCompact_Icc (a := (0:I → ℝ)) (b := (1:I → ℝ))).of_isClosed_subset closed
    fun _ h => ⟨fun i => (h.1 i).1,fun i => (h.1 i).2⟩

def Corner (R : Finset (Row I)) (x : I → ℝ) :=
  ∀ d, (∀ r ∈ allRows R, r.score x = 0 → r.normal ⬝ᵥ d = 0) → d = 0

structure Face (R : Finset (Row I)) (P : (I → ℝ) → Prop) : Prop where
  sub : ∀ x, P x → Feas R x
  compact : IsCompact {x | P x}
  ends : ∀ x, P x → ∀ d : I → ℝ, ∀ l r : ℝ, l < 0 → 0 < r →
    Feas R (x + l • d) → Feas R (x + r • d) → P (x + l • d) ∧ P (x + r • d)

theorem whole (R : Finset (Row I)) : Face R (Feas R) :=
  ⟨fun _ j => j,compact R,fun _ _ _ _ _ _ _ a b => ⟨a,b⟩⟩

end PathTSP.LP
end

-- Corner
open Finset Matrix
open scoped Classical
noncomputable section
namespace PathTSP.LP
open Ell

variable {I : Type} [Fintype I] [DecidableEq I] {B H n : ℕ}
    {x y z d c : I → ℝ} {r : Row I} {R U T : Finset (Row I)}


variable {P : (I → ℝ) → Prop}

def refineBy (P : (I → ℝ) → Prop) (c : I → ℝ) (v : ℝ) (x : I → ℝ) := P x ∧ c ⬝ᵥ x = v

omit [DecidableEq I] in
theorem Face.restrict (h : Face R P) (q : Minimum P (fun z => c ⬝ᵥ z) x) :
    Face R (refineBy P c (c ⬝ᵥ x)) := by
  refine ⟨fun z m => h.sub z m.1,?_,?_⟩
  · have hc : Continuous (fun z => c ⬝ᵥ z) := by unfold dotProduct;fun_prop
    exact h.compact.inter_right (isClosed_eq hc continuous_const)
  rintro z ⟨p,e⟩ d l r a b j k
  obtain ⟨t,u⟩ := h.ends z p d l r a b j k
  have v := q.le _ t
  have w := q.le _ u
  simp only [dotProduct_add,dotProduct_smul,smul_eq_mul,e] at v w
  have neg : c ⬝ᵥ d ≤ 0 := by
    by_contra! m
    linarith [mul_neg_of_neg_of_pos a m]
  have pos : 0 ≤ c ⬝ᵥ d := by
    by_contra! m
    linarith [mul_neg_of_pos_of_neg b m]
  exact ⟨⟨t,by rw [dotProduct_add,dotProduct_smul,le_antisymm neg pos];simp [e]⟩,
    ⟨u,by rw [dotProduct_add,dotProduct_smul,le_antisymm neg pos];simp [e]⟩⟩

def slackAt (R : Finset (Row I)) (x : I → ℝ) (i : ↥(allRows R)) := -i.val.score x
def derivative (R : Finset (Row I)) (d : I → ℝ) (i : ↥(allRows R)) := -(i.val.normal ⬝ᵥ d)

theorem nonzero_slope (R : Finset (Row I)) (m : d ≠ 0) :
    (∃ i, derivative R d i < 0) ∧ (∃ i, 0 < derivative R d i) := by
  have ex : ∃ i, d i ≠ 0 := by
    by_contra! no;exact m (funext no)
  obtain ⟨i,h⟩ := ex
  let a : ↥(allRows R) := ⟨hi i,hi_in R i⟩
  let b : ↥(allRows R) := ⟨lo i,lo_in R i⟩
  have e : derivative R d a = -d i := by rw [derivative];exact congrArg Neg.neg (hi_dot i d)
  have f : derivative R d b = d i := by simp only [derivative,b,lo_dot,neg_neg]
  rcases lt_or_gt_of_ne h with t|t
  · exact ⟨⟨b,by linarith⟩,⟨a,by linarith⟩⟩
  exact ⟨⟨a,by linarith⟩,⟨b,by linarith⟩⟩

theorem Face.corner (h : Face R P) (ex : ∃ x, P x) : ∃ x, P x ∧ Corner R x := by
  obtain ⟨x,m,last⟩ := last_face (slackAt R) P ex
  refine ⟨x,m,fun d p => ?_⟩
  by_contra n
  have l (i) : 0 ≤ slackAt R x i :=
    neg_nonneg.mpr (feasible.mp (h.sub _ m) _ i.property)
  have k (i) (s : slackAt R x i = 0) : derivative R d i = 0 :=
    neg_eq_zero.mpr (p _ i.property (neg_eq_zero.mp s))
  have eq (t : ℝ) : slackAt R (x + t • d) =
      fun i => slackAt R x i + t * derivative R d i := by
    funext i
    simp only [slackAt,derivative,Row.score,dotProduct_add,dotProduct_smul,smul_eq_mul]
    ring
  have ok (t : ℝ) (w : ∀ i, 0 ≤ slackAt R x i + t * derivative R d i) :
      Feas R (x + t • d) := by
    rw [feasible]
    intro r u
    apply neg_nonneg.mp
    change 0 ≤ slackAt R (x + t • d) ⟨r,u⟩
    rw [eq];exact w _
  obtain ⟨j,o⟩ := nonzero_slope R n
  obtain ⟨a,b,ha,hb,y,z,r,_⟩ := segment l k j o
  rw [← eq] at r
  exact last _ r (h.ends x m d a b ha hb (ok a y) (ok b z)).1

theorem Face.optimal (h : Face R P) (ex : ∃ x, P x) (c : I → ℝ) :
    ∃ x, Minimum P (fun y => c ⬝ᵥ y) x ∧ Corner R x := by
  have hc : Continuous (fun z => c ⬝ᵥ z) := by unfold dotProduct;fun_prop
  obtain ⟨x,hx,k⟩ := h.compact.exists_isMinOn ex hc.continuousOn
  have q : Minimum P (fun z => c ⬝ᵥ z) x := ⟨hx,fun y hy => k hy⟩
  obtain ⟨y,⟨m,v⟩,z⟩ := (h.restrict q).corner ⟨x,hx,rfl⟩
  exact ⟨y,⟨m,fun w u => v.le.trans (q.le w u)⟩,z⟩

end PathTSP.LP
end

-- Cramer
open Finset Matrix
open scoped Classical
noncomputable section
namespace PathTSP.LP
open Ell

variable {I : Type} [Fintype I] [DecidableEq I] {B H n : ℕ}
    {x y z d c : I → ℝ} {r : Row I} {R U T : Finset (Row I)}


def GridAt (B : ℕ) (x : I → ℝ) := ∃ v : ℝ, Integral v ∧ 1 ≤ v ∧ v ≤ 2^B ∧
    ∀ i, Integral (v * x i)

theorem int_mul {a b : ℝ} (h : Integral a) (k : Integral b) : Integral (a*b) := by
  obtain ⟨i,rfl⟩ := h;obtain ⟨j,rfl⟩ := k;exact ⟨i*j,by simp⟩

theorem int_sum {J : Type} [Fintype J] (f : J → ℝ) (h : ∀ i, Integral (f i)) :
    Integral (∑ i, f i) := integral_sum univ (fun j _ => h j)

theorem int_det {M : Matrix I I ℝ} (k : ∀ i j, Integral (M i j)) : Integral M.det := by
  choose z hz using k
  let N : Matrix I I ℤ := Matrix.of z
  refine ⟨N.det,?_⟩
  rw [Int.cast_det]
  congr 1
  ext i j
  exact hz i j

theorem int_nonzero {a : ℝ} (h : Integral a) (n : a ≠ 0) : 1 ≤ |a| := by
  obtain ⟨k,rfl⟩ := h
  have : k ≠ 0 := by exact_mod_cast n
  exact_mod_cast (show (1:ℤ) ≤ |k| from by have := abs_pos.mpr this;omega)

theorem solve_product {M : Matrix I I ℝ} (m : M *ᵥ x = y) (i : I) :
    M.det * x i = (M.updateCol i y).det := by
  rw [← cramer_apply,cramer_eq_adjugate_mulVec,← m,mulVec_mulVec,adjugate_mul,
    act_scale,one_mulVec,Pi.smul_apply,smul_eq_mul]

theorem grid_solution {M : Matrix I I ℝ} (k : ∀ i j, Integral (M i j))
    (u : ∀ i, Integral (y i)) (m : M *ᵥ x = y) (inv : M.det ≠ 0)
    (bd : ∀ i j, |M i j| ≤ 2^B) : GridAt (detBits (Fintype.card I) B) x := by
  have z := int_det k
  refine ⟨|M.det|,?_,int_nonzero z inv,det_bound bd,?_⟩
  · obtain ⟨w,h⟩ := z
    exact ⟨|w|,by rw [h,Int.cast_abs]⟩
  intro i
  have h : Integral (M.det*x i) := by
    rw [solve_product m]
    apply int_det
    intro a b
    rw [updateCol_apply];split
    · exact u _
    · exact k _ _
  rcases le_total 0 M.det with t|t
  · rwa [abs_of_nonneg t]
  rw [abs_of_nonpos t,neg_mul]
  simpa using (show Integral (0:ℝ) from ⟨0,by simp⟩).sub h

def gram (U : Finset (Row I)) : Matrix I I ℝ :=
  Matrix.of fun i j => ∑ r ∈ U, r.normal i * r.normal j

def rhs (U : Finset (Row I)) (i : I) :=
  ∑ r ∈ U, r.normal i * (r.b:ℝ)

omit [DecidableEq I] in
theorem gram_mul (U : Finset (Row I)) (x : I → ℝ) (i : I) :
    (gram U *ᵥ x) i = ∑ r ∈ U, r.normal i * (r.normal ⬝ᵥ x) := by
  simp only [gram,mulVec,dotProduct,of_apply,mul_sum,sum_mul,mul_assoc]
  rw [sum_comm]

theorem gram_form (U : Finset (Row I)) (x : I → ℝ) :
    form (gram U) x = ∑ r ∈ U, (r.normal ⬝ᵥ x)^2 := by
  rw [form,dotProduct]
  simp only [gram_mul,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro r _
  simp only [← mul_assoc,← sum_mul]
  rw [← dotProduct,dotProduct_comm x,sq]

def tightAt (R : Finset (Row I)) (x : I → ℝ) := (allRows R).filter fun r => r.score x = 0

theorem Corner.det (h : Corner R x) : (gram (tightAt R x)).det ≠ 0 := by
  intro n
  obtain ⟨d,ne,z⟩ := exists_mulVec_eq_zero_iff.mpr n
  have e := gram_form (tightAt R x) d
  rw [form,z,dotProduct_zero] at e
  apply ne
  apply h
  intro r m v
  have a : (r.normal ⬝ᵥ d)^2 ≤ 0 := (single_le_sum
    (f := fun j : Row I => (j.normal ⬝ᵥ d)^2) (fun _ _ => sq_nonneg _)
    (show r ∈ tightAt R x from mem_filter.mpr ⟨m,v⟩)).trans_eq e.symm
  nlinarith

theorem tight_mul (R : Finset (Row I)) (x : I → ℝ) :
    gram (tightAt R x) *ᵥ x = rhs (tightAt R x) := by
  funext i
  rw [gram_mul,rhs]
  apply sum_congr rfl
  intro r m
  rw [sub_eq_zero.mp (show r.normal ⬝ᵥ x - (r.b:ℝ) = 0 from (mem_filter.mp m).2)]

end PathTSP.LP
end

-- Denominator
open Finset Matrix
open scoped Classical
noncomputable section
namespace PathTSP.LP
open Ell

variable {I : Type} [Fintype I] [DecidableEq I] {B H n : ℕ}
    {x y z d c : I → ℝ} {r : Row I} {R U T : Finset (Row I)}


def code (B : ℕ) (z : ℤ) (h : |(z:ℝ)| ≤ 2^B) : Fin (2^(B+2)) := by
  have p : (0:ℤ) < 2^B := by positivity
  have t : |z| ≤ (2:ℤ)^B := by exact_mod_cast h
  refine ⟨(z + 2^B).toNat,?_⟩
  obtain ⟨l,u⟩ := abs_le.mp t
  rw [Int.toNat_lt (by omega),Nat.cast_pow,Nat.cast_ofNat,pow_add]
  norm_num;omega

theorem code_inj {a b : ℤ} {h : |(a:ℝ)| ≤ 2^B} {k : |(b:ℝ)| ≤ 2^B}
    (e : code B a h = code B b k) : a = b := by
  have l : |a| ≤ (2:ℤ)^B := by exact_mod_cast h
  have r : |b| ≤ (2:ℤ)^B := by exact_mod_cast k
  have z : (a + 2^B).toNat = (b + 2^B).toNat := by
    have m := congrArg Fin.val e;simpa [code] using m
  have := (abs_le.mp l).1
  have := (abs_le.mp r).1
  omega

def rowBits (n B : ℕ) := (B+2)*(n+1)
def matrixBits (n B : ℕ) := rowBits n B + (B+B)
def vertexBits (n B : ℕ) := detBits n (matrixBits n B)

theorem Bounds.card (h : Bounds R B) : (R.card : ℝ) ≤ 2 ^ rowBits (Fintype.card I) B := by
  let f : ↥R → Option I → Fin (2^(B+2)) := fun r i =>
    match i with
    | none => code B r.val.b (h r.val r.property).1
    | some j => code B (r.val.a j) ((h r.val r.property).2 j)
  have inj : Function.Injective f := by
    intro r s e
    have k : r.val.b = s.val.b := code_inj (congrFun e none)
    have a : r.val.a = s.val.a := funext fun i => code_inj (congrFun e (some i))
    apply Subtype.ext
    exact (by cases r;cases s;rename_i r _ s _;cases r;cases s;simp_all)
  have u := Fintype.card_le_of_injective f inj
  rw [Fintype.card_fun,Fintype.card_option,Fintype.card_fin,Fintype.card_coe,← pow_mul] at u
  unfold rowBits
  exact_mod_cast u

theorem Bounds.gram (h : Bounds R B) (i j : I) :
    |PathTSP.LP.gram R i j| ≤ 2 ^ matrixBits (Fintype.card I) B := by
  rw [PathTSP.LP.gram,of_apply]
  apply (abs_sum_le_sum_abs ..).trans
  refine (sum_le_sum (g := fun _ => (2:ℝ)^B * 2^B) fun r m => ?_).trans ?_
  · rw [abs_mul];exact mul_le_mul ((h _ m).2 i) ((h _ m).2 j) (abs_nonneg _) (by positivity)
  rw [sum_const,nsmul_eq_mul,matrixBits,pow_add,pow_add]
  exact mul_le_mul_of_nonneg_right h.card (by positivity)

theorem sum_int {J : Type} (U : Finset J) {f : J → ℝ} (h : ∀ i ∈ U, Integral (f i)) :
    Integral (∑ i ∈ U, f i) := by
  induction U using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert i U m ih =>
    rw [sum_insert m]
    exact (h i (mem_insert_self ..)).add (ih (fun j k => h j (mem_insert_of_mem k)))

theorem Corner.grid (h : Corner R x) (bd : Bounds R B) :
    GridAt (vertexBits (Fintype.card I) B) x := by
  have sm : Bounds (tightAt R x) B := fun _ k => bd.all _ (mem_filter.mp k).1
  apply grid_solution _ _ (tight_mul R x) h.det sm.gram
  · intro i j
    apply sum_int
    intro r _
    exact int_mul ⟨r.a i,rfl⟩ ⟨r.a j,rfl⟩
  · intro i
    apply sum_int
    intro r _
    exact int_mul ⟨r.a i,rfl⟩ ⟨r.b,rfl⟩

omit [Fintype I] [DecidableEq I] in
theorem GridAt.gap (k : GridAt B x) (i : I) (p : 0 < x i) : radius B ≤ x i := by
  obtain ⟨w,_,l,u,f⟩ := k
  have z : 0 < w * x i := mul_pos (zero_lt_one.trans_le l) p
  have h := int_nonzero (f i) z.ne'
  rw [abs_of_pos z] at h
  rw [radius,div_le_iff₀ (by positivity),mul_comm]
  exact h.trans (mul_le_mul_of_nonneg_right u p.le)

end PathTSP.LP
end

-- Violation
open Finset Matrix
open scoped Classical
noncomputable section
namespace PathTSP.LP
open Ell

variable {I : Type} [Fintype I] [DecidableEq I] {B H n : ℕ}
    {x y z d c : I → ℝ} {r : Row I} {R U T : Finset (Row I)}


def extend (r : Row I) : Row (Option I) :=
  ⟨fun i => match i with | none => -1 | some j => r.a j, r.b⟩

def relaxed (R : Finset (Row I)) := R.image extend

def pack (x : I → ℝ) (t : ℝ) : Option I → ℝ
  | none => t
  | some i => x i

def tail (z : Option I → ℝ) := fun i => z (some i)

theorem extend_val (r : Row I) (z : Option I → ℝ) :
    (extend r).score z = r.score (tail z) - z none := by
  have eq : (univ : Finset (Option I)) = insert none (univ.image some) := by
    ext i;cases i <;> simp
  simp only [Row.score,dotProduct]
  rw [eq,sum_insert (by simp),sum_image (fun _ _ _ _ h => Option.some.inj h)]
  simp [extend,tail,Row.normal]
  ring

theorem relaxed_eq {z : Option I → ℝ} :
    Feas (relaxed R) z ↔ Box z ∧ ∀ r ∈ R, r.score (tail z) ≤ z none := by
  simp [Feas,relaxed,extend_val]

omit [Fintype I] [DecidableEq I] in
theorem Bounds.relax (h : Bounds R B) : Bounds (relaxed R) B := by
  intro i m
  obtain ⟨r,k,rfl⟩ := mem_image.mp m
  refine ⟨(h r k).1,?_⟩
  rintro (_|j)
  · simpa [Row.normal,extend] using (one_le_pow₀ (n:=B) (show (1:ℝ) ≤ 2 by norm_num))
  exact (h r k).2 _

def precision (n B : ℕ) := vertexBits (n+1) B + 1
theorem rad_pos (B : ℕ) : 0 < radius B := by rw [radius];positivity
theorem rad_le (B : ℕ) : radius B ≤ 1 := div_le_self (by norm_num) (one_le_pow₀ (by norm_num))
theorem rad_succ (B : ℕ) : radius (B+1) = radius B / 2 := by
  rw [radius,radius,pow_succ,div_div]
theorem rad_mono {n k : ℕ} (h : n ≤ k) : radius k ≤ radius n :=
  one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) h)

theorem exact_feasible (h : Bounds R B) (box : Box x)
    (close : ∀ r ∈ R, r.score x ≤ radius (precision (Fintype.card I) B)) : ∃ y, Feas R y := by
  let t := radius (precision (Fintype.card I) B)
  have v : Feas (relaxed R) (pack x t) := by
    refine relaxed_eq.mpr ⟨?_,close⟩
    rintro (_|i)
    · exact ⟨(rad_pos _).le,rad_le _⟩
    exact box i
  obtain ⟨y,k,m⟩ := (whole (relaxed R)).optimal ⟨_,v⟩ (Ell.unit none)
  have u : y none ≤ t := by simpa [Ell.unit,single_dotProduct,pack] using k.le _ v
  obtain ⟨p,q⟩ := relaxed_eq.mp k.valid
  have a : y none ≤ 0 := by
    by_contra! j
    have z := (m.grid h.relax).gap none j
    rw [Fintype.card_option] at z
    unfold t precision at u
    rw [rad_succ] at u
    linarith [rad_pos (vertexBits (Fintype.card I+1) B)]
  exact ⟨tail y,fun i => p (some i),fun r s => (q _ s).trans a⟩

end PathTSP.LP
end

-- Clipping
open Finset Matrix
open scoped Classical
noncomputable section
namespace PathTSP.LP
open Ell

variable {I : Type} [Fintype I] [DecidableEq I] {B H n : ℕ}
    {x y z d c : I → ℝ} {r : Row I} {R U T : Finset (Row I)}


def clip (x : I → ℝ) := fun i => min (max (x i) 0) 1
omit [Fintype I] [DecidableEq I] in
theorem clip_box (x : I → ℝ) : Box (clip x) := fun _ =>
  ⟨le_min (le_max_right ..) zero_le_one,min_le_right ..⟩

def border (I : Type) [Fintype I] [DecidableEq I] :=
  (univ.image (hi : I → Row I)) ∪ univ.image lo

def tolerance (n B : ℕ) := precision n B + 1 + (n + B)
def padding (n B : ℕ) := tolerance n B + B

theorem box_dev {t : ℝ} (p : 0 ≤ t) (s : ∀ r ∈ border I, r.score x ≤ t) (i : I) :
    |clip x i - x i| ≤ t := by
  have h := s _ (mem_union_left _ (mem_image_of_mem hi (mem_univ i)))
  have k := s _ (mem_union_right _ (mem_image_of_mem lo (mem_univ i)))
  rw [Row.score,hi_dot] at h
  rw [Row.score,lo_dot] at k
  simp only [hi,lo,Int.cast_one,Int.cast_zero] at h k
  unfold clip
  rcases le_total 0 (x i) with l|l
  · rw [max_eq_left l]
    rcases le_total (x i) 1 with u|u
    · simpa [min_eq_left u]
    rw [min_eq_right u,abs_le]
    constructor <;> linarith
  rw [max_eq_right l,min_eq_left zero_le_one,abs_le]
  constructor <;> linarith

omit [DecidableEq I] in
theorem row_dev {t : ℝ} (k : r.small B) (p : 0 ≤ t) (s : ∀ i, |y i - x i| ≤ t) :
    r.score y - r.score x ≤ 2^(Fintype.card I + B) * t := by
  rw [Row.score,Row.score,sub_sub_sub_cancel_right,← dotProduct_sub]
  apply le_trans (le_abs_self _)
  rw [dotProduct]
  apply (abs_sum_le_sum_abs ..).trans
  refine (sum_le_sum (g := fun _ => (2:ℝ)^B * t) fun i _ => ?_).trans ?_
  · rw [abs_mul]
    exact mul_le_mul (k.2 i) (s i) (abs_nonneg _) (by positivity)
  rw [sum_const,nsmul_eq_mul,card_univ,pow_add,mul_assoc]
  exact mul_le_mul_of_nonneg_right (power_bound _) (by positivity)

theorem clipped_cut (k : r.small B)
    (s : ∀ j ∈ border I, j.score x ≤ radius (tolerance (Fintype.card I) B))
    (v : radius (precision (Fintype.card I) B) < r.score (clip x)) :
    radius (tolerance (Fintype.card I) B) ≤ r.score x := by
  let n := Fintype.card I
  have e : (2:ℝ)^(n+B) * radius (tolerance n B) = radius (precision n B)/2 := by
    rw [tolerance,radius,pow_add _ (precision n B+1) (n+B),← rad_succ,radius]
    field_simp
  have t := row_dev k (rad_pos _).le (box_dev (rad_pos _).le s)
  have z := rad_mono (show precision n B + 1 ≤ tolerance n B from Nat.le_add_right ..)
  rw [rad_succ] at z
  unfold n at *
  linarith

theorem padded (k : r.small B) {t : ℕ} (u : r.score y ≤ 0) (a : Around y (t+B) z) :
    r.normal ⬝ᵥ z ≤ (r.b:ℝ) + radius t := by
  have b (i) : |radius (t+B) * r.normal i| ≤ radius t := by
    rw [abs_mul,abs_of_pos (rad_pos _)]
    apply (mul_le_mul_of_nonneg_left (k.2 i) (rad_pos _).le).trans_eq
    rw [radius,radius,pow_add];field_simp
  unfold Row.score at u
  obtain ⟨i,e|e⟩ := a
  · rw [e,dotProduct_add,dotProduct_smul,smul_eq_mul,Ell.unit,dotProduct_single,mul_one]
    linarith [(abs_le.mp (b i)).2]
  rw [e,dotProduct_sub,dotProduct_smul,smul_eq_mul,Ell.unit,dotProduct_single,mul_one]
  linarith [(abs_le.mp (b i)).1]

theorem normal_bounds (k : r.small B) (ne : r.normal ≠ 0) : sqBounds r.normal B := by
  refine ⟨?_,square_box k.2⟩
  have ex : ∃ i, r.normal i ≠ 0 := by by_contra! n;exact ne (funext n)
  obtain ⟨i,m⟩ := ex
  have p := int_nonzero (show Integral (r.normal i) from ⟨_,rfl⟩) m
  apply le_trans _ (single_le_sum (f := fun j => r.normal j * r.normal j)
    (fun _ _ => mul_self_nonneg _) (mem_univ i))
  dsimp only
  rw [← sq,← sq_abs];nlinarith

def respond (t : ℕ) (r : Row I) : Response I :=
  if r.normal = 0 then .no else .plane r.normal (r.b + radius t)

theorem response_ok {t : ℕ} (k : r.small B) (m : r ∈ allRows R) (v : radius t ≤ r.score x) :
    Correct (Feas R) B (t+B) x (respond t r) := by
  rw [respond]
  split
  · rename_i n
    rintro ⟨y,h⟩
    have z := feasible.mp h _ m
    rw [Row.score,n,zero_dotProduct] at z v
    linarith [rad_pos t]
  · rename_i n
    exact ⟨normal_bounds k n,by unfold Row.score at v;linarith,
      fun y w _ a => padded k (feasible.mp w _ m) a⟩

end PathTSP.LP
end

-- Feasibility
open Finset Matrix
open scoped Classical
noncomputable section
namespace PathTSP.LP
open Ell

variable {I : Type} [Fintype I] [DecidableEq I] {B H n : ℕ}
    {x y z d c : I → ℝ} {r : Row I} {R U T : Finset (Row I)}


/-- A finite local list contains a row at least as violated as each
positive row. It is not necessary to list all constraints. -/
structure Probe (R : Finset (Row I)) where
  localRows : (I → ℝ) → Finset (Row I)
  sound : ∀ x, Box x → localRows x ⊆ R
  detect : ∀ x, Box x → ∀ r ∈ R, 0 < r.score x → ∃ j ∈ localRows x, r.score x ≤ j.score x

def fails (U : Finset (Row I)) (x : I → ℝ) (t : ℕ) :=
  U.filter fun r => radius t < r.score x

omit [DecidableEq I] in
theorem passed {j : ℕ} (h : ¬ (fails U x j).Nonempty) :
    ∀ r ∈ U, r.score x ≤ radius j :=
  fun _ m => le_of_not_gt fun k => h ⟨_,mem_filter.mpr ⟨m,k⟩⟩

variable (o : Probe R)

def signature (r : Row I) : Option I → ℤ
  | none => r.b
  | some i => r.a i

omit [Fintype I] [DecidableEq I] in
theorem signature_inj : Function.Injective (signature (I:=I)) := by
  rintro ⟨a,b⟩ ⟨u,v⟩ k
  have x : a = u := funext fun i => congrFun k (some i)
  have y : b = v := congrFun k none
  rw [x,y]

def selectRow {U : Finset (Row I)} (m : U.Nonempty) := Scan.lex signature m
omit [DecidableEq I] in
theorem selectRow_mem {U : Finset (Row I)} (m : U.Nonempty) : selectRow m ∈ U :=
  Scan.lex_mem _ _

def query (o : Probe R) (B : ℕ) (x : I → ℝ) : Response I :=
  let t := tolerance (Fintype.card I) B
  if h : (fails (border I) x t).Nonempty then respond t (selectRow h)
  else if k : (fails (o.localRows (clip x)) (clip x) (precision (Fintype.card I) B)).Nonempty then
    respond t (selectRow k)
  else .yes

theorem query_ok (h : Bounds R B) (x : I → ℝ) :
    Correct (Feas R) B (padding (Fintype.card I) B) x (query o B x) := by
  dsimp only [query]
  split
  · rename_i e
    obtain ⟨m,k⟩ := mem_filter.mp (selectRow_mem e)
    have a : (selectRow e) ∈ allRows R := by
      rcases mem_union.mp m with l|l
      · exact mem_union_left _ (mem_union_right _ l)
      exact mem_union_right _ l
    exact response_ok (h.all _ a) a k.le
  · rename_i e
    split
    · rename_i p
      obtain ⟨m,k⟩ := mem_filter.mp (selectRow_mem p)
      have a := o.sound _ (clip_box x) m
      exact response_ok (h _ a) (mem_union_left _ (mem_union_left _ a))
        (clipped_cut (h _ a) (passed e) k)
    · rename_i p
      apply exact_feasible h (clip_box x)
      intro r m
      by_cases a : 0 < r.score (clip x)
      · obtain ⟨j,u,v⟩ := o.detect _ (clip_box x) _ m a
        exact v.trans (passed p j u)
      exact (le_of_not_gt a).trans (rad_pos _).le

def sep (h : Bounds R B) : Separator (Feas R) B (padding (Fintype.card I) B) :=
  ⟨query o B,query_ok o h,fun _ w => w.1⟩

def decision (h : Bounds R B) := decideLP (sep o h)
def iterations (n B : ℕ) := Ell.budget n (padding n B) + 1

theorem feasibility (h : Bounds R B) : ((decision o h).1 = true ↔ ∃ x, Feas R x) ∧
    (decision o h).2 ≤ iterations (Fintype.card I) B := engine _

def explicitRows (R : Finset (Row I)) : Probe R :=
  ⟨fun _ => R,fun _ _ => Subset.refl _,fun _ _ r m _ => ⟨r,m,le_rfl⟩⟩

end PathTSP.LP
end
