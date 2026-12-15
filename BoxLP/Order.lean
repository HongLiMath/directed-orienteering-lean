import BoxLP.Runs

/- Order constraints adapted from PathTSP.Translate. -/
open Finset Matrix
open scoped Classical
noncomputable section
namespace PathTSP.LP
open Ell

variable {I : Type} [Fintype I] [DecidableEq I] {B H n : ℕ}
    {x y z d c : I → ℝ} {r : Row I} {R U T : Finset (Row I)}


structure OrderLP (M : Finset (I × I)) (A C : Finset I) (x : I → ℝ) : Prop where
  box : Box x
  pins : ∀ i ∈ A, x i = 1
  zeros : ∀ i ∈ C, x i = 0
  arcs : ∀ z ∈ M, x z.1 ≤ x z.2

def upper (A : Finset I) (j : ℤ) : Row I := ⟨fun i => if i ∈ A then 1 else 0,j⟩
def Row.rev (r : Row I) : Row I := ⟨fun i => -r.a i,-r.b⟩
def lower (A : Finset I) (j : ℤ) := (upper A j).rev
def equality (A : Finset I) (j : ℤ) : Finset (Row I) := {upper A j,lower A j}

omit [DecidableEq I] in
theorem rev_score (r : Row I) (x : I → ℝ) : r.rev.score x = -r.score x := by
  have e : r.rev.normal = -r.normal := by funext i;simp [Row.normal,Row.rev]
  rw [Row.score,e,neg_dotProduct,Row.score]
  simp [Row.rev];ring

theorem up_score (A : Finset I) (j : ℤ) (x : I → ℝ) :
    (upper A j).score x = mass x A - (j:ℝ) := by
  simp [upper,Row.score,dotProduct,mass,Row.normal,ite_mul]
theorem low_score (A : Finset I) (j : ℤ) (x : I → ℝ) :
    (lower A j).score x = (j:ℝ) - mass x A := by
  rw [lower,rev_score,up_score,neg_sub]
theorem eq_score (A : Finset I) (j : ℤ) (x : I → ℝ) :
    (∀ r ∈ equality A j, r.score x ≤ 0) ↔ mass x A = j := by
  simp [equality,up_score,low_score]
  exact le_antisymm_iff.symm

omit [Fintype I] [DecidableEq I] in
theorem Row.small.rev (h : r.small B) : r.rev.small B := by
  simpa [Row.rev,Row.small,Row.normal] using h

omit [Fintype I] in
theorem up_small (A : Finset I) {j : ℤ} (h : |(j:ℝ)| ≤ 2^B) : (upper A j).small B := by
  refine ⟨h,fun i => ?_⟩
  have k : (1:ℝ) ≤ 2^B := one_le_pow₀ (by norm_num)
  by_cases m : i ∈ A <;> simp [Row.normal,upper,m]; linarith

theorem eq_small (A : Finset I) {j : ℤ} (h : |(j:ℝ)| ≤ 2^B) : Bounds (equality A j) B := by
  intro r t
  simp only [equality,mem_insert,mem_singleton] at t
  rcases t with rfl|rfl
  · exact up_small A h
  exact (up_small A h).rev

def arc (z : I × I) : Row I := ⟨fun i => coordinate z.1 i - coordinate z.2 i,0⟩

theorem arc_score (z : I × I) (x : I → ℝ) : (arc z).score x = x z.1 - x z.2 := by
  have e : (arc z).normal = coeff (coordinate z.1) - coeff (coordinate z.2) := by
    funext i;simp [arc,Row.normal,coeff]
  rw [Row.score,e,sub_dotProduct,coordinate_dot,coordinate_dot];simp [arc]

def orderRows (M : Finset (I × I)) (A C : Finset I) :=
  (M.image arc ∪ A.image (fun i => lower {i} 1)) ∪ C.image (fun i => upper {i} 0)

theorem order_bound (M : Finset (I × I)) (A C : Finset I) :
    Bounds (orderRows M A C) 0 := by
  intro r m
  simp only [orderRows,mem_union,mem_image] at m
  rcases m with (⟨z,_,rfl⟩|⟨i,_,rfl⟩)|⟨i,_,rfl⟩
  · refine ⟨by simp [arc],fun i => ?_⟩
    by_cases a : i = z.1 <;> by_cases b : i = z.2 <;>
      norm_num [Row.normal,arc,coordinate,Pi.single_apply,a,b] <;> simp_all
  · exact (up_small _ (by norm_num : |((1:ℤ):ℝ)| ≤ 2^0)).rev
  exact up_small _ (by simp)

theorem order_eq (M : Finset (I × I)) (A C : Finset I) :
    Feas (orderRows M A C) = OrderLP M A C := by
  funext x
  apply propext
  simp only [Feas,orderRows,forall_mem_union,forall_mem_image,arc_score,
    low_score,up_score,Int.cast_one,Int.cast_zero,sub_nonpos]
  simp only [mass,sum_singleton]
  constructor
  · rintro ⟨b,⟨j,l⟩,r⟩
    exact ⟨b,fun i m => le_antisymm (b i).2 (l m),fun i m => le_antisymm (r m) (b i).1,j⟩
  intro k
  exact ⟨k.box,⟨k.arcs,fun i m => (k.pins i m).ge⟩,fun i m => (k.zeros i m).le⟩


variable {M : Finset (I × I)} {A C : Finset I}

omit [Fintype I] [DecidableEq I] in
theorem OrderLP.squares (h : OrderLP M A C x) :
    OrderLP M A C (fun i => x i ^ 2) ∧ OrderLP M A C (fun i => 2*x i - x i ^ 2) := by
  refine ⟨⟨fun i => ⟨sq_nonneg _,?_⟩,?_,?_,?_⟩,⟨fun i => ?_,?_,?_,?_⟩⟩
  · obtain ⟨p,m⟩ := h.box i
    nlinarith
  · intro i hi
    simp [h.pins i hi]
  · intro i hi
    simp [h.zeros i hi]
  · intro z m
    exact pow_le_pow_left₀ (h.box z.1).1 (h.arcs z m) _
  · obtain ⟨p,m⟩ := h.box i
    constructor <;> nlinarith [sq_nonneg (1-x i)]
  · intro i hi
    norm_num [h.pins i hi]
  · intro i hi
    simp [h.zeros i hi]
  intro z m
  have b : 0 ≤ 2-x z.1-x z.2 := by linarith [(h.box z.1).2,(h.box z.2).2]
  nlinarith [mul_nonneg (sub_nonneg.mpr (h.arcs z m)) b]

/-- Squaring and its complementary map are isotone. Their average is
the identity, so a lexicographic optimum must be fixed by squaring. -/
theorem order_integral (h : Opt.LexMin (OrderLP M A C) c x) :
    ∀ i, x i = 0 ∨ x i = 1 := by
  let y := fun i => x i ^ 2
  let w := fun i => 2*x i - x i ^ 2
  obtain ⟨a,b⟩ := h.minimum.valid.squares
  have t : cost c y + cost c w = 2 * cost c x := by
    rw [cost,cost,cost,← sum_add_distrib,mul_sum]
    apply sum_congr rfl
    intro i _
    dsimp [y,w]
    ring
  have ey : cost c y = cost c x := by
    have k : cost c x ≤ cost c w := h.minimum.le _ b
    have e : cost c x ≤ cost c y := h.minimum.le _ a
    linarith
  obtain ⟨p,m⟩ := h.first
  have fx (n : ℕ) : ∀ i, p i = n → y i = x i := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro i hi
      refine le_antisymm ?_ (m i y a ey (fun j hj => ih _ (hj.trans_eq hi) j rfl))
      have g := h.minimum.valid.box i
      dsimp [y]
      nlinarith [g.1,g.2]
  intro i
  have k : x i * (x i - 1) = 0 := by
    have v : x i ^ 2 = x i := fx _ i rfl
    nlinarith
  exact (mul_eq_zero.mp k).imp_right sub_eq_zero.mp

def orderLimit (n : ℕ) := n*n+n+n
theorem poly_orderLimit : Poly orderLimit :=
  .add (.add (.mul .id .id) .id) .id

omit [DecidableEq I] in
theorem image_bound {J : Type} [DecidableEq J] (S : Finset I) (f : I → J) :
    (S.image f).card ≤ Fintype.card I := card_image_le.trans (card_le_univ S)

theorem order_count (M : Finset (I × I)) (A C : Finset I) :
    (orderRows M A C).card ≤ orderLimit (Fintype.card I) := by
  have z := image_bound M arc
  rw [Fintype.card_prod] at z
  exact (card_union_le ..).trans (Nat.add_le_add
    ((card_union_le ..).trans (Nat.add_le_add z (image_bound ..))) (image_bound ..))

end PathTSP.LP
