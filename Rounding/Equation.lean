import BoxLP.Order
import BoxLP.Solver

/-! Encoding sparse systems of equalities with small integer normals. -/
open Finset
open scoped Classical
noncomputable section
namespace Multi.EqLP
open PathTSP LP Exact
variable {I J : Type} [Fintype I] [Fintype J]

def row (a : I → ℤ) (b : ℚ) : LP.Row I :=
  ⟨fun i => (b.den:ℤ) * a i,b.num⟩

def eval (a : I → ℤ) (x : I → ℝ) : ℝ := ∑ i, (a i:ℝ)*x i

theorem row_eq (a : I → ℤ) (b : ℚ) (x : I → ℝ) :
    (row a b).score x = (b.den:ℝ)*eval a x - b.num := by
  simp only [LP.Row.score,LP.Row.normal,row,dotProduct,Int.cast_mul,
    Int.cast_natCast,eval,mul_sum,mul_assoc]

theorem row_zero (a : I → ℤ) (b : ℚ) (x : I → ℝ) :
    (row a b).score x = 0 ↔ eval a x = (b:ℝ) := by
  have n : (b.den:ℝ) ≠ 0 := by exact_mod_cast b.den_ne_zero
  rw [row_eq,sub_eq_zero,Rat.cast_def,eq_div_iff n,mul_comm]

def rows (L : Finset J) (a : J → I → ℤ) (b : J → ℚ) :=
  L.image (fun j => row (a j) (b j)) ∪ L.image (fun j => (row (a j) (b j)).rev)

omit [Fintype I] [Fintype J] in
theorem cardinal (L : Finset J) (a : J → I → ℤ) (b : J → ℚ) :
    (rows L a b).card ≤ L.card + L.card :=
  (card_union_le ..).trans (Nat.add_le_add card_image_le card_image_le)

omit [Fintype J] in
theorem feasible {L : Finset J} {a : J → I → ℤ} {b : J → ℚ} {x : I → ℝ} :
    Feas (rows L a b) x ↔ Box x ∧ ∀ j ∈ L, eval (a j) x = b j := by
  simp only [Feas,rows,forall_mem_union,forall_mem_image,rev_score,neg_nonpos]
  constructor
  · rintro ⟨p,q,t⟩
    exact ⟨p,fun j h => (row_zero ..).mp (le_antisymm (q h) (t h))⟩
  rintro ⟨p,t⟩
  exact ⟨p,fun j h => ((row_zero ..).mpr (t j h)).le,
    fun j h => ((row_zero ..).mpr (t j h)).ge⟩

omit [Fintype I] in
theorem small {a : I → ℤ} (b : ℚ) (p : ∀ i, |(a i:ℝ)| ≤ 1) :
    (row a b).small (bits b) := by
  obtain ⟨_,u,v⟩ := (fracBits b).frac
  rw [stored_cast] at u v
  refine ⟨v,fun i => ?_⟩
  simp only [row,LP.Row.normal,Int.cast_mul,Int.cast_natCast,abs_mul,
    abs_of_nonneg (show (0:ℝ) ≤ b.den from Nat.cast_nonneg _)]
  exact (mul_le_of_le_one_right (Nat.cast_nonneg _) (p i)).trans u

theorem bound (L : Finset J) (a : J → I → ℤ) (b : J → ℚ)
    (p : ∀ j i, |(a j i:ℝ)| ≤ 1) :
    Bounds (rows L a b) (width b) := by
  have q (j) : (row (a j) (b j)).small (width b) :=
    (small (b j) (p j)).up (le_sup (f:=fun j => bits (b j)) (mem_univ j))
  intro r m
  rcases mem_union.mp m with h|h
  · obtain ⟨j,_,rfl⟩ := mem_image.mp h
    exact q j
  obtain ⟨j,_,rfl⟩ := mem_image.mp h
  exact (q j).rev

end Multi.EqLP
