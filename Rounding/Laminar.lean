import Rounding.PriceLP
import Rounding.Readout

open Finset
open scoped Classical
noncomputable section
namespace Multi
open PathTSP.Exact Farkas

variable {V : Type} [Fintype V] [DecidableEq V]
  {U : Finset V} {q c : Edge V → ℚ} {y : Finset V → ℚ} {L : Finset (Finset V)}
  {A : Finset (Edge V)} {z : Copies V}

structure Laminar (U : Finset V) (q : Edge V → ℚ) (L : Finset (Finset V))
    (y : Finset V → ℚ) : Prop where
  feasible : Adm univ U (vector q)
  nn : ∀ S, 0 ≤ y S
  lists : ∀ S, S ∈ L ↔ 0 < y S
  active : ∀ S ∈ L, tight U (vector q) S
  strong : ∀ S ∈ L, Strong (vector q) S
  nested : ∀ S ∈ L, ∀ T ∈ L, (S ∩ T).Nonempty → S ⊆ T ∨ T ⊆ S

structure LaminarAnswer (U : Finset V) (q : Edge V → ℚ) (y : Finset V → ℚ)
    (z : Copies V) : Prop where
  support : Supported (vector q) (liftNat z)
  feasible : Adm univ U (liftNat z)
  cost : mix (toll (vector y)) (liftNat z) ≤ 15 * ∑ S, vector y S

def paying (U : Finset V) (c q : Edge V → ℚ) : Finset (Finset V) :=
  (enumerate U q).filter fun S => 0 < Coordinates.prices U c q S

theorem prepared (p : ∀ e, 0 ≤ vector c e)
    (h : Optimal A U (vector c) (vector q)) :
    Laminar U q (paying U c q) (Coordinates.prices U c q) := by
  let y := Coordinates.prices U c q
  have k := Coordinates.prices_ok p h
  have v (S) : 0 < y S ↔ 0 < vector y S := by
    rw [vector]
    exact_mod_cast Iff.rfl
  have i (S) : S ∈ paying U c q ↔ 0 < y S := by
    rw [paying,mem_filter,enumerate_ok h.feas]
    exact ⟨And.right,fun z => ⟨k.1.active S ((v S).mp z),z⟩⟩
  have l (S) (m : S ∈ paying U c q) := (v S).mp ((i S).mp m)
  refine ⟨⟨h.feas.1,fun e g => False.elim (g (mem_univ e)),h.feas.2.2⟩,?_,i,
    fun S m => k.1.active S (l S m),fun S m => k.strong h.feas (l S m),
    fun S m T n => k.laminar h.feas (l S m) (l T n)⟩
  intro S
  have r : 0 ≤ (y S:ℝ) := k.1.nn S
  change 0 ≤ y S
  exact_mod_cast r

theorem read_price (g : Price U (vector c) (vector q) (vector y))
    (h : Adm A U (vector q)) (a : LaminarAnswer U q y z) :
    Adm A U (liftNat z) ∧ mix (vector c) (liftNat z) ≤ 15 * mix (vector c) (vector q) := by
  refine ⟨⟨a.feasible.1,?_,a.feasible.2.2⟩,?_⟩
  · intro e n
    by_contra o
    exact (a.support _ o).ne' (h.2.1 _ n)
  have t : mix (vector c) (liftNat z) = mix (toll (vector y)) (liftNat z) := by
    have j : Price U (toll (vector y)) (vector q) (vector y) :=
      ⟨g.nn,g.active,0,fun e _ => by simp [diff]⟩
    exact (price_identity g a.support a.feasible.2.2.1).trans
      (price_identity j a.support a.feasible.2.2.1).symm
  rw [t,price_total g h]
  exact a.cost

abbrev LamAlg (V : Type) := ∀ [Fintype V], Finset V → (Edge V → ℚ) →
  Finset (Finset V) → (Finset V → ℚ) → Copies V

def LamCorrect (alg : LamAlg V) :=
  ∀ [Fintype V] (U : Finset V) (q : Edge V → ℚ) (L : Finset (Finset V)) (y : Finset V → ℚ),
    Laminar U q L y → LaminarAnswer U q y (alg U q L y)

def compose (alg : LamAlg V) (A : Finset (Edge V)) (U : Finset V) (c : Edge V → ℚ) :=
  let q := dense A U c
  let y := Coordinates.prices U c q
  alg U q (paying U c q) y

theorem compose_spec {alg : LamAlg V} (a : LamCorrect alg) (p : ∀ e, 0 ≤ c e)
    {r : Weights V} (h : Adm A U r) :
    let z := compose alg A U c
    Adm A U (liftNat z) ∧ mix (vector c) (liftNat z) ≤ 15 * mix (vector c) r := by
  let q := dense A U c
  have k := dense_spec p ⟨_,h⟩
  have o : Optimal A U (vector c) (vector q) := ⟨k.1,k.2⟩
  have t : ∀ e, 0 ≤ vector c e := by intro e;rw [vector];exact_mod_cast p e
  have g := read_price (Coordinates.prices_ok t o).1 o.feas (a _ _ _ _ (prepared t o))
  exact ⟨g.1,g.2.trans (mul_le_mul_of_nonneg_left (o.opt r h) (by norm_num))⟩

end Multi
