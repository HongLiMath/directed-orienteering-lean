import Rounding.Joined
import Rounding.Lift
import Rounding.Ledger
open Finset
open scoped Classical
noncomputable section
namespace Multi.Site
open Frame PathTSP.Exact
variable {V : Type} [Fintype V] [DecidableEq V] (P : Site V) [P.Valid]
  {z : Copies V} {r : Copies P.Tile} {f : Finset V → Copies V} {alg : Vertebrate}

structure Certified (z : Copies V) : Prop where
  net : Network P.q P.W z
  reach : P.Reaches z
  join : P.W ∈ P.L → Joins P.W z
  bound : fare P.y z + 9 * (P.boundary:ℝ) ≤ 15 * (mass P.y P.F:ℝ)

def assemble (alg : Vertebrate) (f : Finset V → Copies V) : Copies V :=
  P.lift (alg P.small) + (∑ S ∈ P.K, f S) + P.back

theorem assemble_ok (a : VertebrateCorrect alg)
    (b : ∀ S ∈ P.K, (node P.U P.q P.L P.y S).Certified (f S)) :
    P.Certified (P.assemble alg f) := by
  obtain ⟨u,k,m⟩ := P.lift_spec (a _ P.small_sound)
  have g (S) (s : S ∈ P.K) : Network P.q P.W (f S) :=
    (b S s).net.larger (P.inside s).2.1
  have n := u.add (Network.sum g)
  have d (S) (s : S ∈ P.K) : Joins S (f S) := (b S s).join (P.inside s).1
  have h := P.glue_cuts (f:=f) m d
  obtain ⟨j,i,w,_⟩ := P.back_info
  refine ⟨n.add ⟨j,i⟩,?_,fun o => P.add_tour n h (w o),?_⟩
  · intro S s e x
    rw [assemble,hits_add]
    exact (h S s e x).trans (le_add_of_nonneg_right (hits_nn ..))
  rw [assemble,fare_add,fare_add,fare_sum]
  apply P.limit k
  intro S s
  have t := (b S s).bound
  have o : (node P.U P.q P.L P.y S).boundary = P.D S := by
    simp only [boundary,node,if_pos (P.inside s).1];rfl
  rw [o] at t
  exact le_sub_iff_add_le.mpr t

def solve (alg : Vertebrate) : ℕ → Site V → Copies V
  | 0,_ => 0
  | n+1,Q => Q.assemble alg fun T => solve alg n (node Q.U Q.q Q.L Q.y T)

theorem solve_spec (a : VertebrateCorrect alg) {k : ℕ} (h : P.W.card < k) :
    P.Certified (solve alg k P) := by
  induction k generalizing P with
  | zero => omega
  | succ k ih =>
    rw [solve]
    apply P.assemble_ok a
    intro S m
    have t := P.inside m
    haveI := node_valid P.lm t.1
    exact ih (node P.U P.q P.L P.y S) (lt_of_lt_of_le (card_lt_card t.2)
      (Nat.le_of_lt_succ h))

end Multi.Site
