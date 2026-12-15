import BoxLP.Cap
import Rounding.Cone

open Finset
open scoped Classical
noncomputable section
namespace Multi
open Farkas
variable {V : Type} [Fintype V] [DecidableEq V]

def clientSide (U S : Finset V) := S.Nonempty ∧ S ⊆ U
def tight (U : Finset V) (x : Weights V) (S : Finset V) :=
  clientSide U S ∧ cap x S = 1

structure Optimal (A : Finset (Edge V)) (U : Finset V) (w x : Weights V) : Prop where
  feas : Adm A U x
  opt : ∀ y, Adm A U y → mix w x ≤ mix w y

def Tangent (U : Finset V) (x d : Weights V) :=
  (∀ e, x e = 0 → d e = 0) ∧ circ d ∧ ∀ S, tight U x S → 0 ≤ cap d S

variable {A : Finset (Edge V)} {U : Finset V} {w x d : Weights V}

def slack (U : Finset V) (x : Weights V) : Edge V ⊕ Finset V → ℝ
  | .inl e => x e
  | .inr S => if clientSide U S then cap x S - 1 else 0

def changeBy (U : Finset V) (d : Weights V) : Edge V ⊕ Finset V → ℝ
  | .inl e => d e
  | .inr S => if clientSide U S then cap d S else 0

theorem perturb (h : Adm A U x) (t : Tangent U x d) :
    ∃ a : ℝ, 0 < a ∧ Adm A U (fun e => x e + a*d e) := by
  have p (i) : 0 ≤ slack U x i := by
    rcases i with e|S
    · exact h.1 _
    rw [slack]
    split
    · rename_i m
      exact sub_nonneg.mpr (h.2.2.2 _ m.1 m.2)
    exact le_rfl
  have q (i) (k : slack U x i = 0) : 0 ≤ changeBy U d i := by
    rcases i with e|S
    · exact (t.1 e k).ge
    by_cases g : clientSide U S
    · rw [slack,if_pos g] at k
      rw [changeBy,if_pos g]
      exact t.2.2 S ⟨g,sub_eq_zero.mp k⟩
    simp [changeBy,g]
  obtain ⟨a,b,j⟩ := Farkas.radius _ _ p q
  refine ⟨a,b,fun e => j (.inl e),?_,?_,?_⟩
  · intro e n
    simp [h.2.1 _ n,t.1 e (h.2.1 _ n)]
  · intro v
    have z : divg (fun e => x e + a*d e) v = divg x v + a * divg d v := by
      simp only [divg,mul_add,sum_add_distrib,mul_sum]
      congr 1
      apply sum_congr rfl
      intro e _
      ring
    rw [z,h.2.2.1,t.2.1]
    simp
  intro S ne sub
  have z := j (.inr S)
  have g : clientSide U S := ⟨ne,sub⟩
  rw [slack,if_pos g,changeBy,if_pos g] at z
  simp only [cap,sum_add_distrib,← mul_sum]
  unfold cap at z
  linarith

theorem Optimal.direction (h : Optimal A U w x) (t : Tangent U x d) : 0 ≤ mix w d := by
  obtain ⟨a,b,z⟩ := perturb h.feas t
  have p := h.opt _ z
  have e : mix w (fun i => x i + a*d i) = mix w x + a * mix w d := by
    simp only [mix,mul_add,sum_add_distrib,mul_sum]
    congr 1
    apply sum_congr rfl
    intro i _
    ring
  rw [e] at p
  by_contra! n
  linarith [mul_neg_of_pos_of_neg b n]

end Multi
