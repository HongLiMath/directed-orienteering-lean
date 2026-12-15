import BoxLP.Connect
import Rounding.Dual
open Finset
open scoped Classical
noncomputable section
namespace Multi
variable {V : Type}
abbrev Copies (V : Type) := Edge V → ℕ
def liftNat (z : Copies V) : Weights V := fun e => (z e:ℝ)
def rational (z : Copies V) : Edge V → ℚ := fun e => (z e:ℚ)
theorem rational_eq (z : Copies V) : PathTSP.Exact.vector (rational z) = liftNat z := by
  funext i
  simp [rational,liftNat,PathTSP.Exact.vector]

end Multi
namespace DirectedOP.MD
open Multi Circle PathTSP.Exact
variable {V : Type} [DecidableEq V] {vs D : List V}

def output (vs : List V) (z : Copies V) :=
  (active vs).toList.flatMap fun e => List.replicate (z e) e

omit [DecidableEq V] in
theorem copies_cost (c : V → V → ℚ) (e : Arc V) (n : ℕ) :
    arcTotal c (List.replicate n e) = (n:ℚ) * c e.1 e.2 := by
  induction n with
  | zero => simp [arcTotal,total]
  | succ n ih =>
    rw [List.replicate_succ]
    change c e.1 e.2 + arcTotal c (List.replicate n e) = _
    rw [ih,Nat.cast_succ]
    ring

theorem output_cost (c : V → V → ℚ) (vs : List V) (z : Copies V) :
    arcTotal c (output vs z) = integral c (writeFlow vs (rational z)) := by
  rw [output,arcTotal,total.flatMap,integral,writeFlow,total.map]
  exact total.congr (fun e _ => copies_cost c e _)

theorem output_cover {z : Copies V} (h : Feasible vs D (writeFlow vs (rational z))) :
    EulerCover vs D (output vs z) := by
  refine ⟨?_,?_,?_⟩
  · intro a m
    obtain ⟨e,t,w⟩ := List.mem_flatMap.mp m
    have i : a = e := (List.mem_replicate.mp w).2
    rw [i]
    simpa [active,allowed] using mem_toList.mp t
  · intro v
    rw [output_cost,output_cost,h.2.1]
  intro S n p d
  have j := h.2.2 S n p d
  rw [← output_cost] at j
  by_contra k
  have e : arcTotal (enters S) (output vs z) = 0 := by
    unfold arcTotal
    rw [← total.zero (output vs z)]
    apply total.congr
    intro a m
    exact if_neg (fun g => k ⟨a,m,g⟩)
  rw [e] at j
  exact (by norm_num : ¬(1:ℚ) ≤ 0) j

variable [Fintype V]

theorem output_spec (J : Instance V) {z : Copies V}
    (h : Adm (active vs) (clients vs D) (liftNat z)) :
    EulerCover vs D (output vs z) ∧
    (arcTotal J.d (output vs z) : ℝ) = Farkas.mix (vector (costs J)) (liftNat z) := by
  rw [← rational_eq] at h ⊢
  refine ⟨output_cover (write_feas h),?_⟩
  rw [output_cost,(write_rep h) J.d]
  rfl

end DirectedOP.MD
