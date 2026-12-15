import Rounding.Charges
open Finset
open scoped Classical
noncomputable section
namespace Multi
open PathTSP.Exact Farkas
variable {X V I : Type} [Fintype X] [DecidableEq X] [Fintype V] [DecidableEq V]
  {z : Copies X}

def rate (z : Copies X) (c : X → X → ℚ) :=
  load z (vector fun e => c e.1 e.2)

theorem rate_gate (z : Copies X) (S : Finset X) : rate z (gate S) = hits z S := by
  rw [hits,← cap_eq]
  simp [rate,load,mix,vector,gate,entry,cross,apply_ite Rat.cast]

theorem rate_out (c : circ (liftNat z)) (S : Finset X) :
    rate z (fun a b => gate S b a) = hits z S := by
  have e : (fun a b => gate S b a) = gate (univ \ S) := by
    funext a b
    simp [gate,and_comm]
  rw [e,rate_gate,hits_complement c]

omit [DecidableEq X] in
theorem rate_add (z : Copies X) (c d : X → X → ℚ) :
    rate z (fun a b => c a b + d a b) = rate z c + rate z d := by
  simp [rate,load,mix,vector,add_mul,sum_add_distrib]

omit [DecidableEq X] in
theorem rate_factor (z : Copies X) (w : ℚ) (c : X → X → ℚ) :
    rate z (fun a b => w * c a b) = (w:ℝ) * rate z c := by
  simp [rate,load,mix,vector,mul_assoc,mul_sum]

omit [DecidableEq X] in
theorem rate_sum (z : Copies X) (F : Finset I) (w : I → ℚ) (g : I → X → X → ℚ) :
    rate z (fun a b => ∑ i ∈ F, w i * g i a b) =
      ∑ i ∈ F, (w i:ℝ) * rate z (g i) := by
  simp only [rate,load,mix,vector,Rat.cast_sum,Rat.cast_mul,sum_mul,mul_sum,mul_assoc]
  rw [sum_comm]

namespace Site
variable (P : Site V) [P.Valid]

theorem boundary_spent (r : Copies P.Tile) :
    (P.boundary:ℝ) * hits r P.live =
      ∑ S ∈ P.border, (P.price S:ℝ) * hits r (P.port S) := by
  by_cases h : P.W ∈ P.L <;> simp [boundary,border,price,h,live]

theorem bill_cost {r : Copies P.Tile} (c : circ (liftNat r)) :
    load r (vector (DirectedOP.MD.costs P.metric)) = P.small.spent r := by
  change rate r P.bill = ∑ S ∈ P.visible, (P.price S:ℝ) * hits r (P.port S)
  rw [show rate r P.bill =
      rate r (fun a b => P.entryFee a b + P.exitFee a b) + rate r P.outerFee from
      rate_add r _ _,rate_add]
  have j : rate r P.entryFee = ∑ S ∈ P.main, (P.y S:ℝ) * hits r (P.port S) := by
    rw [show rate r P.entryFee = _ from rate_sum r P.main P.y (fun S => gate (P.port S))]
    simp_rw [rate_gate]
  have k : rate r P.exitFee = ∑ S ∈ P.K, (P.D S:ℝ) * hits r (P.port S) := by
    rw [show rate r P.exitFee = _ from
      rate_sum r P.K P.D (fun S a b => gate (P.port S) b a)]
    simp_rw [rate_out c]
  have o : rate r P.outerFee = (P.boundary:ℝ) * hits r P.live := by
    rw [show rate r P.outerFee = _ from rate_factor r P.boundary (gate P.live),rate_gate]
  rw [j,k,o,P.boundary_spent,visible,sum_union P.apart,main,sum_union P.independent,
    sum_union P.independent,add_assoc _ (∑ S ∈ P.K, (P.y S:ℝ) * hits r (P.port S))
    (∑ S ∈ P.K, (P.D S:ℝ) * hits r (P.port S))]
  congr 1
  apply congrArg₂ (· + ·)
  · apply sum_congr rfl
    intro S m; rw [P.price_M m]
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro S m;rw [P.price_K m,Rat.cast_add,add_mul]

end Site
end Multi
