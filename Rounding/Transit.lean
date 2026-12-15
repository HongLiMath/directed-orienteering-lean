import Rounding.Credit
import Rounding.Meter
/-! A single quotient transition, with an original vertex as state. -/
open Finset
open scoped Classical
noncomputable section
namespace Multi.Site
open Frame PathTSP.Exact
variable {V : Type} [Fintype V] [DecidableEq V] (P : Site V) [P.Valid]
  {v w t : V} {S : Finset V} {a b : P.Tile}

def repair (v w : V) := if v = w then (0 : Copies V) else Nice.walk P.q P.L v w

theorem repair_spec (i : v ∈ P.W) (e : P.proj w = P.proj v) (h : P.proj v ≠ b) :
    Link P.q P.W v w (P.repair v w) ∧
    fare P.y (P.repair v w) + P.credit v ≤ (P.exitFee (P.proj v) b:ℝ) := by
  have m : w ∈ P.cell v := P.tile_iff.mpr e
  by_cases k : P.cell v ∈ P.K
  · let S := P.cell v
    have g := P.member v
    have p := P.inside k
    have x : P.D S ≤ P.exitFee (P.proj v) b := by
      unfold exitFee
      have n : b ∉ P.port S := by rw [P.tile_kid k g];simpa using Ne.symm h
      have a : P.proj v ∈ P.port S := mem_image_of_mem _ g
      have f := single_le_sum (f:=fun T => P.D T * gate (P.port T) b (P.proj v))
        (fun T _ => mul_nonneg (P.Dnn T) (gate_nn ..)) k
      exact le_trans (by change P.D S ≤ P.D S * gate (P.port S) b (P.proj v); simp [gate,n,a]) f
    unfold repair
    split
    · rename_i u
      subst w
      refine ⟨Link.idle ..,?_⟩
      have j := Nice.walk_cost P.lm p.1 g g
      have r : 0 ≤ fare P.y (Nice.walk P.q P.L v v) := by
        rw [fare_eq P.lm]
        exact sum_nonneg fun T _ => mul_nonneg (by exact_mod_cast P.lm.nn T) (hits_nn ..)
      rw [fare_zero,zero_add,P.below k g]
      exact ((le_add_of_nonneg_left r).trans j).trans (by exact_mod_cast x)
    exact ⟨(Nice.nice_link P.lm p.1 g m).monotone p.2.1,by
      rw [P.below k g]
      exact (Nice.walk_cost P.lm p.1 g m).trans (by exact_mod_cast x)⟩
  have r : w = v := mem_singleton.mp (by rwa [← (P.cell_in i).resolve_left k])
  subst w
  have d := P.no_credit (v:=v) (fun T j b => k (by rw [P.cell_kid j b];exact j))
  rw [repair,if_pos rfl,fare_zero,d,Rat.cast_zero,add_zero]
  exact ⟨Link.idle ..,by exact_mod_cast P.exit_nn (P.proj v) b⟩

def options (a b : P.Tile) :=
  univ.filter fun e : Edge V => arcMap P.proj e = (a,b) ∧ 0 < P.q e

def pick (a b : P.Tile) (v : V) : Edge V :=
  if h : (P.options a b).Nonempty then PathTSP.Scan.label h else (v,v)

theorem pick_spec (p : 0 < P.small.flow (a,b)) (v : V) :
    let e := P.pick a b v
    P.proj e.1 = a ∧ P.proj e.2 = b ∧ 0 < P.q e := by
  have z : 0 < vector (push P.proj P.q) (a,b) := by
    change 0 < (P.small.flow (a,b):ℝ)
    exact_mod_cast p
  obtain ⟨e,j,k⟩ := push_witness z
  have h : (P.options a b).Nonempty := ⟨e,mem_filter.mpr ⟨mem_univ _,j,k⟩⟩
  obtain ⟨_,g,i⟩ := mem_filter.mp (PathTSP.Scan.label_mem h)
  dsimp only [pick]
  rw [dif_pos h]
  exact ⟨congrArg Prod.fst g,congrArg Prod.snd g,i⟩

end Multi.Site
