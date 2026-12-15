import Restore.Degree
import Labeled.Propagate
open Finset
open scoped Classical
noncomputable section
namespace Multi
open PathTSP.Exact
variable {X I J : Type} [Fintype X] [DecidableEq X] [DecidableEq I]
  {C : Core X I} {q : Edge X → ℚ} {S T : Finset X} {s u v t : X}
  {z p r : Copies X} {e : Edge X}

namespace Spur

def go (z : Copies X) (v w : X) := 0 < z (v,w)

def stage (z : Copies X) (s : X) : ℕ → X → Copies X
  | 0,_ => 0
  | n+1,t =>
    let U := Travel.wave (go z) s n
    if t ∈ U then stage z s n t
    else match takeOne (U.filter fun u => go z u t) with
      | none => 0
      | some v => stage z s n v + unit v t

def path (z : Copies X) (s t : X) := stage z s (Fintype.card X) t

structure Route (z : Copies X) (S : Finset X) (s t : X) (p : Copies X) : Prop where
  link : Link (rational z) S s t p
  limit : ∀ x, tails p x ≤ 1
  final : tails p t = 0
  via : ∀ x, 0 < tails p x → Connects p s x ∧ Connects p x t

theorem Route.extend (a : Route z S s u p) (i : u ∈ S) (c : t ∉ S)
    (k : go z u t) (d : S ⊆ T) (m : t ∈ T) :
    Route z T s t (p + unit u t) := by
  have l : 0 < rational z (u,t) := Nat.cast_pos.mpr k
  have b := unit_link (d i) m (.inr l)
  have x (F) : hits p F ≤ hits (p+unit u t) F := by
    rw [hits_add];exact le_add_of_nonneg_right (hits_nn ..)
  have y (F) : hits (unit u t) F ≤ hits (p+unit u t) F := by
    rw [hits_add];exact le_add_of_nonneg_left (hits_nn ..)
  have w : Connects (p+unit u t) u t := (show Connects (unit u t) u t from
    fun _ g e => b.crossing g e).mono y
  refine ⟨(a.link.monotone d).add b,fun v => ?_,?_,fun v o => ?_⟩
  · rw [tails_add,tails_unit]
    split
    · next j => rw [← j.2,a.final,zero_add]
    exact (add_zero _).le.trans (a.limit v)
  · have n : u ≠ t := fun e => c (e ▸ i)
    simp [tails_add,tails_unit,tails_outside a.link.used c,n]
  by_cases j : u=v
  · rw [← j]
    exact ⟨(show Connects p s u from fun _ g e => a.link.crossing g e).mono x,w⟩
  rw [tails_add,tails_unit,if_neg (fun h => j h.2),add_zero] at o
  exact ⟨(a.via v o).1.mono x,((a.via v o).2.mono x).trans w⟩

theorem route_stage (z : Copies X) (s t : X) (n : ℕ)
    (m : t ∈ Travel.wave (go z) s n) :
    Route z (Travel.wave (go z) s n) s t (stage z s n t) := by
  induction n generalizing t with
  | zero =>
    rw [Travel.wave,mem_singleton] at m
    subst t
    rw [stage]
    exact ⟨Link.idle ..,by simp,by simp,by simp⟩
  | succ n ih =>
    let U := Travel.wave (go z) s n
    have d : U ⊆ Travel.wave (go z) s (n+1) := by rw [Travel.wave];exact subset_union_left
    rw [stage]
    by_cases g : t ∈ U
    · rw [if_pos g]
      have h := ih t g
      exact ⟨h.link.monotone d,h.limit,h.final,h.via⟩
    rw [if_neg g]
    cases b : takeOne (U.filter fun u => go z u t) with
    | none =>
      have k := (mem_filter.mp ((mem_union.mp m).resolve_left g)).2
      obtain ⟨v,i,j⟩ := k
      have f : v ∈ U.filter (fun u => go z u t) := mem_filter.mpr ⟨i,j⟩
      rw [take_none.mp b] at f
      exact False.elim (notMem_empty _ f)
    | some u =>
      obtain ⟨i,k⟩ := mem_filter.mp (take_mem b)
      exact (ih u i).extend i g k d m

end Spur
end Multi
