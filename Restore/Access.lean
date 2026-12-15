import Restore.Spur
open Finset
open scoped Classical
noncomputable section
namespace Multi
open PathTSP.Exact
variable {X I J : Type} [Fintype X] [DecidableEq X] [DecidableEq I]
  {C : Core X I} {q : Edge X → ℚ} {S T : Finset X} {s u v t : X}
  {z p r : Copies X} {e : Edge X}

theorem direct (m : 0 < z e) : Connects z e.1 e.2 := by
  intro T a b
  have f : e ∈ cutIn T := mem_filter.mpr ⟨mem_univ _,a,b⟩
  have g : (1:ℝ) ≤ liftNat z e := by
    unfold liftNat
    exact_mod_cast (Nat.succ_le_of_lt m)
  exact g.trans (single_le_sum (f:=liftNat z) (fun _ _ => Nat.cast_nonneg _) f)

theorem Connects.reverse (k : Connects z u v) (b : circ (liftNat z)) : Connects z v u := by
  intro S g j
  rw [← hits_complement b S]
  exact k _ (fun m => (mem_sdiff.mp m).2 j) (mem_sdiff.mpr ⟨mem_univ _,g⟩)

namespace Spur
theorem reaches (k : Connects z s t) : t ∈ Travel.fromNode (go z) s := by
  let U := Travel.fromNode (go z) s
  by_contra n
  have h := k (univ \ U) (fun i => (mem_sdiff.mp i).2 (Travel.self ..))
    (mem_sdiff.mpr ⟨mem_univ _,n⟩)
  have a : hits z (univ \ U) = 0 := by
    apply sum_eq_zero
    intro e b
    have f := (mem_filter.mp b).2
    have j : e.1 ∈ U := by
      by_contra l
      exact f.1 (mem_sdiff.mpr ⟨mem_univ _,l⟩)
    have x : z e = 0 := by
      by_contra y
      exact (mem_sdiff.mp f.2).2 (Travel.closed _ _ _ j e.2 (Nat.pos_of_ne_zero y))
    simp [liftNat,x]
  rw [a] at h
  exact one_pos.not_ge h

theorem of_route (b : Connects z s t) :
    Route z (Travel.fromNode (go z) s) s t (path z s t) :=
  route_stage _ _ _ _ (reaches b)

theorem Route.shorten (b : Route z T s t p) (w : onSet S q z) :
    Link q S s t p := by
  refine ⟨?_,b.link.delta⟩
  intro e m
  have a : 0 < z e := Nat.cast_pos.mp (b.link.used e m).2.2
  exact w e a.ne'

theorem stays (m : onSet S q z) (a : s ∈ S) :
    Travel.fromNode (go z) s ⊆ S :=
  Travel.Closed.bound (fun u _ v k => (m (u,v) (Nat.ne_of_gt k)).2.1) a

theorem path_self (z : Copies X) (s) : path z s s = 0 := by
  have j (n) : stage z s n s = 0 := by
    induction n with
    | zero => rfl
    | succ n ih => simp only [stage,if_pos (Travel.init (go z) s n),ih]
  exact j _

end Spur
end Multi
