import Growth.Stage

open Finset
open scoped Classical
noncomputable section
namespace Multi
open PathTSP.Exact
variable {X I : Type} [Fintype X] [DecidableEq X] [DecidableEq I]
  {C : Core X I} {z : Copies X}

theorem Core.answer_of (h : Network C.flow univ z)
    (p : ∀ T ⊆ C.clients, T.Nonempty → 1 ≤ hits z T)
    (k : C.cost z ≤ 2 * C.full + 7 * C.extra) : C.Answer z := by
  refine ⟨?_,⟨fun e => Nat.cast_nonneg _,fun e m => False.elim (m (mem_univ _)),h.balanced,
    fun S n i => p S i n⟩,?_⟩
  · intro e m
    have i : z e ≠ 0 := by simpa [liftNat] using m
    simpa [vector] using (h.used e i).2.2
  rw [← C.cost_real]
  exact_mod_cast k

namespace Stage
variable (P : Stage X I) [P.Valid] {R : Finset (Block X)} {S : Finset X}

def result (R : Finset (Block X)) := pool P.H + pool P.G.cycles + pool R + P.G.root

theorem all_held (m : R ⊆ P.U) :
    Held P.C (P.team R) univ (pool P.H + pool P.G.cycles + pool R) := by
  have g (A) (k : A ∈ P.G.cycles) := (P.good.simple A k).toReady
  have a (A) (k : A ∈ R) := (P.usable A (m k)).toReady
  exact ((Held.all P.cur.ready).add (Held.all g)).add (Held.all a)

theorem finish (m : R ⊆ P.U) (k : P.choose R = none)
    (c : P.C.cost (P.result R) ≤ 2 * P.C.full + 7 * P.C.extra) : P.C.Answer (P.result R) := by
  let z := pool P.H + pool P.G.cycles + pool R
  have g := P.all_held m
  refine Core.answer_of (g.net.add P.good.net) ?_ c
  rintro S i ⟨v,n⟩
  rw [result,hits_add]
  by_cases b : 1 ≤ hits z S
  · exact b.trans (le_add_of_nonneg_right (hits_nn ..))
  have cl : Whole (P.team R) S := by
    simpa using g.closed (lt_of_not_ge b)
  obtain ⟨w,p⟩ := P.blocked k (i n)
  have t := P.good.rooted S i ⟨w,mem_inter.mpr
    ⟨cl.reach_in n (mem_inter.mp p).1,(mem_inter.mp p).2⟩⟩
  exact t.trans (le_add_of_nonneg_left (hits_nn ..))

def group (R : Finset (Block X)) (S : Finset X) : Block X :=
  ⟨S,pool (touch P.H S) + pool (touch P.G.cycles S) + pool (touch R S)⟩

theorem grouped (m : R ⊆ P.U) (w : P.Winner R S) : P.C.Ready (P.group R S) := by
  have l := Held.some P.cur.ready (P.left w.whole)
  have r := Held.some (fun A i => (P.good.simple A i).toReady) (P.right w.whole)
  have o := Held.some (fun A i => (P.usable A (m i)).toReady) (P.aux w.whole)
  have h := (l.add r).add o
  obtain ⟨v,_,rfl⟩ := w.source
  exact h.component (w.clients m)

end Stage
end Multi
