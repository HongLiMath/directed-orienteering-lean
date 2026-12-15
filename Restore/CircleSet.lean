import Restore.Access
import Restore.LocalCost
open Finset
open scoped Classical
noncomputable section
namespace Multi
open PathTSP.Exact
variable {X I J : Type} [Fintype X] [DecidableEq X] [DecidableEq I]
  {C : Core X I} {q : Edge X → ℚ} {S T : Finset X} {s u v t : X}
  {z p r : Copies X} {e : Edge X}

namespace Circuitry

def support (z : Copies X) := univ.filter fun e => 0 < z e
def vertices (z : Copies X) := univ.filter fun x => 0 < tails z x

theorem active_iff : e ∈ support z ↔ 0 < z e := by simp [support]
theorem vertex_iff : v ∈ vertices z ↔ 0 < tails z v := by simp [vertices]

theorem heads_le (z : Copies X) (e : Edge X) : z e ≤ heads z e.2 := by
  have m (a : Edge X) (_ : a ∈ univ) : 0 ≤ if a.2 = e.2 then z a else 0 := Nat.zero_le _
  simpa [heads,Track.number] using single_le_sum m (mem_univ e)

theorem boundary (c : circ (liftNat z)) (k : 0 < z e) :
    e.1 ∈ vertices z ∧ e.2 ∈ vertices z := by
  have g := k.trans_le (heads_le z e)
  rw [same_degree c] at g
  exact ⟨vertex_iff.mpr (k.trans_le (tails_le z e)),vertex_iff.mpr g⟩

theorem reduced (c : circ (liftNat z)) (j : onSet S q z) :
    Network q (vertices z) z := by
  refine ⟨fun d b => ?_,c⟩
  have r := boundary c (Nat.pos_of_ne_zero b)
  exact ⟨r.1,r.2,(j d b).2.2⟩

theorem smaller (j : onSet S q z) : vertices z ⊆ S := by
  intro v k
  by_contra n
  exact (vertex_iff.mp k).ne' (tails_outside j n)

def around (z : Copies X) (e : Edge X) :=
  Spur.path z e.2 e.1 + unit e.1 e.2

def piece (z : Copies X) (e : Edge X) : Block X := ⟨vertices (around z e),around z e⟩

theorem last (z : Copies X) {e : Edge X} (n : e.1 ≠ e.2) :
    0 < around z e e := by simp [around,unit,n]

theorem trail (c : circ (liftNat z)) (k : 0 < z e) :
    Spur.Route z (Travel.fromNode (Spur.go z) e.2) e.2 e.1 (Spur.path z e.2 e.1) :=
  Spur.of_route ((direct k).reverse c)

theorem once (c : circ (liftNat z)) (k : 0 < z e) (v) :
    tails (around z e) v ≤ 1 := by
  have g := trail c k
  rw [around,tails_add,tails_unit]
  split
  · next j => rw [← j.2,g.final,zero_add]
  rw [add_zero]
  exact g.limit _

theorem circ_around (c : circ (liftNat z)) (k : 0 < z e) :
    circ (liftNat (around z e)) := by
  have m := (trail c k).link.monotone (subset_univ _)
  have i : 0 < rational z e := Nat.cast_pos.mpr k
  exact (m.add (unit_link (mem_univ _) (mem_univ _) (.inr i))).closed

theorem sub_around (c : circ (liftNat z)) (k : 0 < z e) (d) :
    around z e d ≤ z d := by
  by_cases g : around z e d = 0
  · exact g.le.trans (Nat.zero_le _)
  have j : around z e d ≤ 1 := (tails_le _ d).trans (once c k _)
  by_cases m : d=e
  · rw [m] at j ⊢
    exact j.trans (Nat.succ_le_of_lt k)
  have n : Spur.path z e.2 e.1 d ≠ 0 := by simpa [around,unit,m] using g
  exact j.trans (Nat.succ_le_of_lt (Nat.cast_pos.mp ((trail c k).link.used _ n).2.2))

theorem joined (c : circ (liftNat z)) (k : 0 < z e) :
    Joins (vertices (around z e)) (around z e) := by
  have b := trail c k
  have sub (S) : hits (Spur.path z e.2 e.1) S ≤ hits (around z e) S := by
    rw [around,hits_add];exact le_add_of_nonneg_right (hits_nn ..)
  have f (v) (j : v ∈ vertices (around z e)) : Connects (around z e) e.2 v := by
    have a := vertex_iff.mp j
    rw [around,tails_add,tails_unit] at a
    by_cases m : e.1=v
    · rw [← m]
      exact (show Connects (Spur.path z e.2 e.1) e.2 e.1 from
        fun _ g h => b.link.crossing g h).mono sub
    rw [if_neg (fun i => m i.2),add_zero] at a
    exact (b.via v a).1.mono sub
  exact links_join fun u m v n => ((f u m).reverse (circ_around c k)).trans (f v n)

end Circuitry
end Multi
