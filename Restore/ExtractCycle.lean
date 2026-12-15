import Restore.CircleSet
import Restore.Flat
open Finset
open scoped Classical
noncomputable section
namespace Multi
open PathTSP.Exact
variable {X I J : Type} [Fintype X] [DecidableEq X] [DecidableEq I]
  {C : Core X I} {q : Edge X → ℚ} {S T : Finset X} {s u v t : X}
  {z p r : Copies X} {e : Edge X}

namespace Circuitry

structure Input (C : Core X I) (z : Copies X) : Prop where
  net : Network C.flow univ z
  flat : C.Flat z

namespace Input
variable (a : Input C z)
include a

theorem distinct (h : C.Sound) (k : 0 < z e) : e.1 ≠ e.2 := by
  intro n
  have d := (a.net.used e k.ne').2.2
  have j := h.loopless e.2
  rw [← show e = (e.2,e.2) from Prod.ext n rfl] at j
  exact d.ne' j

theorem region (k : 0 < z e) : C.Local (Travel.fromNode (Spur.go z) e.2) := by
  let S := C.clients.filter fun x => C.depth x = C.depth e.2
  have g : Travel.Closed (Spur.go z) S := by
    intro x m y j
    have f := a.flat (x,y) (Nat.ne_of_gt j)
    exact mem_filter.mpr ⟨f.2.1,f.2.2.symm.trans (mem_filter.mp m).2⟩
  have b : e.2 ∈ S := mem_filter.mpr ⟨(a.flat e k.ne').2.1,rfl⟩
  have d : C.Local S := Core.local_of_equal (filter_subset _ _)
    (fun _ p _ q => (mem_filter.mp p).2.trans (mem_filter.mp q).2.symm)
  exact d.sub (g.bound b)

theorem local_vertices (k : 0 < z e) : C.Local (vertices (around z e)) := by
  have c := a.net.balanced
  apply (a.region k).sub
  apply smaller (q:=rational z)
  apply (trail c k).link.used.add
  have f := Spur.reaches ((direct k).reverse c)
  exact (unit_link f (Travel.self _ _) (.inr (Nat.cast_pos.mpr k :
    0 < rational z (e.1,e.2)))).used

theorem circuit (h : C.Sound) (k : 0 < z e) : C.Circuit (piece z e) := by
  have c := a.net.balanced
  have l := a.local_vertices k
  have f := circ_around c k
  have g := last z (a.distinct h k)
  have b : Network C.flow (vertices (around z e)) (around z e) :=
    reduced f (S:=univ) fun d m => a.net.used d (Nat.ne_of_gt
      ((Nat.pos_of_ne_zero m).trans_le (sub_around c k d)))
  have w (v) (r : v ∈ vertices (around z e)) : tails (around z e) v = 1 :=
    le_antisymm (once c k v) (Nat.succ_le_of_lt (vertex_iff.mp r))
  exact ⟨⟨⟨e.1,(boundary f g).1⟩,l,b,joined c k⟩,h.cost_exact l b w⟩

end Input
end Circuitry
end Multi
