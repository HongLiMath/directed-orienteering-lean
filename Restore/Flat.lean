import Restore.Horizon
import Restore.Project
set_option synthInstance.maxSize 512
open Finset
open scoped Classical
noncomputable section
namespace Multi
namespace Core
variable {X I : Type} [Fintype X] [DecidableEq X] [DecidableEq I]

def Flat (C : Core X I) (z : Copies X) :=
  ∀ d, z d ≠ 0 → d.1 ∈ C.clients ∧ d.2 ∈ C.clients ∧ C.depth d.1 = C.depth d.2

theorem Flat.add {C : Core X I} {z p : Copies X} (a : C.Flat z) (b : C.Flat p) :
    C.Flat (z+p) := by
  intro d k
  by_cases m : z d = 0
  · exact b _ (by simpa [m] using k)
  exact a _ m

end Core
end Multi
open Finset
open scoped Classical
noncomputable section
namespace Multi.Plan
open Core Track
variable {X I : Type} [Fintype X] [DecidableEq X] [DecidableEq I]
  {P : Plan X I} {u v : X} {B : P.H} {n : P.Node} {e : P.Evt}
  {S : Finset X} {F : Finset P.Evt}

namespace Valid
variable (a : P.Valid)
include a

theorem patch_flat (n : P.Node) : P.C.Flat (P.patch n) := by
  cases n with
  | inl z => simp [Flat,patch]
  | inr D =>
    intro d k
    obtain ⟨i,j,_⟩ := (a.port_link D).1.used d k
    have b := (a.tile.ready _ D.property).internal
    exact ⟨b.1 i,b.1 j,b.equal i j⟩

theorem step_flat (k : e ∈ P.kept) : P.C.Flat (P.step e) := by
  apply (a.patch_flat (P.src e)).add
  intro d m
  have b : d = P.bare e := by
    by_contra n
    simp [unit,n] at m
  rw [b]
  have p := a.free_nodes (kept_iff.mp k).1
  exact ⟨p.1,p.2,a.depth_top k⟩

theorem kept_flat : P.C.Flat (P.build P.kept) := by
  intro d k
  by_contra! g
  apply k
  rw [build,sum_apply]
  exact sum_eq_zero fun l m => Classical.byContradiction fun n =>
    g (a.step_flat m d n).1 (a.step_flat m d n).2.1 (a.step_flat m d n).2.2

theorem genuine (k : e ∈ P.kept) : (P.bare e).1 ≠ (P.bare e).2 := by
  have z := lt_of_lt_of_le (a.top_edge k) (a.sound.trim_le _ _)
  have f : 0 < P.C.flow (P.bare e) :=
    (a.sound.lower_nn _ _).trans_lt (sub_pos.mp z)
  intro n
  have r := a.sound.loopless (P.bare e).2
  rw [← show P.bare e = ((P.bare e).2,(P.bare e).2) from Prod.ext n rfl] at r
  exact f.ne' r

theorem kept_active (k : e ∈ P.kept) : 0 < P.build P.kept (P.bare e) :=
  (edge_in_step (a.genuine k)).trans_le (build_mono k _)

end Valid
end Multi.Plan
