import Labeled.Witness
open Finset
open scoped Classical
noncomputable section
namespace Multi.Core
open PathTSP.Exact
variable {X I : Type} [Fintype X] [DecidableEq X] [DecidableEq I]
  {C : Core X I} {u v : X} {S T : Finset X} {i : I}
  {H : Finset (Block X)} {A : Block X}

def peak (C : Core X I) (H : Finset (Block X)) (A : Block X) :=
  A.nodes.filter fun v => A.nodes.sup (C.level H) = C.level H v

theorem peak_sub (C : Core X I) (H : Finset (Block X)) (A : Block X) :
    C.peak H A ⊆ A.nodes := filter_subset _ _

theorem peak_live (C : Core X I) (H : Finset (Block X)) (j : A.nodes.Nonempty) :
    (C.peak H A).Nonempty := by
  obtain ⟨v,m,b⟩ := exists_max_image _ (C.level H) j
  exact ⟨v,mem_filter.mpr ⟨m,le_antisymm (Finset.sup_le b) (le_sup (f:=C.level H) m)⟩⟩

theorem peak_move (a : u ∈ C.peak H A) (b : v ∈ A.nodes) (c : C.residual H u v) :
    v ∈ C.peak H A :=
  mem_filter.mpr ⟨b,le_antisymm ((mem_filter.mp a).2.le.trans (Travel.up c))
    (le_sup (f:=C.level H) b)⟩

theorem peak_same (a : u ∈ C.peak H A) (b : v ∈ C.peak H A) :
    C.level H u = C.level H v := (mem_filter.mp a).2.symm.trans (mem_filter.mp b).2

theorem peak_exit (t : C.Tiling H) (i : A ∈ H) {e : Edge X}
    (k : cross (C.peak H A) e.swap) (m : 0 < C.lower H e) : e.2 ∉ A.nodes := by
  intro v
  have u : e.1 ∈ A.nodes := C.peak_sub H A k.2
  exact k.1 (peak_move k.2 v ⟨(t.ready A i).internal.equal u v,.inl m⟩)

theorem peak_enter (t : C.Tiling H) (i : A ∈ H) {e : Edge X}
    (k : cross (C.peak H A) e) (m : 0 < C.upper H e) : e.1 ∉ A.nodes := by
  intro u
  have v := C.peak_sub H A k.2
  exact k.1 (peak_move k.2 u ⟨(t.ready A i).internal.equal v u,
    .inr ⟨m,fun g => (relay_sign H (e:=e) t i u).mp g v⟩⟩)

theorem Sound.progress_lower (h : C.Sound) (H : Finset (Block X)) {e : Edge X}
    (a : C.depth e.1 = C.depth e.2) (b : 0 < C.lower H e) :
    C.level H e.1 ≤ C.level H e.2 ∧ (leaves H e → C.level H e.1 < C.level H e.2) := by
  have c : C.residual H e.1 e.2 := ⟨a,.inl b⟩
  obtain ⟨p,r,k⟩ := h.residual_potential H
  exact ⟨Travel.up c,fun l => Travel.strict r c (k _ _ a b l)⟩

end Multi.Core
