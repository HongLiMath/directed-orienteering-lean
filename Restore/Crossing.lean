import Restore.Flat
set_option synthInstance.maxSize 512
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

theorem incoming_port (m : ¬ P.root (.inr B)) :
    ∃ e ∈ P.kept, P.dst e = .inr B := by
  obtain ⟨l,j,b⟩ := a.zones.exists_in B
  change P.moves.dst l = .inr B at b
  change l ∈ P.all at j
  have f : l ∈ P.free := free_iff.mpr ⟨j,(a.root_fixed.neg _ j).mpr (by rw [b];exact m)⟩
  exact ⟨l,kept_iff.mpr ⟨f,(a.stable _ f).mpr (by rw [b]; exact a.portal_top m)⟩,b⟩

theorem into_peak (m : ¬P.root (.inr B)) {b : Bool}
    (p : P.C.region P.H B = sheet (P.C.peak P.H B.val) b) :
    ∃ l ∈ P.kept, cross B.val.nodes (P.bare l) := by
  obtain ⟨l,j,r⟩ := a.incoming_port m
  have k := P.kept_sub j
  have f := (a.zones.shares k).2.2
  change 0 < P.base.share _ _ _ (P.dst l) at f
  rw [r] at f
  have z := Track.share_right f
  change (direction l.1.1).2 ∈ P.C.region P.H B ∧
    (direction l.1.1).1 ∉ P.C.region P.H B at z
  rw [← a.end_at k,← a.begin_at k,p] at z
  have x : (P.arr (P.dst l)).2 = b := mem_singleton.mp (mem_product.mp z.1).2
  have v : (P.dep (P.src l)).2 = b := by
    rw [← (a.location _).1,← x]
    obtain ⟨q,y⟩ := kept_iff.mp j
    exact Eq.trans (show (P.arr (P.src l)).2 = true from y) ((a.stable l q).mp y).symm
  have w : cross (P.C.peak P.H B) (P.bare l) :=
    ⟨fun u => z.2 (mem_product.mpr ⟨u,mem_singleton.mpr v⟩),(mem_product.mp z.1).1⟩
  exact ⟨l,j,peak_enter a.tile B.property w
    ((a.top_edge j).trans_le (a.sound.trim_le _ _)),P.C.peak_sub _ _ w.2⟩

theorem same_in_single {x : X} (p : P.C.region P.H B = {(x,true)})
    (q : (P.dep n).1 ∈ B.val.nodes) : P.arr n = P.dep n := by
  rcases n with y|D
  · rfl
  have eq : D = B := Subtype.ext (a.tile.sep _ D.property _ B.property
    ⟨_,mem_inter.mpr ⟨(a.inside D).2,q⟩⟩)
  subst D
  have v := a.port B
  rw [p,mem_singleton,mem_singleton] at v
  exact v.1.trans v.2.symm

theorem into_single (m : ¬P.root (.inr B)) {x : X}
    (p : P.C.region P.H B = {(x,true)}) :
    ∃ l ∈ P.kept, cross B.val.nodes (P.bare l) := by
  by_contra! k
  let inside := fun v => (P.arr v).1 ∈ B.val.nodes
  have rev (l) (j : l ∈ P.kept) (d : inside (P.dst l)) :
      (P.dep (P.src l)).1 ∈ B.val.nodes := by
    by_contra n
    exact k l j ⟨n,d⟩
  have back (l) (j : l ∈ P.kept) (d : inside (P.dst l)) : inside (P.src l) := by
    have f := rev l j d
    unfold inside
    rw [a.same_in_single p f]
    exact f
  have s : P.moves.fixed P.kept inside := by
    have z := a.kept_bal.steady (P:=fun v => ¬inside v) (fun l j => mt (back l j))
    exact fun l j => ⟨fun u => Classical.byContradiction fun n => (z l j).mpr n u,back l j⟩
  let F := P.moves.chosen P.kept inside
  obtain ⟨r,h⟩ := a.sound.rising P.H
  let score := fun v => r (P.arr v).1
  have progress (l) (j : l ∈ F) : score (P.src l) < score (P.dst l) := by
    obtain ⟨o,d⟩ := chosen_iff.mp j
    have g := (s _ o).mp d
    have f := rev l o g
    have u := h (P.bare l) ⟨B.val,B.property,f,g⟩ (a.top_edge o)
    unfold score
    rw [a.same_in_single p f]
    exact u
  obtain ⟨l,j,r⟩ := a.incoming_port m
  have y : l ∈ F := chosen_iff.mpr ⟨j,(s l j).mpr (by
    unfold inside
    rw [show P.moves.dst l = _ from r]
    exact (a.inside B).1)⟩
  exact (progress l y).ne ((a.kept_bal.restrict s).constant
    (p:=score) (fun i g => (progress i g).le) _ y)

theorem crosses (B : P.H) (m : Disjoint B.val.nodes P.ground) :
    ∃ e, cross B.val.nodes e ∧ 0 < P.build P.kept e := by
  have n : ¬P.root (.inr B) := by
    intro j
    exact disjoint_left.mp m (a.inside B).1 (mem_image.mpr
      ⟨.inr B,mem_filter.mpr ⟨mem_univ _,j⟩,rfl⟩)
  have z : ∃ l ∈ P.kept, cross B.val.nodes (P.bare l) := by
    rcases P.C.description P.H B with ⟨x,_,_,p⟩|⟨_,b,p⟩
    · exact a.into_single n p
    exact a.into_peak n p
  obtain ⟨e,j,b⟩ := z
  exact ⟨_,b,a.kept_active j⟩

end Valid
end Multi.Plan
