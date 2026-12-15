import Restore.Classify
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

theorem depth_top (k : e ∈ P.kept) :
    P.C.depth (P.bare e).1 = P.C.depth (P.bare e).2 := by
  let d := fun v => P.C.depth (P.arr v).1
  have y (l) (h : l ∈ P.kept) : d (P.dst l) ≤ d (P.src l) := by
    unfold d
    rw [(a.location (P.src l)).2.1]
    have k := a.sound.upper_edge (H:=P.H) (e:=P.bare l) ((a.top_edge h).trans_le (a.sound.trim_le P.H (P.bare l)))
    exact k
  have z := a.kept_bal.constant (p:=fun v => -(d v:ℝ))
    (fun l h => neg_le_neg (Nat.cast_le.mpr (y l h))) e k
  have f : d (P.src e) = d (P.dst e) := Nat.cast_injective (R:=ℝ) (neg_injective z)
  exact (a.location _).2.1.symm.trans f

theorem depth_low (k : e ∈ P.bottom) :
    P.C.depth (P.bare e).1 = P.C.depth (P.bare e).2 := by
  let d := fun v => P.C.depth (P.arr v).1
  have y (l) (h : l ∈ P.bottom) : d (P.src l) ≤ d (P.dst l) := by
    unfold d
    rw [(a.location (P.src l)).2.1]
    have k := a.sound.lower_edge (H:=P.H) (e:=P.bare l) (a.bottom_edge h)
    exact k
  have z := a.bottom_bal.constant (p:=fun v => (d v:ℝ))
    (fun l h => Nat.cast_le.mpr (y l h)) e k
  have f : d (P.src e) = d (P.dst e) := Nat.cast_injective (R:=ℝ) z
  exact (a.location _).2.1.symm.trans f

theorem no_low_exit (k : e ∈ P.bottom) : ¬leaves P.H (P.bare e) := by
  let d := fun v => P.C.level P.H (P.arr v).1
  have y (l) (h : l ∈ P.bottom) : d (P.src l) ≤ d (P.dst l) := by
    unfold d
    rw [(a.location (P.src l)).2.2]
    exact (a.sound.progress_lower P.H (a.depth_low h) (a.bottom_edge h)).1
  have z := a.bottom_bal.constant (p:=fun v => (d v:ℝ))
    (fun l h => Nat.cast_le.mpr (y l h)) e k
  have f : d (P.src e) = d (P.dst e) := Nat.cast_injective (R:=ℝ) z
  intro m
  exact (a.sound.progress_lower P.H (a.depth_low k) (a.bottom_edge k)).2 m |>.ne
    ((a.location _).2.2.symm.trans f)

theorem exit_region (k : e ∈ P.all) (r : P.src e = .inr B) :
    (P.bare e).2 ∉ (P.C.region P.H B).image Prod.fst ∨
      (P.arr (P.dst e)).2 ≠ (P.dep (P.src e)).2 := by
  have u := (a.zones.shares k).2.1
  change 0 < P.base.share _ _ _ (P.src e) at u
  rw [r] at u
  have y := Track.share_right u
  have z : P.dep (P.src e) ∈ P.C.region P.H B := by rw [r];exact (a.port _).2
  by_cases q : (P.arr (P.dst e)).2 = (P.dep (P.src e)).2
  · left
    rintro m
    obtain ⟨x,b,j⟩ := mem_image.mp m
    have w : (direction e.1.1).2 = x := by
      rw [← a.end_at k]
      exact Prod.ext j.symm (q.trans (region_same z b).1)
    exact y.2 (w.symm ▸ b)
  exact .inr q

theorem portal_top (m : ¬P.root (.inr B)) : P.top (.inr B) := by
  obtain ⟨l,j,r⟩ := a.zones.exists_out B
  change P.src l = .inr B at r
  change l ∈ P.all at j
  by_contra n
  have g : l ∈ P.bottom := bottom_iff.mpr
    ⟨free_iff.mpr ⟨j,by rw [show P.src l = _ from r];exact m⟩,
      by rw [show P.src l = _ from r];exact n⟩
  have f := (P.C.description P.H B)
  have q : (P.dep (P.src l)).2 = false := by
    rw [r,← (a.location _).1]
    exact Bool.eq_false_iff.mpr n
  have s : (P.arr (P.dst l)).2 = false :=
    Bool.eq_false_iff.mpr ((a.stable.neg l (bottom_iff.mp g).1).mp (bottom_iff.mp g).2)
  have d := (a.exit_region j r).resolve_right (not_not.mpr (s.trans q.symm))
  have o := (a.port B).2
  rcases f with ⟨v,_,_,t⟩|⟨_,b,t⟩
  · rw [t,mem_singleton] at o
    rw [r,o] at q
    contradiction
  rw [t] at o d
  have x : (P.bare l).1 ∈ P.C.peak P.H B := by
    rw [bare,r]
    exact (mem_product.mp o).1
  have y : (P.bare l).2 ∉ P.C.peak P.H B :=
    fun p => d (mem_image.mpr ⟨((P.bare l).2,b),on_sheet.mpr ⟨p,rfl⟩,rfl⟩)
  have w := peak_exit a.tile B.property (e:=P.bare l) ⟨y,x⟩ (a.bottom_edge g)
  exact a.no_low_exit g ⟨B.val,B.property,w,P.C.peak_sub P.H B x⟩

end Valid
end Multi.Plan
