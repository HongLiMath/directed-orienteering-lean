import Labeled.Region
open Finset
open scoped Classical
noncomputable section
namespace Multi.Core
open PathTSP.Exact
variable {X I : Type} [Fintype X] [DecidableEq X] [DecidableEq I]
  {C : Core X I} {u v : X} {S T : Finset X} {i : I}
  {H : Finset (Block X)} {A : Block X}

variable {B D : H} {x y : Place X}

theorem description (C : Core X I) (H : Finset (Block X)) (B : H) :
    (∃ v ∈ B.val.nodes, 1/2 ≤ (C.deck H).through (v,true) ∧ C.region H B = {(v,true)}) ∨
    ((∀ v ∈ B.val.nodes, (C.deck H).through (v,true) < 1/2) ∧
      ∃ b, C.region H B = sheet (C.peak H B.val) b) := by
  unfold region
  cases r : takeOne (C.large H B.val) with
  | some v =>
    obtain ⟨m,p⟩ := mem_filter.mp (take_mem r)
    exact .inl ⟨v,m,p,rfl⟩
  | none =>
    right
    constructor
    · intro v m
      by_contra! k
      have n : v ∈ C.large H B.val := mem_filter.mpr ⟨m,k⟩
      rw [take_none.mp r] at n
      exact notMem_empty _ n
    dsimp only
    split
    · exact ⟨true,rfl⟩
    exact ⟨false,rfl⟩

theorem region_sub (k : x ∈ C.region H B) : x.1 ∈ B.val.nodes := by
  rcases C.description H B with ⟨v,m,_,g⟩|⟨_,b,g⟩
  · rw [g,mem_singleton] at k
    rw [k];exact m
  rw [g] at k
  exact C.peak_sub H _ (mem_product.mp k).1

theorem region_same (a : x ∈ C.region H B) (b : y ∈ C.region H B) :
    x.2 = y.2 ∧ C.level H x.1 = C.level H y.1 := by
  rcases C.description H B with ⟨v,_,_,g⟩|⟨_,w,g⟩
  · rw [g,mem_singleton] at a b
    rw [a,b]
    exact ⟨rfl,rfl⟩
  rw [g,sheet,mem_product,mem_singleton] at a b
  exact ⟨a.2.trans b.2.symm,peak_same a.1 b.1⟩

theorem Sound.region_cap (h : C.Sound) (t : C.Tiling H) (B : H) :
    1/2 ≤ (C.deck H).entry (C.region H B) := by
  unfold region
  cases r : takeOne (C.large H B.val) with
  | some v =>
    rw [h.single_entry]
    exact (mem_filter.mp (take_mem r)).2
  | none =>
    dsimp only
    split
    · assumption
    next k =>
      have j := h.peak_cap t B.property
      have a := h.sheet_entry H (C.peak H B.val) true
      have b := h.sheet_entry H (C.peak H B.val) false
      simp only [if_true,Bool.false_eq_true,if_false] at a b
      rw [← Rat.cast_le (K:=ℝ)]
      push_cast
      have d : ((C.deck H).entry (sheet (C.peak H B.val) true):ℝ) < 1/2 := by
        simpa using (Rat.cast_lt (K:=ℝ)).mpr (lt_of_not_ge k)
      linarith

theorem Sound.chosen (h : C.Sound) (t : C.Tiling H) :
    (C.deck H).Zones (C.region H) := by
  refine ⟨h.deck_ok H,?_,h.region_cap t⟩
  intro B D x i j
  exact Subtype.ext (t.sep _ B.property _ D.property
    ⟨x.1,mem_inter.mpr ⟨region_sub i,region_sub j⟩⟩)

theorem region_live (t : C.Tiling H) (B : H) :
    (C.region H B).Nonempty := by
  rcases C.description H B with ⟨v,_,_,g⟩|⟨_,w,g⟩
  · rw [g];exact singleton_nonempty _
  rw [g]
  obtain ⟨v,a⟩ := C.peak_live H (t.ready _ B.property).nonempty
  exact ⟨(v,w),on_sheet.mpr ⟨a,rfl⟩⟩

end Multi.Core
