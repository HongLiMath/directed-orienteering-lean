import Rounding.Spine
import Rounding.Family

/-! Top level or a recursive subproblem. Each quotient vertex is a genuine block. -/
open Finset
open scoped Classical
noncomputable section
namespace Multi
open Frame PathTSP.Exact
variable {V : Type} [Fintype V] [DecidableEq V] {q : Edge V → ℚ} {y : Finset V → ℚ}
  {L : Finset (Finset V)} {U W : Finset V}

theorem no_whole (l : Laminar U q L y) : univ ∉ L := by
  intro h
  have p := (l.active _ h).2
  simp [cap,cutIn,sum_filter,cross] at p

theorem all_inner (l : Laminar U q L y) : inner L univ = L := by
  ext S
  rw [inner,mem_filter]
  exact ⟨And.left,fun m => ⟨m,subset_univ _,fun f =>
    no_whole l ((Subset.antisymm (subset_univ S) f) ▸ m)⟩⟩

structure Site (V : Type) [Fintype V] [DecidableEq V] where
  U : Finset V
  q : Edge V → ℚ
  L : Finset (Finset V)
  y : Finset V → ℚ
  W : Finset V
  B : Finset V

namespace Site

def root (U : Finset V) (q : Edge V → ℚ) (L : Finset (Finset V)) (y : Finset V → ℚ) : Site V :=
  ⟨U,q,L,y,univ,univ \ U⟩
def node (U : Finset V) (q : Edge V → ℚ) (L : Finset (Finset V)) (y : Finset V → ℚ)
    (W : Finset V) : Site V := ⟨U,q,L,y,W,Nice.spine q L y W⟩

class Valid (P : Site V) : Prop where
  lam : Laminar P.U P.q P.L P.y
  shape : (P.W = univ ∧ P.B = univ \ P.U) ∨ (P.W ∈ P.L ∧ P.B = Nice.spine P.q P.L P.y P.W)

theorem root_valid (l : Laminar U q L y) : (root U q L y).Valid := ⟨l,.inl ⟨rfl,rfl⟩⟩
theorem node_valid (l : Laminar U q L y) (h : W ∈ L) : (node U q L y W).Valid :=
  ⟨l,.inr ⟨h,rfl⟩⟩

variable (P : Site V) [P.Valid] {S T : Finset V} {v w : V}
theorem lm : Laminar P.U P.q P.L P.y := Valid.lam
theorem mode : (P.W = univ ∧ P.B = univ \ P.U) ∨
    (P.W ∈ P.L ∧ P.B = Nice.spine P.q P.L P.y P.W) := Valid.shape

def F := inner P.L P.W
def K := kids P.F P.B
def M := marked P.F P.B
def boxes (v : V) := P.K.filter fun S => v ∈ S
def cell (v : V) :=
  if v ∈ P.W then
    if h : (P.boxes v).Nonempty then PathTSP.Scan.pickSet h else {v}
  else univ \ P.W
def cells := univ.image P.cell
abbrev Tile := ↥P.cells
def proj (v : V) : P.Tile := ⟨P.cell v,mem_image.mpr ⟨v,mem_univ v,rfl⟩⟩

theorem onto : Function.Surjective P.proj := by
  rintro ⟨T,k⟩
  obtain ⟨v,_,e⟩ := mem_image.mp k
  exact ⟨v,Subtype.ext e⟩

theorem home : P.B ⊆ P.W := by
  rcases P.mode with ⟨h,_⟩|⟨h,e⟩
  · rw [h];exact subset_univ _
  rw [e]; exact (Nice.spine_spec P.lm h).2.1

theorem inside (a : S ∈ P.K) : S ∈ P.L ∧ S ⊂ P.W := kid_in a

theorem member (v : V) : v ∈ P.cell v := by
  unfold cell
  split
  · split
    · rename_i h
      exact (mem_filter.mp (PathTSP.Scan.pickSet_mem h)).2
    exact mem_singleton_self _
  simpa using ‹v ∉ P.W›

theorem cell_kid (a : S ∈ P.K) (i : v ∈ S) : P.cell v = S := by
  have n : (P.boxes v).Nonempty := ⟨S,mem_filter.mpr ⟨a,i⟩⟩
  rw [cell,if_pos ((P.inside a).2.1 i),dif_pos n]
  obtain ⟨m,k⟩ := mem_filter.mp (PathTSP.Scan.pickSet_mem n)
  exact unique_kid P.lm m a ⟨v,mem_inter.mpr ⟨k,i⟩⟩

theorem cell_out (i : v ∉ P.W) : P.cell v = univ \ P.W := by rw [cell,if_neg i]

theorem cell_in (i : v ∈ P.W) : P.cell v ∈ P.K ∨ P.cell v = {v} := by
  rw [cell,if_pos i]
  split
  · rename_i n
    exact .inl (mem_filter.mp (PathTSP.Scan.pickSet_mem n)).1
  exact .inr rfl

theorem fixed (b : v ∈ P.B) : P.cell v = {v} := by
  rcases P.cell_in (P.home b) with k|k
  · exact False.elim (far_from (mem_filter.mp k).1 b (P.member v))
  exact k

theorem constant (i : w ∈ P.cell v) : P.cell w = P.cell v := by
  by_cases m : v ∈ P.W
  · rcases P.cell_in m with k|k
    · exact P.cell_kid k i
    rw [k,mem_singleton] at i
    rw [i]
  rw [P.cell_out m] at i ⊢
  exact P.cell_out (mem_sdiff.mp i).2

theorem tile_iff {A : P.Tile} : v ∈ A.val ↔ P.proj v = A := by
  obtain ⟨w,rfl⟩ := P.onto A
  exact ⟨fun i => Subtype.ext (P.constant i),fun k => by rw [← k];exact P.member v⟩

end Site
end Multi
