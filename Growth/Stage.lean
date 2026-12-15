import Growth.Catalog
import Growth.Held
open Finset
open scoped Classical
noncomputable section
namespace Multi
variable {X I : Type} [Fintype X] [DecidableEq X] [DecidableEq I]

structure Stage (X I : Type) where
  C : Core X I
  J : Finset (Block X)
  U : Finset (Block X)
  H : Finset (Block X)
  G : Cover X

namespace Stage
class Valid (P : Stage X I) : Prop where
  sound : P.C.Sound
  start : P.C.Light P.J
  catalog : ∀ A ∈ P.U, P.C.Circuit A
  current : P.C.Current P.J P.U P.H
  cover : P.C.Good P.H P.G
  cleared : ∀ D ∈ P.G.cycles, P.C.available P.J P.H D

variable (P : Stage X I) [P.Valid] {R : Finset (Block X)} {v : X} {S T : Finset X}

omit [DecidableEq I] in
theorem ok : P.C.Sound := Valid.sound
omit [DecidableEq I] in
theorem init : P.C.Light P.J := Valid.start
omit [DecidableEq I] in
theorem usable : ∀ D ∈ P.U, P.C.Circuit D := Valid.catalog
omit [DecidableEq I] in
theorem cur : P.C.Current P.J P.U P.H := Valid.current
omit [DecidableEq I] in
theorem good : P.C.Good P.H P.G := Valid.cover
omit [DecidableEq I] in
theorem paid : ∀ D ∈ P.G.cycles, P.C.available P.J P.H D := Valid.cleared

def team (R : Finset (Block X)) := P.H ∪ P.G.cycles ∪ R
def score (S : Finset X) := P.C.rank P.J S
def free (R : Finset (Block X)) :=
  (P.C.clients.image (reach (P.team R))).filter fun S => Disjoint S P.G.ground
def choose (R : Finset (Block X)) :=
  if h : (P.free R).Nonempty then some (PathTSP.Scan.bestSet h P.score) else none
def cheap (S : Finset X) :=
  P.U.filter fun D => splitBy D.nodes S ∧ P.C.cost D.arcs ≤ P.score S

theorem score_mono (h : S ⊆ T) : P.score S ≤ P.score T := P.C.rank_mono _ h
theorem score_nn (S) : 0 ≤ P.score S := P.C.rank_nn _ _

theorem all_team (a : R ⊆ P.U) : ∀ D ∈ P.team R, P.C.Ready D := by
  intro D m
  rcases mem_union.mp m with k|k
  · rcases mem_union.mp k with i|i
    · exact P.cur.ready _ i
    exact (P.good.simple _ i).toReady
  exact (P.usable _ (a k)).toReady

theorem all_clients (a : R ⊆ P.U) : Whole (P.team R) P.C.clients :=
  fun _ i _ => (P.all_team a _ i).internal.1

theorem left (h : Whole (P.team R) S) : Whole P.H S :=
  h.sub (Subset.trans subset_union_left subset_union_left)
theorem right (h : Whole (P.team R) S) : Whole P.G.cycles S :=
  h.sub (Subset.trans subset_union_right subset_union_left)
theorem aux (h : Whole (P.team R) S) : Whole R S := h.sub subset_union_right

structure Winner (P : Stage X I) (R : Finset (Block X)) (S : Finset X) : Prop where
  source : ∃ x ∈ P.C.clients, reach (P.team R) x = S
  openSet : Disjoint S P.G.ground
  least : ∀ T ∈ P.free R, P.score S ≤ P.score T

theorem winner (e : P.choose R = some S) : P.Winner R S := by
  unfold choose at e
  split at e
  · rename_i h
    obtain ⟨m,b⟩ := PathTSP.Scan.bestSet_spec h P.score
    have k := Option.some.inj e
    rw [← k]
    exact ⟨mem_image.mp (mem_filter.mp m).1,(mem_filter.mp m).2,b⟩
  contradiction

theorem blocked (e : P.choose R = none) (i : v ∈ P.C.clients) :
    (reach (P.team R) v ∩ P.G.ground).Nonempty := by
  by_contra n
  have g : (P.free R).Nonempty :=
    ⟨_,mem_filter.mpr ⟨mem_image_of_mem _ i,disjoint_left.mpr fun x p q =>
      n ⟨x,mem_inter.mpr ⟨p,q⟩⟩⟩⟩
  simp [choose,g] at e

variable {P}
theorem Winner.whole (w : P.Winner R S) : Whole (P.team R) S := by
  obtain ⟨v,_,rfl⟩ := w.source
  exact reach_whole (P.team R) v

theorem Winner.clients (w : P.Winner R S) (a : R ⊆ P.U) : S ⊆ P.C.clients := by
  obtain ⟨v,i,rfl⟩ := w.source
  exact (P.all_clients a).reach_in i

theorem Winner.nonempty (w : P.Winner R S) : S.Nonempty := by
  obtain ⟨v,i,rfl⟩ := w.source
  exact ⟨v,own ..⟩

end Stage
end Multi
