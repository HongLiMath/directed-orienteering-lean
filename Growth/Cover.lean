import Growth.Trigger
/-! Interface for the subtour-cover step. The components that are
already rooted remain together. Only the local part is decomposed. -/
open Finset
open scoped Classical
noncomputable section
namespace Multi

structure Cover (X : Type) where
  root : Copies X
  ground : Finset X
  cycles : Finset (Block X)

variable {X I : Type} [Fintype X] [DecidableEq X] [DecidableEq I]

def splitBy (S T : Finset X) := (S ∩ T).Nonempty ∧ (S \ T).Nonempty
def exposure (H : Finset (Block X)) (D : Block X) :=
  ∃ A ∈ H, splitBy D.nodes A.nodes

namespace Core

structure Good (C : Core X I) (H : Finset (Block X)) (G : Cover X) : Prop where
  net : Network C.flow univ G.root
  rooted : ∀ T ⊆ C.clients, (T ∩ G.ground).Nonempty → 1 ≤ hits G.root T
  simple : ∀ D ∈ G.cycles, C.Circuit D
  crosses : ∀ D ∈ G.cycles, exposure H D
  progress : ∀ A ∈ H, Disjoint A.nodes G.ground →
    ∃ D ∈ G.cycles, splitBy D.nodes A.nodes
  cost : C.cost G.root + ∑ D ∈ G.cycles, C.cost D.arcs ≤ 2 * C.full + C.extra
  degree : ∀ v ∈ C.clients,
    (∑ D ∈ G.cycles, if v ∈ D.nodes then C.weight v else 0) ≤ 2 * C.weight v

end Core
abbrev Subroutine := ∀ {X I : Type} [Fintype X] [DecidableEq X] [DecidableEq I],
  Core X I → Finset (Block X) → Cover X

def SubroutineCorrect (f : Subroutine) :=
  ∀ {X I : Type} [Fintype X] [DecidableEq X] [DecidableEq I]
  (C : Core X I) (H : Finset (Block X)), C.Sound → C.Tiling H → C.Good H (f C H)

end Multi
