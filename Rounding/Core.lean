import Rounding.Push
/-! A vertebrate instance. Indices need not run over the whole power set. -/
open Finset
open scoped Classical
noncomputable section
namespace Multi
open PathTSP.Exact

structure Core (X I : Type) where
  depots : Finset X
  flow : Edge X → ℚ
  index : Finset I
  part : I → Finset X
  price : I → ℚ

namespace Core
variable {X I : Type} [Fintype X] [DecidableEq X] [DecidableEq I] (C : Core X I)

def clients := univ \ C.depots
def loose := C.index.filter fun i => ¬(C.depots ∩ C.part i).Nonempty
def full : ℚ := ∑ i ∈ C.index, C.price i
def extra : ℚ := ∑ i ∈ C.loose, C.price i
def spent (z : Copies X) := ∑ i ∈ C.index, (C.price i:ℝ) * hits z (C.part i)

structure Sound : Prop where
  feasible : Adm univ C.clients (vector C.flow)
  loopless : ∀ x, C.flow (x,x) = 0
  nn : ∀ i ∈ C.index, 0 ≤ C.price i
  active : ∀ i ∈ C.index, (C.part i).Nonempty ∧ cap (vector C.flow) (C.part i) = 1
  strong : ∀ i ∈ C.index, Strong (vector C.flow) (C.part i)
  nested : ∀ i ∈ C.index, ∀ j ∈ C.index, (C.part i ∩ C.part j).Nonempty →
    C.part i ⊆ C.part j ∨ C.part j ⊆ C.part i
  backbone : ∀ i ∈ C.loose, (C.part i).card = 1
  subcuts : ∀ i ∈ C.index, ∀ T ⊆ C.part i, T.Nonempty → 1 ≤ cap (vector C.flow) T

structure Answer (z : Copies X) : Prop where
  support : Supported (vector C.flow) (liftNat z)
  feasible : Adm univ C.clients (liftNat z)
  cost : C.spent z ≤ 2 * (C.full:ℝ) + 7 * (C.extra:ℝ)

end Core

abbrev Vertebrate := ∀ {X I : Type} [Fintype X] [DecidableEq X] [DecidableEq I],
  Core X I → Copies X

def VertebrateCorrect (alg : Vertebrate) :=
  ∀ {X I : Type} [Fintype X] [DecidableEq X] [DecidableEq I] (C : Core X I),
    C.Sound → C.Answer (alg C)

end Multi
