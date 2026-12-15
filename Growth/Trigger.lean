import Growth.Rank
import Growth.Replace

open Finset
open scoped Classical
noncomputable section
namespace Multi.Core
variable {X I : Type} [Fintype X] [DecidableEq X] [DecidableEq I]
  {C : Core X I} {H F : Finset (Block X)} {A D : Block X}

structure Circuit (C : Core X I) (D : Block X) : Prop extends Ready C D where
  amount : C.cost D.arcs = C.volume D.nodes

def Leads (C : Core X I) (H : Finset (Block X)) (D A : Block X) :=
  A ∈ touch H D.nodes ∧ C.slack A = C.rank H D.nodes

def bounded (C : Core X I) (D A : Block X) :=
  C.cost D.arcs ≤ 12/7 * C.volume (D.nodes ∩ A.nodes)

def reason (C : Core X I) (D A : Block X) :=
  if C.slack A < C.cost D.arcs then D else A.join D

def trigger (C : Core X I) (H : Finset (Block X)) (D A : Block X) :=
  C.Leads H D A ∧ (D.nodes \ A.nodes).Nonempty ∧
    ¬ (C.cost D.arcs ≤ C.slack A ∧ C.bounded D A)

omit [DecidableEq I] in
theorem Leads.highest (b : C.Leads H D A) (B : Block X) (m : B ∈ touch H D.nodes) :
    C.slack B ≤ C.slack A := by
  rw [b.2]
  exact le_high _ m

theorem Circuit.alone (d : C.Circuit D) (h : C.Sound) (l : C.Leads H D A)
    (n : (D.nodes \ A.nodes).Nonempty) (k : C.slack A < C.cost D.arcs) :
    C.Improvement H D A := by
  refine ⟨d.toReady,l.1,l.highest,n,?_⟩
  have u := C.budget_mono h (show D.nodes \ A.nodes ⊆ D.nodes from sdiff_subset)
  have y := C.budget_ge h D.nodes
  change C.slack A + _ < C.budget D.nodes - C.cost D.arcs
  linarith only [k,d.amount,u,y,C.volume_nn h D.nodes]

theorem Circuit.withLeader (d : C.Circuit D) (h : C.Sound) (p : C.Light H)
    (l : C.Leads H D A) (n : (D.nodes \ A.nodes).Nonempty) (k : ¬ C.bounded D A) :
    C.Improvement H (A.join D) A := by
  obtain ⟨i,u⟩ := mem_filter.mp l.1
  have a := p.ready _ i
  have g : (A.nodes ∩ D.nodes).Nonempty := by rwa [inter_comm]
  have z : (A.join D).nodes \ A.nodes = D.nodes \ A.nodes := by
    ext x
    simp [Block.join]
    tauto
  refine ⟨a.join d.toReady g,?_,?_,by rw [z]; exact n,?_⟩
  · obtain ⟨x,m⟩ := a.nonempty
    exact mem_filter.mpr ⟨i,x,mem_inter.mpr ⟨mem_union_left _ m,m⟩⟩
  · intro B q
    obtain ⟨j,x,r⟩ := mem_filter.mp q
    obtain ⟨b,e⟩ := mem_inter.mp r
    rcases mem_union.mp b with s|s
    · rw [p.sep B j A i ⟨x,mem_inter.mpr ⟨e,s⟩⟩]
    exact l.highest _ (mem_filter.mpr ⟨j,x,mem_inter.mpr ⟨s,e⟩⟩)
  have f : C.budget (A.join D).nodes = C.budget A.nodes + C.budget (D.nodes \ A.nodes) := by
    change C.budget (A.nodes ∪ D.nodes) = _
    rw [budget_union,budget_diff,inter_comm];ring
  rw [z,slack,slack,f]
  change _ < _ - C.cost (A.arcs+D.arcs)
  rw [cost_add]
  have y := C.budget_ge h (D.nodes \ A.nodes)
  rw [volume_diff] at y
  unfold bounded at k
  linarith only [k,d.amount,y]

theorem trigger.up (m : C.trigger H D A) (d : C.Circuit D) (h : C.Sound) (p : C.Light H) :
    C.Improvement H (C.reason D A) A := by
  unfold reason
  split
  · exact d.alone h m.1 m.2.1 (by assumption)
  rename_i r
  exact d.withLeader h p m.1 m.2.1 (fun k => m.2.2 ⟨le_of_not_gt r,k⟩)

end Multi.Core
