import Growth.Price

open Finset
open scoped Classical
noncomputable section
namespace Multi

structure Block (X : Type) where
  nodes : Finset X
  arcs : Copies X

variable {X I : Type} [Fintype X] [DecidableEq X] [DecidableEq I]
  {S T : Finset X} {u v : X} {z a : Copies X}

def Connects (z : Copies X) (x y : X) := ∀ S, x ∉ S → y ∈ S → 1 ≤ hits z S

theorem Connects.trans {w} (g : Connects z u v) (h : Connects z v w) : Connects z u w := by
  intro S i j
  by_cases b : v ∈ S
  · exact g S i b
  exact h S b j

omit [DecidableEq X] in
theorem Connects.mono (g : Connects z u v) (h : ∀ S, hits z S ≤ hits a S) : Connects a u v :=
  fun S i j => (g S i j).trans (h S)

theorem Joins.link (j : Joins S z) (i : u ∈ S) (k : v ∈ S) : Connects z u v :=
  fun T p q => j T ⟨u,mem_sdiff.mpr ⟨i,p⟩⟩ ⟨v,mem_inter.mpr ⟨k,q⟩⟩

theorem links_join (l : ∀ u ∈ S, ∀ v ∈ S, Connects z u v) : Joins S z := by
  rintro T ⟨u,i⟩ ⟨v,j⟩
  exact l _ (mem_sdiff.mp i).1 _ (mem_inter.mp j).1 T (mem_sdiff.mp i).2 (mem_inter.mp j).2

namespace Block
def single (x : X) : Block X := ⟨{x},0⟩
def join (A B : Block X) : Block X := ⟨A.nodes ∪ B.nodes,A.arcs+B.arcs⟩
def attach (A : Block X) (F : Finset (Block X)) : Block X :=
  ⟨A.nodes ∪ F.biUnion nodes,A.arcs + ∑ B ∈ F, B.arcs⟩

end Block

namespace Core
variable {C : Core X I} {A B : Block X} {F : Finset (Block X)}

def Local (C : Core X I) (S : Finset X) :=
  S ⊆ C.clients ∧ ∀ i ∈ C.index, (C.depots ∩ C.part i).Nonempty →
    ∀ u ∈ S, ∀ v ∈ S, (u ∈ C.part i ↔ v ∈ C.part i)

structure Ready (C : Core X I) (A : Block X) : Prop where
  nonempty : A.nodes.Nonempty
  internal : C.Local A.nodes
  net : Network C.flow A.nodes A.arcs
  joins : Joins A.nodes A.arcs

omit [DecidableEq I] in
theorem Local.sub (a : C.Local S) (b : T ⊆ S) : C.Local T :=
  ⟨Subset.trans b a.1,fun i m k u e v f => a.2 i m k u (b e) v (b f)⟩

omit [DecidableEq I] in
theorem Local.union (a : C.Local S) (b : C.Local T) (m : (S ∩ T).Nonempty) :
    C.Local (S ∪ T) := by
  obtain ⟨w,g⟩ := m
  obtain ⟨f,h⟩ := mem_inter.mp g
  refine ⟨union_subset a.1 b.1,fun i p k u j v t => ?_⟩
  have d (x) (q : x ∈ S ∪ T) : x ∈ C.part i ↔ w ∈ C.part i :=
    (mem_union.mp q).elim (fun l => a.2 i p k x l w f) (fun l => b.2 i p k x l w h)
  exact (d u j).trans (d v t).symm

omit [DecidableEq I] in
theorem Ready.single (g : v ∈ C.clients) : C.Ready (.single v) := by
  refine ⟨singleton_nonempty _,⟨singleton_subset_iff.mpr g,?_⟩,Network.zero ..,?_⟩
  · simp [Block.single]
  apply links_join
  simp [Block.single,Connects]
  exact fun _ a b => (a b).elim

theorem Ready.join (a : C.Ready A) (b : C.Ready B) (m : (A.nodes ∩ B.nodes).Nonempty) :
    C.Ready (A.join B) := by
  refine ⟨a.nonempty.mono subset_union_left,a.internal.union b.internal m,
    (a.net.larger subset_union_left).add (b.net.larger subset_union_right),?_⟩
  obtain ⟨w,h⟩ := m
  obtain ⟨j,k⟩ := mem_inter.mp h
  have d (x) (n : x ∈ (A.join B).nodes) :
      Connects (A.arcs+B.arcs) x w ∧ Connects (A.arcs+B.arcs) w x := by
    rcases mem_union.mp n with t|t
    · have r (S) : hits A.arcs S ≤ hits (A.arcs+B.arcs) S := by
        rw [hits_add];exact le_add_of_nonneg_right (hits_nn ..)
      exact ⟨(a.joins.link t j).mono r,(a.joins.link j t).mono r⟩
    have r (S) : hits B.arcs S ≤ hits (A.arcs+B.arcs) S := by
      rw [hits_add];exact le_add_of_nonneg_left (hits_nn ..)
    exact ⟨(b.joins.link t k).mono r,(b.joins.link k t).mono r⟩
  exact links_join fun x p y q => (d x p).1.trans (d y q).2

theorem Ready.attach (a : C.Ready A)
    (b : ∀ B ∈ F, C.Ready B ∧ (A.nodes ∩ B.nodes).Nonempty) :
    C.Ready (A.attach F) := by
  induction F using Finset.induction_on with
  | empty => simpa [Block.attach] using a
  | @insert B F k ih =>
    have c := ih (fun D i => b D (mem_insert_of_mem i))
    obtain ⟨g,v,j⟩ := b B (mem_insert_self ..)
    have h : ((A.attach F).nodes ∩ B.nodes).Nonempty :=
      ⟨v,mem_inter.mpr ⟨mem_union_left _ (mem_inter.mp j).1,(mem_inter.mp j).2⟩⟩
    have e : A.attach (insert B F) = (A.attach F).join B := by
      simp [Block.join,Block.attach,k,union_left_comm,union_comm,
        add_left_comm,add_comm]
    rw [e]
    exact c.join g h

end Core
end Multi
