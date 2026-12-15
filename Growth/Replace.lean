import Growth.Boost
open Finset
open scoped Classical
noncomputable section
namespace Multi
variable {X I : Type} [Fintype X] [DecidableEq X] [DecidableEq I]
  {H F : Finset (Block X)} {S : Finset X} {A D : Block X}

omit [Fintype X] in
theorem Separate.rest (d : Separate H) (k : F ⊆ H) :
    Disjoint (area F) (area (H \ F)) := by
  apply disjoint_left.mpr
  intro v i j
  obtain ⟨B,b,t⟩ := mem_biUnion.mp i
  obtain ⟨E,e,p⟩ := mem_biUnion.mp j
  obtain ⟨u,w⟩ := mem_sdiff.mp e
  exact w ((d B (k b) E u ⟨v,mem_inter.mpr ⟨t,p⟩⟩) ▸ b)

namespace Core
variable {C : Core X I}

theorem Packing.change (p : C.Packing H) (k : F ⊆ H) (a : C.Ready A)
    (s : A.nodes ⊆ area F) :
    C.Packing (Insert.insert A (H \ F)) ∧ A ∉ H \ F := by
  have t := Disjoint.mono_left s (p.sep.rest k)
  refine ⟨(p.sub sdiff_subset).insert a t,fun m => ?_⟩
  obtain ⟨v,g⟩ := a.nonempty
  exact disjoint_left.mp t g (in_area m g)

def replace (C : Core X I) (H : Finset (Block X)) (D A : Block X) :=
  C.pad (insert (C.improved H D A) (H \ touch H D.nodes))

theorem Improvement.works (g : Improvement C H D A) (l : C.Light H) :
    C.Ready (C.improved H D A) ∧ (C.improved H D A).nodes ⊆ area (touch H D.nodes) := by
  have p : C.retain ((touch H D.nodes).erase A) D ⊆ touch H D.nodes :=
    Subset.trans (filter_subset ..) (erase_subset ..)
  constructor
  · apply g.d.attach
    intro B i
    obtain ⟨b,m⟩ := mem_filter.mp (p i)
    exact ⟨l.ready _ b,m⟩
  exact union_subset (l.touched g.d.internal.1) (area_mono p)

theorem Improvement.replace_spec (g : Improvement C H D A) (h : C.Sound) (l : C.Light H) :
    C.Light (C.replace H D A) ∧
    C.potential H + (C.floorPay/50)^50 < C.potential (C.replace H D A) := by
  obtain ⟨d,k⟩ := g.works l
  obtain ⟨p,n⟩ := l.change (touch_sub ..) d k
  constructor
  · apply light_pad h p
    intro B b
    rcases mem_insert.mp b with rfl|i
    · exact g.pos h l
    exact l.good _ (mem_sdiff.mp i).1
  refine lt_of_lt_of_le ?_ (potential_mono (C:=C)
    (show insert (C.improved H D A) (H \ touch H D.nodes) ⊆ C.replace H D A from
      subset_union_left))
  have u : C.potential (H \ touch H D.nodes) + C.potential (touch H D.nodes) =
      C.potential H := sum_sdiff (touch_sub ..)
  rw [← u,add_assoc,add_comm (C.potential (H \ touch H D.nodes))]
  unfold potential
  rw [sum_insert n]
  exact add_lt_add_right (g.raised h l) _

end Core
end Multi
