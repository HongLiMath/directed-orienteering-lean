import Growth.Reserve

/-! A finite catalog of local circuits. A previously missed cheap
crossing records a new pair of vertices and one of the initial thresholds. -/
open Finset
open scoped Classical
noncomputable section
namespace Multi.Core
variable {X I : Type} [Fintype X] [DecidableEq X] [DecidableEq I]
  {C : Core X I} {J H U : Finset (Block X)} {A D : Block X} {G : Cover X}

def available (C : Core X I) (J H : Finset (Block X)) (D : Block X) :=
  ∃ A ∈ H, A ∈ J ∧ (D.nodes ∩ A.nodes).Nonempty ∧ C.bounded D A

def marks (C : Core X I) (J U : Finset (Block X)) :=
  (univ ×ˢ (univ ×ˢ J)).filter fun p : X × X × Block X =>
    ∃ D ∈ U, p.1 ∈ D.nodes ∧ p.2.1 ∈ D.nodes ∧ C.cost D.arcs ≤ C.slack p.2.2

theorem marks_cap (C : Core X I) (l : C.Light J) (U : Finset (Block X)) :
    (C.marks J U).card ≤ Fintype.card X ^ 3 := by
  refine (card_le_card (filter_subset ..)).trans ?_
  simp only [card_product,card_univ]
  rw [show Fintype.card X ^ 3 = Fintype.card X * (Fintype.card X * Fintype.card X) by ring]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ l.size)

omit [DecidableEq I] in
theorem mark_extra (C : Core X I) {u v : X} (k : A ∈ J)
    (a : u ∈ D.nodes) (b : v ∈ D.nodes) (g : C.cost D.arcs ≤ C.slack A)
    (n : ∀ B ∈ U, u ∈ B.nodes → v ∈ B.nodes → C.slack A < C.cost B.arcs) :
    (C.marks J U).card < (C.marks J (insert D U)).card := by
  apply card_lt_card
  constructor
  · intro x h
    obtain ⟨j,B,m,r⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨j,B,mem_insert_of_mem m,r⟩
  intro s
  have h : (u,v,A) ∈ C.marks J (insert D U) :=
    mem_filter.mpr ⟨by simp [k],D,mem_insert_self ..,a,b,g⟩
  obtain ⟨B,i,j,m,r⟩ := (mem_filter.mp (s h)).2
  exact (n B i j m).not_ge r

theorem unseen (l : C.Light J) (t : C.Current J U H) (g : C.Good H G) (m : D ∈ G.cycles)
    (n : ∀ A ∈ J, ¬ C.trigger J D A) (r : ¬ C.available J H D) :
    (C.marks J U).card < (C.marks J (insert D U)).card := by
  have d := g.simple _ m
  obtain ⟨A,k,e⟩ := l.rank_witness d.nonempty d.internal.1
  obtain ⟨i,v,p⟩ := mem_filter.mp k
  obtain ⟨a,b⟩ := mem_inter.mp p
  have z : C.cost D.arcs ≤ C.slack A ∧ C.bounded D A := by
    by_contra j
    exact n A i ⟨⟨k,e⟩,t.grows.outside (g.crosses _ m) i,j⟩
  obtain ⟨B,j,f⟩ := t.find (d.internal.1 a)
  have cl : C.locked J U B.nodes := by
    refine (t.tight _ j).resolve_left fun u => ?_
    have eq := l.sep _ i _ u ⟨v,mem_inter.mpr ⟨b,f⟩⟩
    subst A
    exact r ⟨B,j,u,⟨v,p⟩,z.2⟩
  obtain ⟨w,pw⟩ := (t.splits (g.crosses _ m) j ⟨v,mem_inter.mpr ⟨a,f⟩⟩).2
  obtain ⟨E,o,q⟩ := l.rank_witness (t.ready _ j).nonempty (t.ready _ j).internal.1
  have le : C.slack A ≤ C.rank J B.nodes :=
    le_high _ (mem_filter.mpr ⟨i,v,mem_inter.mpr ⟨f,b⟩⟩)
  refine C.mark_extra (mem_filter.mp o).1 a (mem_sdiff.mp pw).1
    (z.1.trans (le.trans q.ge)) ?_
  intro T s t u
  rw [q]
  exact cl T s ⟨⟨v,mem_inter.mpr ⟨t,f⟩⟩,w,mem_sdiff.mpr ⟨u,(mem_sdiff.mp pw).2⟩⟩

end Multi.Core
