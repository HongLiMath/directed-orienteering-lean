import Growth.Flood
/-! Local connectivity and legality of a selected group. -/
open Finset
open scoped Classical
noncomputable section
namespace Multi
variable {X I : Type} [Fintype X] [DecidableEq X] [DecidableEq I]
  {C : Core X I} {F G : Finset (Block X)} {S T : Finset X} {x : X} {a b : Copies X}

def pool (F : Finset (Block X)) := ∑ A ∈ F, A.arcs

structure Held (C : Core X I) (F : Finset (Block X)) (S : Finset X) (z : Copies X) : Prop where
  net : Network C.flow S z
  have_all : ∀ A ∈ F, (S ∩ A.nodes).Nonempty → C.Ready A ∧ A.nodes ⊆ S ∧
    ∀ T, hits A.arcs T ≤ hits z T

omit [DecidableEq I] in
theorem Held.add (f : Held C F S a) (g : Held C G S b) : Held C (F ∪ G) S (a+b) := by
  refine ⟨f.net.add g.net,?_⟩
  intro A m h
  rcases mem_union.mp m with j|j
  · obtain ⟨i,k,y⟩ := f.have_all A j h
    exact ⟨i,k,fun T => by rw [hits_add];exact (y T).trans (le_add_of_nonneg_right (hits_nn ..))⟩
  obtain ⟨i,k,y⟩ := g.have_all A j h
  exact ⟨i,k,fun T => by rw [hits_add];exact (y T).trans (le_add_of_nonneg_left (hits_nn ..))⟩

omit [DecidableEq I] in
theorem Held.some (f : ∀ A ∈ F, C.Ready A) (h : Whole F S) : Held C F S (pool (touch F S)) := by
  constructor
  · exact Network.sum fun A m => ((f _ (mem_filter.mp m).1).net.larger (h.contains m))
  intro A m i
  exact ⟨f _ m,h A m i,fun T => hits_part Block.arcs
    (show A ∈ touch F S from mem_filter.mpr ⟨m,i⟩) T⟩

theorem Held.all (f : ∀ A ∈ F, C.Ready A) : Held C F univ (pool F) := by
  have h := Held.some f (whole_all F)
  rwa [touch_all (fun A i => (f _ i).nonempty)] at h

omit [DecidableEq I] in
theorem Held.closed (f : Held C F S a) (h : hits a T < 1) : Whole F (S ∩ T) := by
  rintro A m ⟨u,i⟩
  obtain ⟨j,b⟩ := mem_inter.mp i
  obtain ⟨g,k⟩ := mem_inter.mp j
  obtain ⟨p,t,d⟩ := f.have_all A m ⟨u,mem_inter.mpr ⟨g,b⟩⟩
  apply subset_inter t
  intro v w
  by_contra r
  exact h.not_ge ((p.joins.link w b T r k).trans (d T))

theorem Held.component (f : Held C F (reach F x) a) (i : reach F x ⊆ C.clients) :
    C.Ready ⟨reach F x,a⟩ := by
  refine ⟨⟨x,own F x⟩,⟨i,?_⟩,f.net,?_⟩
  · intro j p d u m v n
    have k : Whole F (reach F x ∩ C.part j) := by
      rintro A b ⟨w,h⟩
      obtain ⟨g,t⟩ := mem_inter.mp h
      obtain ⟨q,r⟩ := mem_inter.mp g
      obtain ⟨z,s,_⟩ := f.have_all A b ⟨w,mem_inter.mpr ⟨q,t⟩⟩
      exact subset_inter s fun y e => (z.internal.2 j p d y e w t).mpr r
    have l (y) (b : y ∈ reach F x) : x ∈ C.part j ↔ y ∈ C.part j := by
      simpa only [mem_inter,own F x,b,true_and] using same_whole b k
    exact (l _ m).symm.trans (l _ n)
  rintro T ⟨u,m⟩ ⟨v,n⟩
  by_contra! k
  obtain ⟨b,t⟩ := mem_sdiff.mp m
  obtain ⟨g,c⟩ := mem_inter.mp n
  have w := f.closed k
  have j : v ∈ reach F u := by rw [same_reach b];exact g
  exact t (mem_inter.mp ((same_whole j w).mpr (mem_inter.mpr ⟨g,c⟩))).2

end Multi
