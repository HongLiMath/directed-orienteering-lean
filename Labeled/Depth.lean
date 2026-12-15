import Growth.Cover
/-! Rank classes for the witness flow. Only membership among the
anchored sets is relevant. Equal cardinalities are broken by a list
over at most as many distinct signatures as there are vertices. -/
open Finset
open scoped Classical
noncomputable section
namespace Multi.Core
open PathTSP.Exact
variable {X I : Type} [Fintype X] [DecidableEq X] [DecidableEq I]
  {C : Core X I} {u v : X} {S T : Finset X} {i : I}
  {H : Finset (Block X)} {A : Block X}

def profile (C : Core X I) (x : X) :=
  C.index.filter fun i => (C.depots ∩ C.part i).Nonempty ∧ x ∈ C.part i
def profiles (C : Core X I) := (univ.image C.profile).toList
def depth (C : Core X I) (x : X) :=
  (C.profile x).card * C.profiles.length + C.profiles.idxOf (C.profile x)

theorem listed (C : Core X I) (x : X) : C.profile x ∈ C.profiles := by
  rw [profiles,mem_toList]
  exact mem_image_of_mem _ (mem_univ x)

theorem depth_lt (h : (C.profile u).card < (C.profile v).card) :
    C.depth u < C.depth v := by
  have k := Nat.mul_le_mul_right C.profiles.length (Nat.succ_le_of_lt h)
  rw [Nat.succ_mul] at k
  have a := List.idxOf_lt_length_iff.mpr (C.listed u)
  unfold depth
  omega

theorem same_depth : C.depth u = C.depth v ↔ C.profile u = C.profile v := by
  constructor
  · intro e
    have k := le_antisymm (le_of_not_gt fun h => (depth_lt h).ne e.symm)
      (le_of_not_gt fun h => (depth_lt h).ne e)
    apply (List.idxOf_inj (C.listed u) (C.listed v)).mp
    rw [depth,depth,k] at e
    exact Nat.add_left_cancel e
  intro m
  rw [depth,depth,m]

theorem depth_mono (h : C.profile u ⊆ C.profile v) : C.depth u ≤ C.depth v := by
  rcases (card_le_card h).eq_or_lt with k|k
  · exact (same_depth.mpr (eq_of_subset_of_card_le h k.ge)).le
  exact (depth_lt k).le

theorem Local.equal (j : C.Local S) (k : u ∈ S) (l : v ∈ S) :
    C.depth u = C.depth v := by
  apply same_depth.mpr
  ext i
  simp only [profile,mem_filter]
  exact ⟨fun h => ⟨h.1,h.2.1,(j.2 _ h.1 h.2.1 _ k _ l).mp h.2.2⟩,
    fun h => ⟨h.1,h.2.1,(j.2 _ h.1 h.2.1 _ k _ l).mpr h.2.2⟩⟩

theorem local_of_equal (s : S ⊆ C.clients) (k : ∀ u ∈ S, ∀ v ∈ S, C.depth u = C.depth v) :
    C.Local S := by
  refine ⟨s,fun i m j u a v b => ?_⟩
  have z : i ∈ C.profile u ↔ i ∈ C.profile v := by rw [same_depth.mp (k u a v b)]
  simpa [profile,m,j] using z

theorem Sound.layer (a : C.Sound) (u : X) :
    (∀ v, C.depth u ≤ C.depth v) ∨
    ∃ i ∈ C.index, (C.depots ∩ C.part i).Nonempty ∧
      (∀ v, C.depth v = C.depth u → v ∈ C.part i) ∧
      ∀ v ∈ C.part i, C.depth u ≤ C.depth v := by
  by_cases m : (C.profile u).Nonempty
  swap
  · exact .inl fun v => depth_mono (by rw [not_nonempty_iff_eq_empty.mp m]; exact empty_subset _)
  obtain ⟨i,p,q⟩ := exists_min_image _ (fun i => (C.part i).card) m
  obtain ⟨k,f,g⟩ := mem_filter.mp p
  refine .inr ⟨i,k,f,fun v e => ?_,fun v t => depth_mono ?_⟩
  · rw [← same_depth.mp e] at p
    exact (mem_filter.mp p).2.2
  intro j b
  obtain ⟨l,r,d⟩ := mem_filter.mp b
  have z : C.part i ⊆ C.part j := by
    rcases a.nested _ k _ l ⟨u,mem_inter.mpr ⟨g,d⟩⟩ with y|y
    · exact y
    exact (eq_of_subset_of_card_le y (q j b)).ge
  exact mem_filter.mpr ⟨l,r,z t⟩

end Multi.Core
