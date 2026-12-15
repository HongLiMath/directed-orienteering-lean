import DirectedOP.Objective
namespace DirectedOP
variable {V : Type} [DecidableEq V]

def labelOrder (J : Instance V) (y : Vec V) :=
  let I : Instance V := {J with w := demand J y, positive := by intro v; unfold demand rect; split <;> grind}
  priceOrder I J.vertices

def rank (J : Instance V) (y : Vec V) (v : V) := (labelOrder J y).idxOf v

theorem index_order (I : Instance V) (vs : List V) (hd : Desc I vs) (x y : V)
    (hx : x ∈ vs) (hy : y ∈ vs) (h : vs.idxOf x ≤ vs.idxOf y) :
    I.w y ≤ I.w x ∧ (x ≠ y → vs.idxOf x < vs.idxOf y) := by
  induction vs with
  | nil => contradiction
  | cons z vs ih =>
    obtain ⟨hh,hd'⟩ := List.pairwise_cons.mp hd
    by_cases h1 : x = z
    · subst x
      by_cases h2 : y = z
      · subst y; exact ⟨Rat.le_refl, by simp⟩
      have hm : y ∈ vs := (List.mem_cons.mp hy).resolve_left h2
      exact ⟨hh _ hm,fun _ => by simp [List.idxOf_cons,beq_eq_false_iff_ne.mpr (Ne.symm h2)]⟩
    · have hm : x ∈ vs := (List.mem_cons.mp hx).resolve_left h1
      by_cases h2 : y = z
      · subst y; simp [List.idxOf_cons,beq_eq_false_iff_ne.mpr (Ne.symm h1)] at h
      · have hm' : y ∈ vs := (List.mem_cons.mp hy).resolve_left h2
        simp [List.idxOf_cons,beq_eq_false_iff_ne.mpr (Ne.symm h1),beq_eq_false_iff_ne.mpr (Ne.symm h2)] at h ⊢
        exact ih hd' hm hm' h

theorem rank_order (J : Instance V) (y : Vec V) (v w : V)
    (h : rank J y v ≤ rank J y w) :
    demand J y w ≤ demand J y v ∧ (v ≠ w → rank J y v < rank J y w) := by
  let I : Instance V := {J with w := demand J y, positive := by intro u; unfold demand rect; split <;> grind}
  obtain ⟨hd,hp⟩ := price_order_spec I J.vertices
  exact index_order I _ hd v w (hp.mem_iff.mpr (J.complete _)) (hp.mem_iff.mpr (J.complete _)) h

def anchorOf (J : Instance V) (y : Vec V) (q : Circle V) :=
  (lightest (rank J y) q.labels).getD q.base

theorem anchor_spec (J : Instance V) (y : Vec V) (q : Circle V) :
    anchorOf J y q ∈ q.labels ∧ ∀ v ∈ q.labels, rank J y (anchorOf J y q) ≤ rank J y v := by
  unfold anchorOf
  cases h : lightest (rank J y) q.labels with
  | none =>
    have := (lightest_none _ _).mp h
    contradiction
  | some z => exact lightest_spec _ h

theorem anchor_valid (J : Instance V) (y : Vec V) : IsAnchor (anchorOf J y) :=
  fun q => (anchor_spec J y q).1

theorem earlier (J : Instance V) (y : Vec V) (q : Circle V) {v : V}
    (hv : v ∈ tailSet (anchorOf J y) q) :
    demand J y v ≤ demand J y (anchorOf J y q) ∧
    rank J y (anchorOf J y q) < rank J y v := by
  obtain ⟨hm,hne⟩ := (mem_tail _ _ _).mp hv
  have h := rank_order J y _ _ ((anchor_spec J y q).2 v hm)
  exact ⟨h.1,h.2 (Ne.symm hne)⟩

end DirectedOP
