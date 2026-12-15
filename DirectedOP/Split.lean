import DirectedOP.Model

namespace DirectedOP
variable {V : Type}

/-- The first change from false to true along the chain of prefixes.
No monotonicity is required. -/
theorem firstCrossing (F : List V → Prop) (xs : List V)
    (h₀ : ¬ F []) (h₁ : F xs) :
    ∃ l u r, xs = l ++ u :: r ∧ ¬ F l ∧ F (l ++ [u]) := by
  induction xs generalizing F with
  | nil => exact (h₀ h₁).elim
  | cons v vs ih =>
    by_cases hv : F [v]
    · exact ⟨[], v, vs, rfl, h₀, hv⟩
    · obtain ⟨l, u, r, h, hl, hu⟩ := ih (fun p => F (v :: p)) hv h₁
      exact ⟨v :: l, u, r, by rw [h]; rfl, hl, hu⟩

variable (I : Instance V) [DecidableEq V]

/-- The quota algorithm needs to handle only simple comparison paths
with distinct endpoints, even when the input walk is closed. -/
theorem split_half (s t : V) (xs : List V) (hp : Proper s t xs)
    (hd : 2 * reward I s t [] < reward I s t xs) :
    ∃ l u r, xs = l ++ u :: r ∧ u ≠ s ∧ u ≠ t ∧
      (route s u l).Nodup ∧ (route u t r).Nodup ∧
      reward I s t xs ≤ 2 * reward I s u l ∧
      reward I s t xs ≤ 2 * reward I u t r := by
  let F := fun p : List V => reward I s t xs ≤ 2 * value I (s :: p)
  have h₀ : ¬ F [] := by
    have h : value I [s] ≤ reward I s t [] := by
      apply value_mono
      simp [route]
    unfold F
    grind
  have h₁ : F xs := by
    have h : reward I s t xs ≤ value I (s :: xs) + reward I s t [] := by
      apply value_cover
      intro v
      simp only [route, List.nil_append, List.mem_cons, List.mem_append]
      grind
    unfold F
    grind
  obtain ⟨l, u, r, heq, hlo, hhi⟩ := firstCrossing F xs h₀ h₁
  unfold F at hlo hhi
  subst xs
  obtain ⟨hn, hs, ht⟩ := hp
  rw [List.nodup_append] at hn
  simp only [List.nodup_cons] at hn
  simp only [List.mem_append, List.mem_cons, not_or] at hs ht
  have hu : u ∉ l := fun h => (hn.2.2 u h u (.head _)) rfl
  have hus : u ≠ s := Ne.symm hs.2.1
  have hut : u ≠ t := Ne.symm ht.2.1
  refine ⟨l, u, r, rfl, hus, hut, ?_, ?_, hhi, ?_⟩
  · exact proper_path hus.symm ⟨hn.1, hs.1, hu⟩
  · exact proper_path hut ⟨hn.2.1.2, hn.2.1.1, ht.2.2⟩
  · have h : reward I s t (l ++ u :: r) ≤ value I (s :: l) + reward I u t r := by
      apply value_cover
      intro v
      simp only [route, List.mem_cons, List.mem_append]
      grind
    grind

/-- A candidate is an internal list. We keep the incumbent on ties. -/
def best (s t : V) (B : Rat) : List (List V) → List V
  | [] => []
  | p :: ps =>
    let old := best s t B ps
    if length I s t p ≤ B ∧ reward I s t old < reward I s t p then p else old

theorem best_spec (s t : V) (B : Rat) (hB : I.d s t ≤ B) (ps : List (List V)) :
    length I s t (best I s t B ps) ≤ B ∧
    ∀ p ∈ ([] :: ps), length I s t p ≤ B →
      reward I s t p ≤ reward I s t (best I s t B ps) := by
  induction ps with
  | nil =>
    refine ⟨hB, ?_⟩
    intro p h _
    simp at h
    subst p
    exact Rat.le_refl
  | cons x xs ih =>
    obtain ⟨hlen, hbest⟩ := ih
    simp only [best]
    split
    · rename_i h
      refine ⟨h.1, ?_⟩
      intro p hp hfeas
      by_cases hx : p = x
      · subst p; exact Rat.le_refl
      · have hmem : p ∈ ([] :: xs) := by
          simp only [List.mem_cons] at hp ⊢
          grind
        exact Rat.le_trans (hbest p hmem hfeas) (Rat.le_of_lt h.2)
    · rename_i h
      refine ⟨hlen, ?_⟩
      intro p hp hfeas
      by_cases hx : p = x
      · subst p; grind
      · apply hbest p _ hfeas
        simp only [List.mem_cons] at hp ⊢
        grind

end DirectedOP
