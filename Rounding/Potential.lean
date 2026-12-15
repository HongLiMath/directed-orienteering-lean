import BoxLP.Geometry
open Finset
open scoped Classical
noncomputable section
namespace Multi

/-- Remove large gaps in a finite list of potential values. All short differences
are preserved exactly and the new range has length at most K times the count. -/
theorem close_gaps (S : Finset ℝ) {K : ℝ} (p : 0 ≤ K) :
    ∃ f : ℝ → ℝ, (∀ t ∈ S, 0 ≤ f t ∧ f t ≤ S.card*K) ∧
      ∀ t ∈ S, ∀ u ∈ S, u ≤ t → t-u ≤ K → f t - f u = t-u := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases n : S.Nonempty
    case neg =>
      rw [not_nonempty_iff_eq_empty.mp n]
      exact ⟨0,by simp,by simp⟩
    let t := S.max' n
    have m : t ∈ S := max'_mem S n
    let T := S.erase t
    by_cases hT : T.Nonempty
    case neg =>
      have a : ∀ u ∈ S, u = t := fun u k => by
        by_contra h
        exact hT ⟨u,mem_erase.mpr ⟨h,k⟩⟩
      refine ⟨0,fun u _ => ⟨le_rfl,mul_nonneg (Nat.cast_nonneg _) p⟩,?_⟩
      intro v hv w hw _ _
      rw [a v hv,a w hw]
      simp
    let r := T.max' hT
    have j : r ∈ T := max'_mem T hT
    have a : r ≤ t := le_max' S _ (mem_of_mem_erase j)
    obtain ⟨f,g,e⟩ := ih T (erase_ssubset m)
    let b := min K (t-r)
    have bp : 0 ≤ b := le_min p (sub_nonneg.mpr a)
    let h := fun v => if v = t then f r + b else f v
    have eq : (S.card:ℝ) = (T.card:ℝ) + 1 := by
      exact_mod_cast (card_erase_add_one m).symm
    refine ⟨h,fun v hv => ?_,?_⟩
    · by_cases z : v = t
      · rw [show h v = f r + b from if_pos z,eq,add_mul,one_mul]
        exact ⟨add_nonneg (g _ j).1 bp,add_le_add (g _ j).2 (min_le_left ..)⟩
      rw [show h v = f v from if_neg z,eq,add_mul,one_mul]
      have w := g v (mem_erase.mpr ⟨z,hv⟩)
      exact ⟨w.1,by linarith [w.2]⟩
    intro v hv u hu l k
    by_cases z : v = u
    · rw [z,sub_self,sub_self]
    have ut : u ≠ t := (l.lt_of_ne (Ne.symm z)).trans_le (le_max' S v hv) |>.ne
    have iu : u ∈ T := mem_erase.mpr ⟨ut,hu⟩
    by_cases w : v = t
    · rw [w] at k ⊢
      have d : u ≤ r := le_max' T u iu
      have q : b = t-r := min_eq_right (by linarith)
      have o := e r j u iu d (by linarith)
      simp only [h,if_pos rfl,if_neg ut,q]
      linarith
    simp only [h,if_neg w,if_neg ut]
    exact e v (mem_erase.mpr ⟨w,hv⟩) u iu l k

theorem spread {V : Type} [Fintype V] (p : V → ℝ) {K : ℝ} (k : 0 ≤ K) :
    ∃ q : V → ℝ, (∀ i, 0 ≤ q i ∧ q i ≤ Fintype.card V * K) ∧
    ∀ u v, |p u - p v| ≤ K → q u - q v = p u - p v := by
  obtain ⟨f,h,c⟩ := close_gaps (univ.image p) k
  have t (i) := mem_image_of_mem p (mem_univ i)
  refine ⟨fun i => f (p i),fun i => ?_,?_⟩
  · have z := h (p i) (t i)
    have b : (univ.image p).card ≤ Fintype.card V := card_image_le.trans (card_le_univ _)
    exact ⟨z.1,z.2.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast b) k)⟩
  intro u v e
  rcases le_total (p v) (p u) with m|m
  · exact c _ (t u) _ (t v) m ((le_abs_self _).trans e)
  have a := c _ (t v) _ (t u) m (by rw [abs_sub_comm] at e; exact (le_abs_self _).trans e)
  linarith

end Multi
