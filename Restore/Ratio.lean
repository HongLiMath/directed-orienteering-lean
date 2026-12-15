import Restore.Main

/-!
The very same output satisfies the unrounded bound 112000/97.
Keep all constants integral in the inequalities, including at zero prize.
The auxiliary statements below use the original definitions of the algorithm.
-/

namespace DirectedOP.Precise
variable {V : Type} [DecidableEq V] (I : Instance V)

def SideCorrect (f : SideSolver V) : Prop :=
  ∀ (J : Instance V) (a b : V) (h : Rat), 0 ≤ h →
    (∀ x, J.d a x = 0) →
    let q := f J a b h
    length J a b q ≤ 2*h ∧
    ∀ xs, length J a b xs ≤ h → 97 * value J xs ≤ 56000 * value J q

theorem tight_extract {g : TableSolver V} (hg : TableCorrect g) :
    SideCorrect (extract g) := by
  intro J a b H hH ha
  let R := g J a b H
  let z := extract g J a b H
  obtain ⟨hr,hm,he,hcov⟩ := hg J a b H hH ha
  obtain ⟨hc,hmax⟩ := select_spec J a b H (by rw [ha]; grind)
    (R.flatMap (fun r => pieces r.path))
  refine ⟨hc,?_⟩
  intro o ho
  have hA := value_nonneg J z
  have hup : dot J.w (Row.hits R) J.vertices ≤ (Row.mass R + Row.expense R)*value J z := by
    apply Row.upper
    intro r h
    obtain ⟨hw,hen,hel,hlen,_⟩ := hr r h
    exact ⟨hw, pieces_bound J a b hH ha hen hel hlen hA
      (fun p hp => hmax p (List.mem_flatMap.mpr ⟨r,h,hp⟩))⟩
  have hbudget : Row.mass R + Row.expense R ≤ 560 := by
    change Row.mass R = 16 at hm
    change Row.expense R ≤ 544 at he
    grind
  have hu := Rat.mul_le_mul_of_nonneg_right hbudget hA
  have hlow : 97 * value J o ≤ 100 * dot J.w (Row.hits R) J.vertices := hcov o ho
  change 97 * value J o ≤ 56000 * value J z
  grind

theorem tight_side {f : SideSolver V} (hf : SideCorrect f) (a b : V) (h : Rat)
    {xs : List V} (hxs : length I a b xs ≤ I.d a b + h) :
    length I a b (side I f a b h) ≤ I.d a b + 2*h ∧
    97 * reward I a b xs ≤ 56000 * reward I a b (side I f a b h) := by
  have hh : 0 ≤ h := by have := direct_le I a b xs; grind
  obtain ⟨hc, hp⟩ := hf (reweight I a) a b h hh (reweight_root I a)
  have hu := hp (route a b xs) (by rw [reweight_excess, endpoint_copies]; grind)
  rw [reweight_value, reweight_value] at hu
  rw [reweight_excess] at hc
  unfold side
  refine ⟨by grind, ?_⟩
  have hv := internal_le I a b (f (reweight I a) a b h)
  change 97 * value I (route a b xs) ≤ _
  grind

theorem tight_metric {f : SideSolver V} (hf : SideCorrect f)
    (s t : V) (B : Rat) (hb : I.d s t ≤ B) :
    let z := algorithm I f s t B
    length I s t z ≤ B ∧ ∀ o, length I s t o ≤ B →
      97 * reward I s t o ≤ 112000 * reward I s t z := by
  let z := algorithm I f s t B
  have hb' : length I s t z ≤ B ∧
      ∀ p ∈ ([] :: guesses I f s t B), length I s t p ≤ B →
           reward I s t p ≤ reward I s t z :=
    best_spec I s t B hb _
  refine ⟨hb'.1, ?_⟩
  intro o ho
  let p := tidy s t o
  have hlen : length I s t p ≤ B := Rat.le_trans (shortcut_length I s t (tidy_sublist s t o)) ho
  have hval : reward I s t o ≤ reward I s t p := tidy_reward I s t o
  change 97 * reward I s t o ≤ 112000 * reward I s t z
  by_cases hd : 2 * reward I s t [] < reward I s t p
  · obtain ⟨l, v, r, he, _, _, _, _, hL, hR⟩ := split_half I s t p (tidy_proper s t o) hd
    rw [he] at hlen
    obtain ⟨hh, hside⟩ := two_sides I s v t B l r hlen
    obtain ⟨ml,mr⟩ := guess_members I f s v t B hh
    rcases hside with hl | hr
    · obtain ⟨hc, hg⟩ := tight_side I hf s v _ hl
      have hmax := hb'.2 _ (.tail _ ml) (left_budget I s v t B _ hc)
      have hp := append_reward I s v t (side I f s v (allowance I s v t B))
      grind
    · obtain ⟨hc, hg⟩ := tight_side I hf v t _ hr
      have hmax := hb'.2 _ (.tail _ mr) (right_budget I s v t B _ hc)
      have hp := prepend_reward I s v t (side I f v t (allowance I s v t B))
      grind
  · have hbase := hb'.2 [] (.head _) hb
    have := reward_nonneg I s t z
    grind

variable (G : Graph V)
open Graph

theorem tight_run {f : SideSolver V} (hf : SideCorrect f)
    (s t : V) (B : Rat) (hb : 0 ≤ B) {xs : List V}
    (hz : G.run f s t B hb = some xs) :
    G.feasible s t B xs ∧ ∀ o, G.feasible s t B o →
      97 * G.gain s t o ≤ 112000 * G.gain s t xs := by
  let I := G.closure B hb
  let z := algorithm I f s t B
  have h : I.d s t ≤ B := by
    apply Classical.byContradiction
    intro h
    have hn := (G.run_none_iff f s t B hb).mpr (mt (G.feasible_dist hb s t).mp h)
    rw [hz] at hn
    contradiction
  have he : G.run f s t B hb = some (expand (G.allPairs B) s t z) := by
    unfold run
    dsimp only
    rw [if_pos (show (lookup s t (G.allPairs B)).1 ≤ B from h)]
    rfl
  rw [he] at hz
  cases Option.some.inj hz
  obtain ⟨hc,hp⟩ := tight_metric I hf s t B h
  refine ⟨(G.feasible_iff hb).mpr ?_, ?_⟩
  · rw [G.expand_cost hb]
    exact hc
  · intro o ho
    have hcomp := hp o (Rat.le_trans (G.closure_length hb s t o) ((G.feasible_iff hb).mp ho))
    rw [G.gain_eq hb s t o]
    exact Rat.le_trans hcomp (Rat.mul_le_mul_of_nonneg_left (G.expand_gain hb (G.allPairs B) s t z) (by decide))


end DirectedOP.Precise

namespace DirectedOP
variable {V : Type} [DecidableEq V]

/-- No change to the algorithm, only an exact accounting of its guarantee. -/
theorem directed_ratio (G : Graph V) (s t : V) (B : ℚ) (hb : 0 ≤ B) :
    match directed1200 G s t B hb with
    | none => ¬ ∃ o, G.feasible s t B o
    | some xs => G.feasible s t B xs ∧
        ∀ o, G.feasible s t B o → 97 * G.gain s t o ≤ 112000 * G.gain s t xs := by
  cases h : directed1200 G s t B hb with
  | none => exact (directed_none G s t B hb).mp h
  | some xs =>
    have ht : ToursCorrect (MD.tours (V:=V) (Multi.fromCore (Multi.fromCover Multi.subtour))) :=
      MD.tours_ok (Multi.fromCore_ok (Multi.fromCover_ok Multi.subtour_ok))
    exact Precise.tight_run G
      (Precise.tight_extract (tables_correct (connect_spec Compress.compact_preserves ht)))
      s t B hb h

end DirectedOP
