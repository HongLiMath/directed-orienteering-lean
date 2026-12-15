import DirectedOP.Optimum

/-!
The one-sided excess problem. We keep the unit H in the data, so H = 0
does not need division. A word earns its internal labels only. A comparison
word of cost at most H may contain both endpoint labels.
-/
namespace DirectedOP
variable {V : Type} (I : Instance V)

def reweight (a : V) : Instance V where
  vertices := I.vertices
  once := I.once
  complete := I.complete
  d u v := I.d a u + I.d u v - I.d a v
  diag u := by have := I.diag u; grind
  nonneg u v := by have := I.triangle a u v; grind
  triangle u v z := by have := I.triangle u v z; grind
  w := I.w
  positive := I.positive

theorem reweight_root (a u : V) : (reweight I a).d a u = 0 := by
  change I.d a a + I.d a u - I.d a u = _
  have := I.diag a
  grind

theorem reweight_length (a u v : V) (xs : List V) :
    length (reweight I a) u v xs =
      I.d a u + length I u v xs - I.d a v := by
  induction xs generalizing u with
  | nil => rfl
  | cons x xs ih =>
    rw [length, ih, length]
    change (I.d a u + I.d u x - I.d a x) + _ = _
    grind

theorem reweight_excess (a b : V) (xs : List V) :
    length (reweight I a) a b xs = length I a b xs - I.d a b := by
  rw [reweight_length, I.diag]
  grind

theorem endpoint_copies (a b : V) (xs : List V) :
    length I a b (route a b xs) = length I a b xs := by
  unfold route
  rw [length, join_length, length, I.diag, I.diag]
  grind

variable [DecidableEq V]

theorem reweight_value (a : V) (xs : List V) :
    value (reweight I a) xs = value I xs := by
  suffices ∀ vs, collect (reweight I a) xs vs = collect I xs vs from this _
  intro vs
  induction vs with
  | nil => rfl
  | cons x vs ih =>
    rw [collect, collect, ih]
    rfl

theorem collect_nonneg (xs vs : List V) : 0 ≤ collect I xs vs := by
  induction vs with
  | nil => exact Rat.le_refl
  | cons x vs ih =>
    rw [collect]
    have := I.positive x
    split <;> grind

theorem value_nonneg (xs : List V) : 0 ≤ value I xs := collect_nonneg I _ _

theorem reward_nonneg (a b : V) (xs : List V) : 0 ≤ reward I a b xs :=
  value_nonneg I _

theorem internal_le (a b : V) (xs : List V) :
    value I xs ≤ reward I a b xs := by
  apply value_mono
  intro v hv
  simp [route, hv]

abbrev SideSolver (V : Type) := Instance V → V → V → Rat → List V

/-- A local guarantee stated on the actual output, before quantifying
over the competitor. All gains are on the internal labels. -/
def SideCorrect (f : SideSolver V) : Prop :=
  ∀ (J : Instance V) (a b : V) (h : Rat), 0 ≤ h →
    (∀ x, J.d a x = 0) →
    let q := f J a b h
    length J a b q ≤ 2*h ∧
    ∀ xs, length J a b xs ≤ h → value J xs ≤ 600 * value J q

def side (f : SideSolver V) (a b : V) (h : Rat) := f (reweight I a) a b h

theorem side_spec {f : SideSolver V} (hf : SideCorrect f) (a b : V) (h : Rat)
    {xs : List V} (hxs : length I a b xs ≤ I.d a b + h) :
    length I a b (side I f a b h) ≤ I.d a b + 2*h ∧
    reward I a b xs ≤ 600 * reward I a b (side I f a b h) := by
  have hh : 0 ≤ h := by have := direct_le I a b xs; grind
  obtain ⟨hc, hp⟩ := hf (reweight I a) a b h hh (reweight_root I a)
  have hu := hp (route a b xs) (by rw [reweight_excess, endpoint_copies]; grind)
  rw [reweight_value, reweight_value] at hu
  rw [reweight_excess] at hc
  unfold side
  refine ⟨by grind, ?_⟩
  have hv := internal_le I a b (f (reweight I a) a b h)
  change value I (route a b xs) ≤ _
  grind

def allowance (s v t : V) (B : Rat) := (B - I.d s v - I.d v t) / 2

omit [DecidableEq V] in
theorem allowance_eq (s v t : V) (B : Rat) :
    allowance I s v t B * 2 = B - I.d s v - I.d v t :=
  Rat.div_mul_cancel (by decide)

def guesses (f : SideSolver V) (s t : V) (B : Rat) : List (List V) :=
  I.vertices.flatMap fun v =>
    let h := allowance I s v t B
    if 0 ≤ h then [side I f s v h ++ [v], v :: side I f v t h] else []

def algorithm (f : SideSolver V) (s t : V) (B : Rat) : List V :=
  best I s t B (guesses I f s t B)

omit [DecidableEq V] in
theorem two_sides (s v t : V) (B : Rat) (l r : List V)
    (h : length I s t (l ++ v :: r) ≤ B) :
    let H := allowance I s v t B
    0 ≤ H ∧
    (length I s v l ≤ I.d s v + H ∨ length I v t r ≤ I.d v t + H) := by
  rw [join_length] at h
  have hl := direct_le I s v l
  have hr := direct_le I v t r
  have := allowance_eq I s v t B
  grind

omit [DecidableEq V] in
theorem left_budget (s v t : V) (B : Rat) (l : List V)
    (h : length I s v l ≤ I.d s v + 2*allowance I s v t B) :
    length I s t (l ++ [v]) ≤ B := by
  rw [join_length, length]
  have := allowance_eq I s v t B
  grind

omit [DecidableEq V] in
theorem right_budget (s v t : V) (B : Rat) (r : List V)
    (h : length I v t r ≤ I.d v t + 2*allowance I s v t B) :
    length I s t (v :: r) ≤ B := by
  rw [length]
  have := allowance_eq I s v t B
  grind


omit [DecidableEq V] in
theorem guess_members (f : SideSolver V) (s v t : V) (B : Rat)
    (h : 0 ≤ allowance I s v t B) :
    (side I f s v (allowance I s v t B) ++ [v]) ∈ guesses I f s t B ∧
    (v :: side I f v t (allowance I s v t B)) ∈ guesses I f s t B := by
  constructor <;> apply List.mem_flatMap.mpr <;> exact ⟨v, I.complete v, by simp [h]⟩

theorem algorithm_every_walk {f : SideSolver V} (hf : SideCorrect f)
    (s t : V) (B : Rat) (hb : I.d s t ≤ B) :
    let z := algorithm I f s t B
    length I s t z ≤ B ∧ ∀ o, length I s t o ≤ B →
      reward I s t o ≤ 1200 * reward I s t z := by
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
  change reward I s t o ≤ 1200 * reward I s t z
  by_cases hd : 2 * reward I s t [] < reward I s t p
  · obtain ⟨l, v, r, he, _, _, _, _, hL, hR⟩ := split_half I s t p (tidy_proper s t o) hd
    rw [he] at hlen
    obtain ⟨hh, hside⟩ := two_sides I s v t B l r hlen
    obtain ⟨ml,mr⟩ := guess_members I f s v t B hh
    rcases hside with hl | hr
    · obtain ⟨hc, hg⟩ := side_spec I hf s v _ hl
      have hmax := hb'.2 _ (.tail _ ml) (left_budget I s v t B _ hc)
      have hp := append_reward I s v t (side I f s v (allowance I s v t B))
      grind
    · obtain ⟨hc, hg⟩ := side_spec I hf v t _ hr
      have hmax := hb'.2 _ (.tail _ mr) (right_budget I s v t B _ hc)
      have hp := prepend_reward I s v t (side I f v t (allowance I s v t B))
      grind
  · have hbase := hb'.2 [] (.head _) hb
    have := reward_nonneg I s t z
    grind

theorem metric_reduction {f : SideSolver V} (hf : SideCorrect f) (s t : V)
    (B : Rat) (hb : I.d s t ≤ B) :
    length I s t (algorithm I f s t B) ≤ B ∧
    optimum I s t B ≤ 1200 * reward I s t (algorithm I f s t B) := by
  obtain ⟨ho, hcmp⟩ := algorithm_every_walk I hf s t B hb
  obtain ⟨o, h, he⟩ := (optimum_spec I s t B hb).1
  exact ⟨ho, he ▸ hcmp o h⟩

end DirectedOP
