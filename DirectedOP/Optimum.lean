import DirectedOP.Split

namespace DirectedOP
variable {V : Type}

/-- A finite domain for the mathematical optimum. This reference enumeration
is NOT called by the approximation algorithm. -/
def words (vs : List V) : Nat → List (List V)
  | 0 => [[]]
  | n+1 =>
    let rest := words vs n
    [] :: vs.flatMap (fun v => rest.map (v :: ·))

theorem word_mem (vs xs : List V) (n : Nat) (all : ∀ x, x ∈ vs)
    (h : xs.length ≤ n) : xs ∈ words vs n := by
  induction n generalizing xs with
  | zero =>
    have : xs = [] := by simpa using h
    subst xs; simp [words]
  | succ n ih =>
    cases xs with
    | nil => simp [words]
    | cons x xs =>
      rw [words]
      exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr
        ⟨x, all x, List.mem_map.mpr ⟨xs, ih xs (by simpa using h), rfl⟩⟩)

theorem nodup_bound [DecidableEq V] (xs vs : List V)
    (hn : xs.Nodup) (hs : xs ⊆ vs) : xs.length ≤ vs.length := by
  induction xs generalizing vs with
  | nil => simp
  | cons x xs ih =>
    rw [List.nodup_cons] at hn
    have hx : x ∈ vs := hs (.head _)
    have sub : xs ⊆ vs.erase x := by
      intro v hv
      have hne : v ≠ x := by rintro rfl; exact hn.1 hv
      exact (List.mem_erase_of_ne hne).mpr (hs (.tail _ hv))
    have := ih (vs.erase x) hn.2 sub
    rw [List.length_erase_of_mem hx] at this
    have hp : 0 < vs.length := List.length_pos_of_mem hx
    simp only [List.length_cons]
    omega

variable (I : Instance V) [DecidableEq V]

def allWords := words I.vertices I.vertices.length

theorem simple_mem (xs : List V) (h : xs.Nodup) : xs ∈ allWords I :=
  word_mem _ xs _ I.complete (nodup_bound xs _ h (fun {v} _ => I.complete v))

def optimum (s t : V) (B : Rat) : Rat :=
  reward I s t (best I s t B (allWords I))

/-- This value is attained and dominates every feasible walk, even with
unboundedly many repeated vertices. -/
theorem optimum_spec (s t : V) (B : Rat) (hB : I.d s t ≤ B) :
    (∃ p, length I s t p ≤ B ∧ reward I s t p = optimum I s t B) ∧
    (∀ p, length I s t p ≤ B → reward I s t p ≤ optimum I s t B) := by
  obtain ⟨h, hbest⟩ := best_spec I s t B hB (allWords I)
  refine ⟨⟨_, h, rfl⟩, ?_⟩
  intro p hp
  apply Rat.le_trans (tidy_reward I s t p)
  exact hbest _ (.tail _ (simple_mem I _ (tidy_proper s t p).1))
    (Rat.le_trans (shortcut_length I s t (tidy_sublist s t p)) hp)

end DirectedOP
