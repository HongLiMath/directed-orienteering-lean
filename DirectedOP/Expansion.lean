import DirectedOP.Closure

namespace DirectedOP.Graph
variable {V : Type} [DecidableEq V] (G : Graph V)

def expand (R : Table V) (s t : V) : List V → List V
  | [] => (lookup s t R).2
  | x::xs => (lookup s x R).2 ++ x :: expand R x t xs

theorem expand_contains (R : Table V) (s t : V) (xs : List V) :
    ∀ v ∈ xs, v ∈ expand R s t xs := by
  induction xs generalizing s with
  | nil => simp
  | cons x xs ih =>
    intro v hv
    rw [expand]
    apply List.mem_append_right
    rcases List.mem_cons.mp hv with rfl|hs
    · exact .head _
    · exact .tail _ (ih x v hs)

theorem expand_cost {B : Rat} (hb : 0 ≤ B) (s t : V) (xs : List V) :
    G.cost (B+1) s t (expand (G.allPairs B) s t xs) =
    length (G.closure B hb) s t xs := by
  induction xs generalizing s with
  | nil => exact G.witness_cost B s t
  | cons x xs ih =>
    rw [expand,join,ih,length]
    exact congrArg (· + _) (G.witness_cost B s x)

theorem expand_size (B : Rat) (s t : V) (xs : List V) :
    (expand (G.allPairs B) s t xs).length + 1 ≤
      (G.vertices.length+1) * (xs.length+1) := by
  induction xs generalizing s with
  | nil =>
    simp only [List.length_nil, Nat.zero_add, Nat.mul_one]
    exact Nat.succ_le_succ (G.witness_size B s t)
  | cons x xs ih =>
    rw [expand,List.length_append,List.length_cons,List.length_cons,Nat.mul_succ]
    have h : (lookup s x (G.allPairs B)).2.length ≤ G.vertices.length := G.witness_size B s x
    have := ih x
    omega

/-- The reward function uses only the vertex list and prizes. -/
def gain (s t : V) (xs : List V) : Rat :=
  (G.vertices.map fun v => if v ∈ route s t xs then G.w v else 0).sum

theorem gain_eq {B : Rat} (hb : 0 ≤ B) (s t : V) (xs : List V) :
    G.gain s t xs = reward (G.closure B hb) s t xs := by
  suffices ∀ vs : List V, (vs.map fun v => if v ∈ route s t xs then G.w v else 0).sum =
      collect (G.closure B hb) (route s t xs) vs from this _
  intro vs
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    rw [List.map_cons,List.sum_cons,collect,ih]
    rfl

theorem expand_gain {B : Rat} (hb : 0 ≤ B) (R : Table V) (s t : V) (xs : List V) :
    reward (G.closure B hb) s t xs ≤ G.gain s t (expand R s t xs) := by
  rw [G.gain_eq hb]
  apply value_mono
  intro v hv
  simp only [route,List.mem_cons,List.mem_append] at *
  have h := expand_contains R s t xs v
  grind

/-- Compute the table once and use the same table for distances and expansion. -/
def run (f : SideSolver V) (s t : V) (B : Rat) (hb : 0 ≤ B) : Option (List V) :=
  let R := G.allPairs B
  if (lookup s t R).1 ≤ B then
    let I : Instance V := { G.closure B hb with d := fun x y => (lookup x y R).1 }
    some (expand R s t (algorithm I f s t B))
  else none

theorem run_none_iff (f : SideSolver V) (s t : V) (B : Rat) (hb : 0 ≤ B) :
    G.run f s t B hb = none ↔ ¬ ∃ o, G.feasible s t B o := by
  rw [G.feasible_dist hb]
  simp only [run,dist]
  split <;> simp_all

theorem run_spec {f : SideSolver V} (hf : SideCorrect f)
    (s t : V) (B : Rat) (hb : 0 ≤ B) {xs : List V}
    (hz : G.run f s t B hb = some xs) :
    G.feasible s t B xs ∧ ∀ o, G.feasible s t B o →
      G.gain s t o ≤ 1200 * G.gain s t xs := by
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
  obtain ⟨hc,hp⟩ := algorithm_every_walk I hf s t B h
  refine ⟨(G.feasible_iff hb).mpr ?_, ?_⟩
  · rw [G.expand_cost hb]
    exact hc
  · intro o ho
    have hcomp := hp o (Rat.le_trans (G.closure_length hb s t o) ((G.feasible_iff hb).mp ho))
    rw [G.gain_eq hb s t o]
    have hg := G.expand_gain hb (G.allPairs B) s t z
    exact Rat.le_trans hcomp (Rat.mul_le_mul_of_nonneg_left hg (by decide))

end DirectedOP.Graph
