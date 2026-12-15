import DirectedOP.Graph

namespace DirectedOP.Graph
variable {V : Type} [DecidableEq V] (G : Graph V)

/-- Each row gives all ordered pairs and a path witness per pair. -/
abbrev Cell (V : Type) := Rat × List V
abbrev Table (V : Type) := List ((V × V) × Cell V)

def lookup (s t : V) : Table V → Cell V
  | [] => (0,[])
  | ((i,j),z) :: xs => if s = i ∧ t = j then z else lookup s t xs

def row (s : V) (f : V → V → Cell V) (vs : List V) : Table V :=
  vs.map fun t => ((s,t), f s t)

def materialize (f : V → V → Cell V) : Table V :=
  G.vertices.flatMap fun s => row s f G.vertices

theorem lookup_row (s i t : V) (f : V → V → Cell V) (vs : List V) (R : Table V) :
    lookup s t (row i f vs ++ R) =
      if s = i ∧ t ∈ vs then f s t else lookup s t R := by
  induction vs with
  | nil => simp [row]
  | cons v vs ih =>
    change lookup s t (((i,v),f i v)::(row i f vs ++ R)) = _
    rw [lookup, ih]
    simp only [List.mem_cons]
    split <;> split <;> grind

theorem lookup_materialize (s t : V) (f : V → V → Cell V) :
    lookup s t (G.materialize f) = f s t := by
  suffices ∀ xs : List V, s ∈ xs →
      lookup s t (xs.flatMap fun i => row i f G.vertices) = f s t from this _ (G.complete s)
  intro xs hs
  induction xs with
  | nil => simp at hs
  | cons i xs ih =>
    rw [List.flatMap_cons, lookup_row]
    split
    · rfl
    · have := G.complete t
      exact ih (by grind)

def cheapest (z : Cell V) : List (Cell V) → Cell V
  | [] => z
  | x::xs =>
    let a := cheapest z xs
    if x.1 < a.1 then x else a

omit [DecidableEq V] in
theorem cheapest_spec (z : Cell V) (xs : List (Cell V)) :
    cheapest z xs ∈ z::xs ∧ ∀ a ∈ z::xs, (cheapest z xs).1 ≤ a.1 := by
  induction xs with
  | nil => simp [cheapest]; exact Rat.le_refl
  | cons x xs ih =>
    obtain ⟨hm,ho⟩ := ih
    simp only [cheapest, List.mem_cons] at *
    split <;> refine ⟨by grind, ?_⟩ <;> intro a ha <;>
      by_cases h : a = x
    all_goals try subst a; grind
    all_goals have := ho a (by grind); grind

def direct (m : Rat) (s t : V) : Cell V := (G.weight m s t, [])

def relax (m : Rat) (R : Table V) (s t : V) (x : V) : Cell V :=
  let p := lookup x t R
  (G.weight m s x + p.1, x::p.2)

/-- Bellman--Ford with an explicitly stored previous table. -/
def dp (m : Rat) : Nat → Table V
  | 0 => G.materialize (G.direct m)
  | k+1 =>
    let R := dp m k
    G.materialize fun s t => cheapest (G.direct m s t) (G.vertices.map (G.relax m R s t))

def Spec (m : Rat) (s t : V) (k : Nat) (z : Cell V) : Prop :=
  G.cost m s t z.2 = z.1 ∧ z.2.length ≤ k ∧
    ∀ xs : List V, xs.length ≤ k → z.1 ≤ G.cost m s t xs

theorem dp_spec (m : Rat) (k : Nat) (s t : V) :
    G.Spec m s t k (lookup s t (G.dp m k)) := by
  induction k generalizing s with
  | zero =>
    rw [dp, lookup_materialize]
    refine ⟨rfl, Nat.le_refl _, ?_⟩
    intro xs h
    have : xs = [] := by simpa using h
    subst xs
    exact Rat.le_refl
  | succ k ih =>
    rw [dp, lookup_materialize]
    let R := G.dp m k
    let f := G.relax m R s t
    let z := G.direct m s t
    let p := cheapest z (G.vertices.map f)
    obtain ⟨hm,ho⟩ := cheapest_spec z (G.vertices.map f)
    have realised : G.cost m s t p.2 = p.1 ∧ p.2.length ≤ k+1 := by
      change p ∈ z :: G.vertices.map f at hm
      rcases List.mem_cons.mp hm with hz|hx
      · rw [hz]
        exact ⟨rfl, Nat.zero_le _⟩
      · obtain ⟨x, _, he⟩ := List.mem_map.mp hx
        rw [← he]
        obtain ⟨hc,hl,_⟩ := ih x
        change G.cost m s t (x :: (lookup x t (G.dp m k)).2) = _ ∧ _
        rw [cost, hc]
        exact ⟨rfl,Nat.succ_le_succ hl⟩
    refine ⟨realised.1,realised.2,?_⟩
    intro xs h
    cases xs with
    | nil => exact ho z (.head _)
    | cons x xs =>
      have hstep := ho (f x) (.tail _ (List.mem_map.mpr ⟨x,G.complete x,rfl⟩))
      have hsub := (ih x).2.2 xs (Nat.le_of_succ_le_succ h)
      change p.1 ≤ G.weight m s x + (lookup x t (G.dp m k)).1 at hstep
      change p.1 ≤ G.weight m s x + G.cost m x t xs
      grind



def allPairs (B : Rat) : Table V := G.dp (B+1) G.vertices.length

def dist (B : Rat) (s t : V) := (lookup s t (G.allPairs B)).1
def witness (B : Rat) (s t : V) := (lookup s t (G.allPairs B)).2

theorem witness_cost (B : Rat) (s t : V) :
    G.cost (B+1) s t (G.witness B s t) = G.dist B s t :=
  (G.dp_spec (B+1) G.vertices.length s t).1

theorem witness_size (B : Rat) (s t : V) :
    (G.witness B s t).length ≤ G.vertices.length :=
  (G.dp_spec (B+1) G.vertices.length s t).2.1

theorem dist_min {B : Rat} (hb : 0 ≤ B) (s t : V) (xs : List V) :
    G.dist B s t ≤ G.cost (B+1) s t xs := by
  obtain ⟨p,hp,hc⟩ := G.simple_cost (m:=B+1) (by grind) s t xs
  have hl := nodup_bound p G.vertices hp (fun {v} _ => G.complete v)
  exact Rat.le_trans ((G.dp_spec (B+1) G.vertices.length s t).2.2 p hl) hc

theorem dist_nonneg {B : Rat} (hb : 0 ≤ B) (s t : V) :
    0 ≤ G.dist B s t := by
  rw [← G.witness_cost]
  exact G.cost_nonneg (by grind) _ _ _

theorem dist_diag {B : Rat} (hb : 0 ≤ B) (s : V) : G.dist B s s = 0 := by
  have h := G.dist_min hb s s []
  rw [cost,weight, if_pos rfl] at h
  have := G.dist_nonneg hb s s
  grind

theorem dist_triangle {B : Rat} (hb : 0 ≤ B) (s u t : V) :
    G.dist B s t ≤ G.dist B s u + G.dist B u t := by
  have h := G.dist_min hb s t (G.witness B s u ++ u :: G.witness B u t)
  rwa [join,witness_cost,witness_cost] at h

def closure (B : Rat) (hb : 0 ≤ B) : Instance V where
  vertices := G.vertices
  once := G.once
  complete := G.complete
  d := G.dist B
  diag := G.dist_diag hb
  nonneg := G.dist_nonneg hb
  triangle := G.dist_triangle hb
  w := G.w
  positive := G.positive

theorem closure_length {B : Rat} (hb : 0 ≤ B) (s t : V) (xs : List V) :
    length (G.closure B hb) s t xs ≤ G.cost (B+1) s t xs := by
  induction xs generalizing s with
  | nil => exact G.dist_min hb s t []
  | cons x xs ih =>
    rw [length,cost]
    have h : (G.closure B hb).d s x ≤ G.weight (B+1) s x := G.dist_min hb s x []
    have := ih x
    grind

theorem feasible_dist {B : Rat} (hb : 0 ≤ B) (s t : V) :
    (∃ xs, G.feasible s t B xs) ↔ G.dist B s t ≤ B := by
  constructor
  · rintro ⟨xs,h⟩
    exact Rat.le_trans (G.dist_min hb s t xs) ((G.feasible_iff hb).mp h)
  · intro h
    exact ⟨G.witness B s t, (G.feasible_iff hb).mpr (by rwa [witness_cost])⟩

end DirectedOP.Graph
