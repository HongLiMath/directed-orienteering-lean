import DirectedOP.Blocks

namespace DirectedOP

variable {α : Type}

/-- A list of all pointed decompositions, with the two parts in forward order. -/
def points : List α → List (List α × α × List α)
  | [] => []
  | x::xs => ([],x,xs) :: (points xs).map (fun p => (x::p.1,p.2))

theorem points_iff (xs l : List α) (x : α) (r : List α) :
    (l,x,r) ∈ points xs ↔ xs = l ++ x :: r := by
  induction xs generalizing l with
  | nil => simp [points]
  | cons y ys ih =>
    cases l with
    | nil =>
      simp [points]
      grind
    | cons z l =>
      simp [points, ih]
      grind

theorem points_length (xs : List α) : (points xs).length = xs.length := by
  induction xs <;> simp [points, *]

def lightest (f : α → Nat) : List α → Option α
  | [] => none
  | x::xs =>
    match lightest f xs with
    | none => some x
    | some y => if f x ≤ f y then some x else some y

theorem lightest_none (f : α → Nat) (xs : List α) : lightest f xs = none ↔ xs = [] := by
  cases xs with
  | nil => simp [lightest]
  | cons x xs =>
    rw [lightest]
    split
    · simp
    · split <;> simp

theorem lightest_spec (f : α → Nat) {xs : List α} {x : α}
    (h : lightest f xs = some x) : x ∈ xs ∧ ∀ y ∈ xs, f x ≤ f y := by
  induction xs generalizing x with
  | nil => contradiction
  | cons z xs ih =>
    rw [lightest] at h
    cases he : lightest f xs with
    | none =>
      rw [he] at h
      have hx := (lightest_none f xs).mp he
      simp_all
    | some a =>
      rw [he] at h
      obtain ⟨ha,hl⟩ := ih he
      simp only at h
      split at h <;> cases h <;> refine ⟨by grind, ?_⟩ <;> intro y hy
      all_goals
        rcases List.mem_cons.mp hy with rfl|hy
        · omega
        · have := hl _ hy
          omega

variable {V : Type}
structure Gap (V : Type) where
  l : List (Block V)
  x : Block V
  m : List (Block V)
  y : Block V
  r : List (Block V)

namespace Gap
open Block

def source (g : Gap V) := g.l ++ g.x :: (g.m ++ g.y :: g.r)
def output (g : Gap V) := g.l ++ merge g.x g.m g.y :: g.r
def part (g : Gap V) := g.x.label :: face g.m
def pairs (bs : List (Block V)) : List (Gap V) :=
  (points bs).flatMap fun p =>
    (points p.2.2).map fun q => ⟨p.1,p.2.1,q.1,q.2.1,q.2.2⟩

theorem pairs_iff (g : Gap V) (bs : List (Block V)) :
    g ∈ pairs bs ↔ bs = g.source := by
  cases g with
  | mk l x m y r =>
    constructor
    · intro h
      obtain ⟨⟨l',x',t⟩,hp,hq⟩ := List.mem_flatMap.mp h
      obtain ⟨⟨m',y',r'⟩,hu,he⟩ := List.mem_map.mp hq
      cases he
      change (m',y',r') ∈ points t at hu
      rw [(points_iff _ _ _ _).mp hp,(points_iff _ _ _ _).mp hu]
      rfl
    · intro h
      refine List.mem_flatMap.mpr ⟨(l,x,m++y::r),(points_iff _ _ _ _).mpr h,?_⟩
      exact List.mem_map.mpr ⟨(m,y,r),(points_iff _ _ _ _).mpr rfl,rfl⟩

variable [DecidableEq V] (I : Instance V)

def Good (g : Gap V) := g.x.label = g.y.label ∧ Erasable I g.x.label (face g.m)
instance (g : Gap V) : Decidable (Good I g) := by unfold Good; infer_instance

def search (bs : List (Block V)) :=
  lightest (fun g => g.m.length) ((pairs bs).filter fun g => decide (Good I g))

theorem lifting {bs : List (Block V)} {l m r : List V} {x : V}
    (hw : face bs = l ++ x :: (m ++ x :: r)) (he : Erasable I x m) :
    ∃ g : Gap V, g ∈ pairs bs ∧ Good I g ∧ g.m.length = m.length := by
  obtain ⟨a,t,h1,_,h2⟩ := List.map_eq_append_iff.mp hw
  obtain ⟨u,w,h3,hu,h4⟩ := List.map_eq_cons_iff.mp h2
  obtain ⟨b,z,h5,hb,h6⟩ := List.map_eq_append_iff.mp h4
  obtain ⟨v,c,h7,hv,_⟩ := List.map_eq_cons_iff.mp h6
  refine ⟨⟨a,u,b,v,c⟩,(pairs_iff _ _).mpr ?_,⟨hu.trans hv.symm,?_⟩,?_⟩
  · rw [h1,h3,h5,h7]; rfl
  · change Erasable I u.label (b.map label)
    rwa [hu,hb]
  · change b.length = m.length
    rw [← hb,List.length_map]

theorem search_none {bs : List (Block V)} (h : search I bs = none) : Stable I (face bs) := by
  intro l x m r hw he
  obtain ⟨g,hg,hgood,_⟩ := lifting I hw he
  have hempty := (lightest_none _ _).mp h
  have hmem : g ∈ (pairs bs).filter (fun e => decide (Good I e)) :=
    List.mem_filter.mpr ⟨hg,decide_eq_true hgood⟩
  rw [hempty] at hmem
  contradiction

theorem search_some {bs : List (Block V)} {g : Gap V} (h : search I bs = some g) :
    bs = g.source ∧ Good I g ∧ Stable I g.part := by
  obtain ⟨hm,hmin⟩ := lightest_spec (fun g : Gap V => g.m.length)
    (xs:=(pairs bs).filter (fun e => decide (Good I e))) h
  obtain ⟨hp,hg⟩ := List.mem_filter.mp hm
  have he := (pairs_iff _ _).mp hp
  refine ⟨he,of_decide_eq_true hg,?_⟩
  intro l x m r hw he'
  have hw' : face bs = (face g.l ++ l) ++ x :: (m ++ x :: (r ++ g.y.label :: face g.r)) := by
    rw [he,source,face_append,face_cons,face_append,face_cons]
    change face g.l ++ (g.part ++ g.y.label :: face g.r) = _
    rw [hw]
    simp
  obtain ⟨u,hu,hgu,hsize⟩ := lifting I hw' he'
  have hh : g.m.length ≤ u.m.length := hmin u (List.mem_filter.mpr ⟨hu,decide_eq_true hgu⟩)
  have ht := congrArg List.length hw
  simp only [part,face,List.length_map,List.length_append,List.length_cons] at ht
  omega

end Gap
end DirectedOP
