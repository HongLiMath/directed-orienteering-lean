import DirectedOP.Separate
namespace DirectedOP

variable {α : Type}
def minimumBy (f : α → Rat) : List α → Option α
  | [] => none
  | x::xs =>
    match minimumBy f xs with
    | none => some x
    | some y => if f x ≤ f y then some x else some y

theorem minimum_none (f : α → Rat) (xs : List α) : minimumBy f xs = none ↔ xs = [] := by
  cases xs with
  | nil => simp [minimumBy]
  | cons x xs =>
    rw [minimumBy]
    split
    · simp
    · split <;> simp

theorem minimum_spec (f : α → Rat) {xs : List α} {x : α}
    (h : minimumBy f xs = some x) : x ∈ xs ∧ ∀ y ∈ xs, f x ≤ f y := by
  induction xs generalizing x with
  | nil => contradiction
  | cons z xs ih =>
    rw [minimumBy] at h
    cases he : minimumBy f xs with
    | none =>
      rw [he] at h
      have hx := (minimum_none f xs).mp he
      simp_all
      grind
    | some a =>
      rw [he] at h
      obtain ⟨ha,hl⟩ := ih he
      simp only at h
      split at h <;> cases h <;> refine ⟨by grind, ?_⟩ <;> intro y hy
      all_goals
        rcases List.mem_cons.mp hy with rfl|hy
        · grind
        · have := hl _ hy
          grind

theorem min_exists (f : α → Rat) {xs : List α} {x : α} (h : x ∈ xs) :
    ∃ y, minimumBy f xs = some y ∧ y ∈ xs ∧ f y ≤ f x := by
  cases he : minimumBy f xs with
  | none =>
    have := (minimum_none f xs).mp he
    rw [this] at h
    contradiction
  | some y =>
    obtain ⟨hy,hm⟩ := minimum_spec f he
    exact ⟨y,rfl,hy,hm x h⟩

namespace DP

variable {V : Type}
structure Entry (V : Type) where
  src : V
  dst : V
  word : List V

abbrev Key (V : Type) := V × V × Nat × Nat

def cost (J : Instance V) (e : Entry V) := length J e.src e.dst e.word

def score (q : V → Nat) (xs : List V) := (xs.map q).sum

def key (q : V → Nat) (e : Entry V) : Key V :=
  (e.src, e.dst, e.word.length, score q e.word)

def priced (J : Instance V) (q : V → Nat) : Instance V :=
  { J with w := fun v => ↑(q v), positive := fun _ => Rat.natCast_nonneg }

theorem cast_score (J : Instance V) (q : V → Nat) (xs : List V) :
    total (priced J q).w xs = ↑(score q xs) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [total,ih]
    unfold score
    rw [List.map_cons,List.sum_cons,Rat.natCast_add]
    rfl

theorem score_le (q : V → Nat) {T : Nat} (hq : ∀ v, q v ≤ T) (xs : List V) :
    score q xs ≤ xs.length * T := by
  induction xs with
  | nil => simp [score]
  | cons x xs ih =>
    unfold score at *
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
    have := hq x
    omega

def keys (vs : List V) (T : Nat) : List (Key V) :=
  vs.flatMap fun s => vs.flatMap fun t =>
    (List.range (vs.length+1)).flatMap fun k =>
      (List.range (vs.length*T+1)).map fun h => (s,t,k,h)

theorem mem_keys (J : Instance V) {q : V → Nat} {T : Nat} (hq : ∀ v, q v ≤ T)
    {x : Entry V} (hx : x.word.length ≤ J.vertices.length) :
    key q x ∈ keys J.vertices T := by
  refine List.mem_flatMap.mpr ⟨x.src,J.complete _,List.mem_flatMap.mpr ⟨x.dst,J.complete _,?_⟩⟩
  refine List.mem_flatMap.mpr ⟨x.word.length,List.mem_range.mpr (by omega),?_⟩
  have h : score q x.word ≤ J.vertices.length * T :=
    Nat.le_trans (score_le q hq _) (Nat.mul_le_mul_right T hx)
  exact List.mem_map.mpr ⟨score q x.word,List.mem_range.mpr (by omega),rfl⟩

theorem count_flat {β : Type} (xs : List α) (f : α → List β) (k : Nat)
    (hf : ∀ x, (f x).length = k) : (xs.flatMap f).length = xs.length * k := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.flatMap_cons,List.length_append,ih,List.length_cons,Nat.succ_mul,hf]
    omega

theorem keys_length (vs : List V) (T : Nat) :
    (keys vs T).length = vs.length * (vs.length * ((vs.length+1)*(vs.length*T+1))) := by
  apply count_flat
  intro s
  apply count_flat
  intro t
  have h := count_flat (List.range (vs.length+1))
    (fun k => (List.range (vs.length*T+1)).map fun w => (s,t,k,w))
    (vs.length*T+1) (by intro k; simp)
  rwa [List.length_range] at h

variable [DecidableEq V] (J : Instance V) (q : V → Nat) (T : Nat)

def pack (es : List (Entry V)) :=
  (keys J.vertices T).filterMap fun k =>
    minimumBy (cost J) (es.filter (fun e => decide (key q e = k)))

theorem pack_size (es : List (Entry V)) :
    (pack J q T es).length ≤ J.vertices.length *
      (J.vertices.length *((J.vertices.length+1)*(J.vertices.length*T+1))) := by
  rw [← keys_length]
  exact List.length_filterMap_le _ _

theorem pack_sound {es : List (Entry V)} {e : Entry V} (he : e ∈ pack J q T es) : e ∈ es := by
  obtain ⟨k,_,hk⟩ := List.mem_filterMap.mp he
  exact (List.mem_filter.mp (minimum_spec (cost J) hk).1).1

theorem pack_dominates {es : List (Entry V)} {e : Entry V} (he : e ∈ es)
    (hk : key q e ∈ keys J.vertices T) :
    ∃ f ∈ pack J q T es, key q f = key q e ∧ cost J f ≤ cost J e := by
  have h : e ∈ es.filter (fun z => decide (key q z = key q e)) :=
    List.mem_filter.mpr ⟨he,by simp⟩
  obtain ⟨f,hm,hf,hc⟩ := min_exists (cost J) h
  exact ⟨f,List.mem_filterMap.mpr ⟨key q e,hk,hm⟩,of_decide_eq_true (List.mem_filter.mp hf).2,hc⟩

end DP
end DirectedOP
