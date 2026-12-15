import DirectedOP.Price
namespace DirectedOP

variable {V : Type} [DecidableEq V] (I : Instance V)

/-- Repeated endpoints may enclose additional copies. For ties we permit
erasure whenever the endpoint attains the maximum price. -/
def Erasable (x : V) (m : List V) : Prop :=
  peak I (x::m) ≤ I.w x ∨ 3 * peak I (x::m) ≤ 2 * value I (x::m)

instance (x : V) (m : List V) : Decidable (Erasable I x m) := by
  unfold Erasable
  infer_instance

def Stable (xs : List V) : Prop :=
  ∀ l x m r, xs = l ++ x :: (m ++ x :: r) → ¬ Erasable I x m

theorem stable_middle {l m r : List V} (h : Stable I (l ++ m ++ r)) :
    Stable I m := by
  intro a x b c he
  exact h (l++a) x b (c++r) (by simp [he])

theorem stable_parts {l r : List V} {x : V} (h : Stable I (l ++ x :: r)) :
    Stable I l ∧ Stable I r := by
  constructor
  · exact stable_middle I (l:=[]) (m:=l) (r:=x::r) (by simpa using h)
  · exact stable_middle I (l:=l++[x]) (m:=r) (r:=[]) (by simpa using h)

theorem stable_unique {l r : List V} {x : V} (h : Stable I (l ++ x :: r))
    (hp : I.w x = peak I (l ++ x :: r)) : x ∉ l ∧ x ∉ r := by
  constructor
  · intro hx
    obtain ⟨a,b,rfl⟩ := List.mem_iff_append.mp hx
    apply h a x b r (by simp)
    left
    rw [hp]
    apply peak_sub
    intro z hz
    simp only [List.mem_append,List.mem_cons] at *
    grind
  · intro hx
    obtain ⟨a,b,rfl⟩ := List.mem_iff_append.mp hx
    apply h l x a b rfl
    left
    rw [hp]
    apply peak_sub
    intro z hz
    simp only [List.mem_append,List.mem_cons] at *
    grind

omit [DecidableEq V] in
theorem first_common (l r : List V) :
    (∀ v ∈ l, v ∉ r) ∨
    ∃ a x b, l = a ++ x::b ∧ x ∈ r ∧ ∀ v ∈ a, v ∉ r := by
  induction l with
  | nil => exact .inl (by simp)
  | cons v l ih =>
    by_cases h : v ∈ r
    · exact .inr ⟨[],v,l,rfl,h,by simp⟩
    rcases ih with hn|⟨a,x,b,he,hx,ha⟩
    · left
      intro u hu
      rcases List.mem_cons.mp hu with rfl|hu
      · exact h
      · exact hn _ hu
    · right
      refine ⟨v::a,x,b,by simp [he],hx,?_⟩
      intro u hu
      rcases List.mem_cons.mp hu with rfl|hu
      · exact h
      · exact ha _ hu

/-- In a stable word the first crossing repetition encloses the entire
suffix of the left half bearing all common labels. This proves the
overlap bound without summing charges by position. -/
theorem stable_overlap {l r : List V} {z : V}
    (hs : Stable I (l ++ z::r)) (hp : I.w z = peak I (l ++ z::r)) :
    2 * (value I l + value I r) ≤ 2 * value I (l++r) + I.w z := by
  rcases first_common l r with hd|⟨a,x,b,rfl,hx,ha⟩
  · rw [value_disjoint I l r hd]
    have := I.positive z
    grind
  obtain ⟨c,d,rfl⟩ := List.mem_iff_append.mp hx
  have hgap := hs a x (b ++ z::c) d (by simp)
  have haux : 2 * value I (x :: (b ++ z::c)) < 3 * I.w z := by
    have hsub : peak I (x :: (b ++ z::c)) ≤ I.w z := by
      rw [hp]
      apply peak_sub
      intro v hv
      simp only [List.mem_append,List.mem_cons] at *
      grind
    unfold Erasable at hgap
    grind
  have hz : z ∉ (x::b) := fun h =>
    (stable_unique I hs hp).1 (List.mem_append_right _ h)
  have hlo : I.w z + value I (x::b) ≤ value I (x :: (b ++ z::c)) := by
    rw [← value_add I z _ hz]
    apply value_mono
    intro v hv
    simp only [List.mem_append,List.mem_cons] at *
    grind
  have h1 := value_split I a (x::b)
  have h2 : value I a + value I (c++x::d) ≤
      value I ((a++x::b)++(c++x::d)) := by
    rw [← value_disjoint I _ _ ha]
    apply value_mono
    intro v hv
    simp only [List.mem_append] at *
    grind
  grind

theorem value_pivot {l r : List V} {z : V} (hz : z ∉ l ∧ z ∉ r) :
    value I (l ++ z::r) = I.w z + value I (l++r) := by
  rw [← value_add I z (l++r) (by simp [hz.1,hz.2])]
  apply value_same
  intro v
  simp only [List.mem_append,List.mem_cons]
  grind

omit [DecidableEq V] in
theorem price_split (l r : List V) (z : V) :
    total I.w (l ++ z::r) = total I.w l + (I.w z + total I.w r) := by
  rw [total.append,total]

theorem stable_score (xs : List V) (h : Stable I xs) :
    total I.w xs ≤ 2 * value I xs := by
  by_cases he : xs = []
  · subst xs
    rw [value_empty,total]
    grind
  obtain ⟨z,hz,hp⟩ := peak_mem I he
  obtain ⟨l,r,rfl⟩ := List.mem_iff_append.mp hz
  obtain ⟨hl,hr⟩ := stable_parts I h
  have hh := stable_overlap I h hp
  have hlo := stable_score l hl
  have hro := stable_score r hr
  rw [price_split,value_pivot I (stable_unique I h hp)]
  grind
termination_by xs.length
decreasing_by
  all_goals
    subst_vars
    simp_all only [List.length_cons,List.length_append]
    omega

theorem stable_net (xs : List V) (h : Stable I xs) :
    total I.w xs - peak I xs ≤ 4 * (value I xs - peak I xs) := by
  by_cases he : xs = []
  · subst xs
    rw [value_empty,total,peak]
    grind
  obtain ⟨z,hz,hp⟩ := peak_mem I he
  obtain ⟨l,r,rfl⟩ := List.mem_iff_append.mp hz
  obtain ⟨hl,hr⟩ := stable_parts I h
  have hlo := stable_score I l hl
  have hro := stable_score I r hr
  have h1 := value_mono I (xs:=l) (ys:=l++r) (fun _ h => List.mem_append_left _ h)
  have h2 := value_mono I (xs:=r) (ys:=l++r) (fun _ h => List.mem_append_right _ h)
  rw [price_split,value_pivot I (stable_unique I h hp)]
  grind

end DirectedOP
