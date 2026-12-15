import DirectedOP.Reduction

namespace DirectedOP

variable {V : Type} (I : Instance V)

/-- All contiguous candidates. Enumerating these avoids division by the
budget and also works when the excess budget vanishes. -/
def prefixes : List V → List (List V)
  | [] => [[]]
  | x::xs => [] :: (prefixes xs).map (x :: ·)

def pieces : List V → List (List V)
  | [] => [[]]
  | x::xs => prefixes (x::xs) ++ pieces xs

theorem prefix_mem (l r : List V) : l ∈ prefixes (l ++ r) := by
  induction l with
  | nil => cases r <;> simp [prefixes]
  | cons v l ih =>
    exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨l, ih, rfl⟩)

theorem prefix_piece (l r : List V) : l ∈ pieces (l ++ r) := by
  have h := prefix_mem l r
  generalize l ++ r = z at h ⊢
  cases z with
  | nil => exact h
  | cons x xs => exact List.mem_append_left _ h

theorem pieces_tail (l r : List V) (x : List V) (h : x ∈ pieces r) :
    x ∈ pieces (l ++ r) := by
  induction l with
  | nil => exact h
  | cons v l ih => exact List.mem_append_right _ ih

theorem prefixes_card (xs : List V) : (prefixes xs).length = xs.length+1 := by
  induction xs <;> simp_all [prefixes]

theorem pieces_card (xs : List V) :
    (pieces xs).length ≤ (xs.length+1)*(xs.length+1) := by
  induction xs with
  | nil => simp [pieces]
  | cons x xs ih =>
    rw [pieces, List.length_append, prefixes_card,List.length_cons,
      Nat.mul_succ, Nat.succ_mul]
    omega

def Eligible (b : V) (H : Rat) (xs : List V) := ∀ v ∈ xs, I.d v b ≤ H

theorem eligible_of_length (a b : V) {H : Rat} {xs : List V}
    (h : length I a b xs ≤ H) : Eligible I b H xs := by
  intro v hv
  obtain ⟨l,r,rfl⟩ := List.mem_iff_append.mp hv
  rw [join_length] at h
  have := direct_le I a v l
  have := direct_le I v b r
  have := I.nonneg a v
  grind

variable [DecidableEq V]

/-- A proof of the covering inequality that never rounds a rational
number of pieces to a natural. It suffices to enumerate polynomially many
intervals per row and keep a best feasible interval. -/
theorem pieces_bound_aux (a b : V) (H A : Rat) (hH : 0 ≤ H)
    (ha : ∀ v, I.d a v = 0) (k : Nat) (xs : List V) (e : Rat)
    (hk : xs.length ≤ k) (he : 0 ≤ e) (hel : Eligible I b H xs)
    (hc : length I a b xs ≤ (1+e)*H)
    (hA : 0 ≤ A)
    (hall : ∀ p ∈ pieces xs, length I a b p ≤ 2*H → value I p ≤ A) :
    value I xs ≤ (1+e)*A := by
  induction k generalizing xs e with
  | zero =>
    have hx : xs = [] := by simpa using hk
    subst xs
    have h := hall [] (by simp [pieces]) (by rw [length,ha];grind)
    have := Rat.mul_nonneg he hA
    rw [Rat.add_mul, Rat.one_mul]
    grind
  | succ k ih =>
    by_cases hsmall : length I a b xs ≤ 2*H
    · have hm : xs ∈ pieces xs := by simpa using prefix_piece xs []
      have h := hall xs hm hsmall
      have := Rat.mul_nonneg he hA
      rw [Rat.add_mul, Rat.one_mul]
      grind
    have h0 : ¬ (2*H < length I a b []) := by rw [length,ha]; grind
    have h1 : 2*H < length I a b xs := by grind
    obtain ⟨l,v,r,rfl,hlo,hhi⟩ := firstCrossing (fun q => 2*H < length I a b q) xs h0 h1
    have hvel := hel v (by simp)
    have hne : l ≠ [] := by
      intro eq
      rw [eq,List.nil_append,length,length,ha] at hhi
      grind
    have hr : (v::r).length ≤ k := by
      have : 0 < l.length := List.length_pos_iff.mpr hne
      rw [List.length_append] at hk
      omega
    have helr : Eligible I b H (v::r) := fun x hx => hel x (List.mem_append_right _ hx)
    have he' : 0 ≤ e-1 := by
      apply Classical.byContradiction
      intro hn
      have hm := Rat.mul_le_mul_of_nonneg_right (show 1+e ≤ 2 by grind) hH
      grind
    have hcr : length I a b (v::r) ≤ (1+(e-1))*H := by
      rw [join_length] at hc
      rw [join_length,length] at hhi
      rw [length,ha]
      rw [Rat.add_mul, Rat.one_mul] at hc
      have hq : 1+(e-1) = e := by grind
      rw [hq]
      grind
    have hleft := hall l (prefix_piece l (v::r)) (by grind)
    have hright := ih (v::r) (e-1) hr he' helr hcr
      (fun p hp => hall p (pieces_tail l _ _ hp))
    have hsum : value I (l ++ v::r) ≤ value I l + value I (v::r) := by
      apply value_cover
      exact fun _ h => List.mem_append.mp h
    have hq : 1+(e-1) = e := by grind
    rw [hq] at hright
    rw [Rat.add_mul, Rat.one_mul]
    grind

theorem pieces_bound (a b : V) {H A : Rat} (hH : 0 ≤ H)
    (ha : ∀ v, I.d a v = 0) {xs : List V} {e : Rat}
    (he : 0 ≤ e) (hel : Eligible I b H xs) (hc : length I a b xs ≤ (1+e)*H)
    (hA : 0 ≤ A) (hall : ∀ p ∈ pieces xs, length I a b p ≤ 2*H → value I p ≤ A) :
    value I xs ≤ (1+e)*A :=
  pieces_bound_aux I a b H A hH ha xs.length xs e (Nat.le_refl _) he hel hc hA hall

end DirectedOP
