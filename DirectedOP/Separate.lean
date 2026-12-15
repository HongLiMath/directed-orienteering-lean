import DirectedOP.Erase
namespace DirectedOP
variable {V : Type} (I : Instance V)

theorem separated_empty : Separated I [] := by
  intro l x m r he
  simp at he

theorem separated_pivot {L R : List V} {z : V}
    (hl : Separated I L) (hr : Separated I R)
    (hzl : z ∉ L) (hzr : z ∉ R)
    (hb : ∀ x ∈ L, I.w x ≤ I.w z) :
    Separated I (L ++ z :: R) := by
  intro l x m r he
  rcases List.append_eq_append_iff.mp he with ⟨a,ha,hrest⟩|⟨a,ha,hrest⟩
  · cases a with
    | nil =>
      rw [List.nil_append] at hrest
      obtain ⟨heq,he'⟩ := List.cons.inj hrest
      apply False.elim
      apply hzr
      rw [heq,he']
      simp
    | cons y a =>
      rw [List.cons_append] at hrest
      exact hr a x m r (List.cons.inj hrest).2
  · cases a with
    | nil =>
      rw [List.nil_append] at hrest
      obtain ⟨heq,he'⟩ := List.cons.inj hrest
      apply False.elim
      apply hzr
      rw [← heq,← he']
      simp
    | cons y a =>
      rw [List.cons_append] at hrest
      obtain ⟨heq,he'⟩ := List.cons.inj hrest
      subst y
      have hprice := hb x (by rw [ha];simp)
      rcases List.append_eq_append_iff.mp he' with ⟨b,hb',ht⟩|⟨b,hb',ht⟩
      · cases b with
        | nil =>
          rw [List.nil_append] at ht
          have heq := (List.cons.inj ht).1
          apply False.elim
          apply hzl
          rw [← heq,ha]
          simp
        | cons v b =>
          rw [List.cons_append] at ht
          have heq := (List.cons.inj ht).1
          exact hl l x m b (by rw [ha,hb',heq])
      · cases b with
        | nil =>
          rw [List.nil_append] at ht
          have heq := (List.cons.inj ht).1
          apply False.elim
          apply hzl
          rw [heq,ha]
          simp
        | cons v b =>
          rw [List.cons_append] at ht
          have heq := (List.cons.inj ht).1
          have hm : z ∈ m := by rw [hb',heq]; simp
          exact Rat.le_trans hprice (le_peak I hm)

def insertPrice (z : V) : List V → List V
  | [] => [z]
  | x::xs => if I.w x ≤ I.w z then z::x::xs else x::insertPrice z xs

def priceOrder : List V → List V
  | [] => []
  | x::xs => insertPrice I x (priceOrder xs)

def Desc (vs : List V) := vs.Pairwise (fun x y => I.w y ≤ I.w x)

theorem insert_perm (z : V) (xs : List V) :
    (insertPrice I z xs).Perm (z::xs) := by
  induction xs with
  | nil => exact List.Perm.refl _
  | cons x xs ih =>
    rw [insertPrice]
    split
    · exact List.Perm.refl _
    · exact (List.Perm.cons _ ih).trans (List.Perm.swap _ _ _)

theorem insert_desc (z : V) {xs : List V} (hx : Desc I xs) :
    Desc I (insertPrice I z xs) := by
  induction xs with
  | nil => exact List.pairwise_cons.mpr ⟨by simp, .nil⟩
  | cons x xs ih =>
    obtain ⟨h1,h2⟩ := List.pairwise_cons.mp hx
    rw [insertPrice]
    split
    · apply List.pairwise_cons.mpr
      refine ⟨?_,hx⟩
      intro v hv
      rcases List.mem_cons.mp hv with rfl | h
      · assumption
      · exact Rat.le_trans (h1 _ h) (by assumption)
    · apply List.pairwise_cons.mpr
      refine ⟨?_,ih h2⟩
      intro v hv
      rcases List.mem_cons.mp ((insert_perm I z xs).mem_iff.mp hv) with rfl | h
      · grind
      · exact h1 _ h

theorem price_order_spec (xs : List V) :
    Desc I (priceOrder I xs) ∧ (priceOrder I xs).Perm xs := by
  induction xs with
  | nil => exact ⟨.nil, List.Perm.refl _⟩
  | cons x xs ih =>
    rw [priceOrder]
    exact ⟨insert_desc I _ ih.1,(insert_perm I _ _).trans (.cons _ ih.2)⟩

end DirectedOP
