import Rounding.Tight
open Finset
open scoped Classical
noncomputable section
namespace Multi
variable {V : Type} [Fintype V] [DecidableEq V]

/-- Strictly increasing and strictly submodular on crossing pairs. -/
def phi (S : Finset V) : ℝ := S.card * (2 * (Fintype.card V : ℝ) + 1 - S.card)

def bill (f y : Weight V) := ∑ S, y S * f S

def atom (S : Finset V) (m : ℝ) : Weight V := fun T => if S = T then m else 0

theorem bill_move (f y : Weight V) (S T : Finset V) (m : ℝ) :
    bill f (y - atom S m + atom T m) = bill f y - m * f S + m * f T := by
  simp [bill,atom,add_mul,sub_mul,sum_add_distrib,sum_sub_distrib,ite_mul]

variable {A : Finset (Edge V)} {x w : Weights V} {U S T : Finset V} {y : Weight V}

omit [DecidableEq V] in
theorem phi_strict (h : S ⊂ T) : phi S < phi T := by
  have a : (S.card:ℝ) < T.card := by exact_mod_cast card_lt_card h
  have b : (T.card:ℝ) ≤ Fintype.card V := by exact_mod_cast card_le_univ T
  have p : 0 < 2 * (Fintype.card V : ℝ) + 1 - S.card - T.card := by linarith
  unfold phi
  nlinarith [mul_pos (sub_pos.mpr a) p]

theorem phi_cross (l : ¬ S ⊆ T) (r : ¬ T ⊆ S) :
    phi (S ∩ T) + phi (S ∪ T) < phi S + phi T := by
  have u : S ⊂ S ∪ T := ⟨subset_union_left,fun k => r (Subset.trans subset_union_right k)⟩
  have v : T ⊂ S ∪ T := ⟨subset_union_right,fun k => l (Subset.trans subset_union_left k)⟩
  have a : (S.card:ℝ) < (S ∪ T).card := by exact_mod_cast card_lt_card u
  have b : (T.card:ℝ) < (S ∪ T).card := by exact_mod_cast card_lt_card v
  have c : ((S ∪ T).card:ℝ) + (S ∩ T).card = S.card + (T.card:ℝ) := by
    exact_mod_cast card_union_add_card_inter S T
  have e := eq_sub_of_add_eq' c
  unfold phi
  rw [e]
  nlinarith [mul_pos (sub_pos.mpr a) (sub_pos.mpr b)]

def Valid (U : Finset V) (x : Weights V) (y : Weight V) :=
  ∀ S, 0 ≤ y S ∧ (0 < y S → tight U x S)

omit [DecidableEq V] in
theorem Price.valid (h : Price U w x y) : Valid U x y := fun S => ⟨h.nn S,h.active S⟩

theorem Valid.move (g : Valid U x y) (t : tight U x T) {m : ℝ}
    (p : 0 ≤ m) (h : m ≤ y S) : Valid U x (y - atom S m + atom T m) := by
  intro L
  by_cases e : S = L
  · subst L
    by_cases k : T = S
    · subst T
      simp [atom,(g S).1,t]
    simp only [Pi.add_apply,Pi.sub_apply,atom,if_neg k,add_zero]
    exact ⟨sub_nonneg.mpr h,fun a => (g S).2 (p.trans_lt (sub_pos.mp a))⟩
  by_cases k : T = L
  · subst L
    simp only [Pi.add_apply,Pi.sub_apply,atom,if_neg e,sub_zero]
    exact ⟨add_nonneg (g T).1 p,fun _ => t⟩
  simpa [atom,e,k] using g L

omit [DecidableEq V] in
theorem Price.replace (h : Price U w x y) {z : Weight V} (k : Valid U x z)
    (e : ∀ a, 0 < x a → toll z a = toll y a) : Price U w x z := by
  obtain ⟨p,g⟩ := h.linear
  exact ⟨fun S => (k S).1,fun S => (k S).2,p,fun a m => by rw [e _ m,g _ m]⟩

def Canonical (U : Finset V) (w x : Weights V) (y : Weight V) :=
  Price U w x y ∧ ∀ z, Price U w x z → bill phi y ≤ bill phi z

theorem toll_move (y : Weight V) (S T : Finset V) (m : ℝ) (e : Edge V) :
    toll (y - atom S m + atom T m) e = toll y e - m*entry S e + m*entry T e :=
  bill_move (fun L => entry L e) _ _ _ _

theorem Canonical.strong (h : Adm A U x) (g : Canonical U w x y) (p : 0 < y S) :
    Strong x S := by
  by_contra b
  obtain ⟨T,t,m,e⟩ := source_component h (g.1.active S p) b
  have v := g.1.valid.move m p.le le_rfl
  have z := g.1.replace v (fun a u => by rw [toll_move,e a u];ring)
  have k := g.2 _ z
  rw [bill_move] at k
  linarith [mul_lt_mul_of_pos_left (phi_strict t) p]

theorem Canonical.laminar (h : Adm A U x) (g : Canonical U w x y)
    (p : 0 < y S) (q : 0 < y T) (n : (S ∩ T).Nonempty) :
    S ⊆ T ∨ T ⊆ S := by
  by_contra! b
  obtain ⟨u,v,e⟩ := uncross h (g.1.active S p) (g.1.active T q) n
  let m := min (y S) (y T)
  have a : 0 < m := lt_min p q
  have t := g.1.valid.move u a.le (min_le_left ..)
  have ne : S ≠ T := fun r => b.1 (r ▸ Subset.refl _)
  have j : m ≤ (y - atom S m + atom (S ∩ T) m) T := by
    simp only [Pi.add_apply,Pi.sub_apply,atom,if_neg ne,sub_zero]
    split <;> linarith [min_le_right (y S) (y T),show m ≤ y T from min_le_right ..]
  have z := g.1.replace (t.move v a.le j) (fun edge sp => by
    rw [toll_move,toll_move]
    linarith [congrArg (m * ·) (e edge sp)])
  have k := g.2 _ z
  rw [bill_move,bill_move] at k
  linarith [mul_lt_mul_of_pos_left (phi_cross b.1 b.2) a]

end Multi
