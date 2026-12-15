import BoxLP.Geometry

/-! A finite box for the MD circulation relaxation. -/
open Finset
open scoped Classical
noncomputable section
namespace Multi
variable {V : Type} [Fintype V] [DecidableEq V]

abbrev Edge (V : Type) := V × V
abbrev Weights (V : Type) := Edge V → ℝ

def cross (S : Finset V) (e : Edge V) := e.1 ∉ S ∧ e.2 ∈ S
def cutIn (S : Finset V) := univ.filter (cross S)
def cutOut (S : Finset V) := univ.filter (fun e : Edge V => cross S e.swap)
def cap (x : Weights V) (S : Finset V) := ∑ e ∈ cutIn S, x e

def sign (v : V) (e : Edge V) : ℤ :=
  (if e.2 = v then 1 else 0) - (if e.1 = v then 1 else 0)
def divg (x : Weights V) (v : V) := ∑ e, (sign v e : ℝ) * x e
def circ (x : Weights V) := ∀ v, divg x v = 0

omit [Fintype V] in
theorem sign_sum (e : Edge V) (S : Finset V) :
    (∑ v ∈ S, (sign v e : ℝ)) =
    (if cross S e then (1:ℝ) else 0) - (if cross S e.swap then 1 else 0) := by
  simp only [sign,Int.cast_sub,Int.cast_ite,Int.cast_one,Int.cast_zero,sum_sub_distrib,
    sum_ite_eq,cross,Prod.fst_swap,Prod.snd_swap]
  by_cases h : e.2 ∈ S <;> by_cases k : e.1 ∈ S <;> simp [h,k]

theorem cut_balance {x : Weights V} (c : circ x) (S : Finset V) :
    cap x S = ∑ e ∈ cutOut S, x e := by
  have z : ∑ v ∈ S, divg x v = 0 := sum_eq_zero fun v _ => c v
  unfold divg at z
  rw [sum_comm] at z
  simp only [← sum_mul,sign_sum,sub_mul,ite_mul,one_mul,zero_mul,sum_sub_distrib] at z
  rw [cap,cutIn,cutOut,sum_filter,sum_filter]
  exact sub_eq_zero.mp z

/-- All capacities are nonnegative, the only permitted arcs are in A, and
each nonempty subset of the client set U has entering mass at least one. -/
def Adm (A : Finset (Edge V)) (U : Finset V) (x : Weights V) :=
  (∀ e, 0 ≤ x e) ∧ (∀ e, e ∉ A → x e = 0) ∧ circ x ∧
  ∀ S : Finset V, S.Nonempty → S ⊆ U → 1 ≤ cap x S

def big (x : Weights V) := univ.filter fun e => 1 < x e
def onBig (x r : Weights V) := (∀ e, 0 ≤ r e) ∧ ∀ e, 0 < r e → 1 < x e
def reaches (x : Weights V) (s t : V) :=
  ∃ r, onBig x r ∧ ∀ v, divg r v = (sign v (s,t) : ℝ)

theorem reaches_self (x : Weights V) (s : V) : reaches x s s := by
  exact ⟨0,⟨fun _ => le_rfl,by simp⟩,fun v => by simp [divg,sign]⟩

def bumpArc (r : Weights V) (a : Edge V) : Weights V :=
  fun e => r e + if e = a then 1 else 0

theorem bumpArc_ok {x r : Weights V} {a : Edge V} (hr : onBig x r) (ha : 1 < x a) :
    onBig x (bumpArc r a) ∧ ∀ v, divg (bumpArc r a) v = divg r v + sign v a := by
  refine ⟨⟨fun e => add_nonneg (hr.1 e) (by split <;> simp),?_⟩,?_⟩
  · intro e p
    by_cases h : e = a
    · exact h.symm ▸ ha
    exact hr.2 e (by simpa [bumpArc,h] using p)
  intro v
  simp [divg,bumpArc,mul_add,sum_add_distrib]

theorem extend {x : Weights V} {s u v : V} (hr : reaches x s u) (ha : 1 < x (u,v)) :
    reaches x s v := by
  obtain ⟨r,k,h⟩ := hr
  obtain ⟨b,g⟩ := bumpArc_ok k ha
  refine ⟨_,b,fun i => ?_⟩
  rw [g,h,← Int.cast_add]
  simp only [sign]
  congr 1
  abel

def limit (V : Type) [Fintype V] := Fintype.card (Edge V) + 1

theorem large_loop {x : Weights V} (p : ∀ e, 0 ≤ x e) (c : circ x) {a : Edge V}
    (l : (limit V:ℝ) < x a) : ∃ r, onBig x r ∧ circ r ∧ 0 < r a := by
  have g : 1 < x a := lt_of_le_of_lt (by simp [limit]; positivity) l
  have k : reaches x a.2 a.1 := by
    let S := univ.filter (reaches x a.2)
    by_contra neg
    have ha : a ∈ cutIn S := mem_filter.mpr ⟨mem_univ _,by
      simp [cross,S,neg,reaches_self]⟩
    have u : cap x S ≤ (Fintype.card (Edge V):ℝ) := by
      rw [cut_balance c]
      calc
        _ ≤ ∑ _e ∈ cutOut S, (1:ℝ) := by
          apply sum_le_sum
          intro e h
          have h' : e.2 ∉ S ∧ e.1 ∈ S := (mem_filter.mp h).2
          exact le_of_not_gt fun z => h'.1 (mem_filter.mpr
            ⟨mem_univ _,extend (mem_filter.mp h'.2).2 z⟩)
        _ = ((cutOut S).card:ℝ) := by simp
        _ ≤ _ := by exact_mod_cast card_le_univ (cutOut S)
    have b : x a ≤ cap x S := single_le_sum (fun e _ => p e) ha
    exact (not_le_of_gt l) (b.trans (u.trans (by simp [limit])))
  obtain ⟨r,h,b⟩ := k
  obtain ⟨u,w⟩ := bumpArc_ok h g
  refine ⟨_,u,fun v => ?_,?_⟩
  · rw [w,b,← Int.cast_add]
    simp [sign,sub_add_sub_cancel]
  simpa [bumpArc] using add_pos_of_nonneg_of_pos (h.1 a) (show (0:ℝ) < 1 from zero_lt_one)


variable {A : Finset (Edge V)} {U : Finset V} {x : Weights V}

theorem decrease (h : Adm A U x) {a : Edge V} (l : (limit V:ℝ) < x a) :
    ∃ y, Adm A U y ∧ y ≤ x ∧ (big y).card < (big x).card := by
  obtain ⟨r,hr,hc,ha⟩ := large_loop h.1 h.2.2.1 l
  let P := univ.filter fun e => 0 < r e
  let rate := fun e => (x e - 1) / r e
  obtain ⟨i,mi,b⟩ := exists_min_image P rate ⟨a,mem_filter.mpr ⟨mem_univ _,ha⟩⟩
  have pi : 0 < r i := (mem_filter.mp mi).2
  have p : 0 < rate i := div_pos (sub_pos.mpr (hr.2 i pi)) pi
  let y := fun e => x e - rate i * r e
  have same (e) (k : ¬ 0 < r e) : y e = x e := by
    simp [y,le_antisymm (le_of_not_gt k) (hr.1 e)]
  have one (e) (k : 0 < r e) : 1 ≤ y e := by
    have g := (le_div_iff₀ k).mp (b e (mem_filter.mpr ⟨mem_univ _,k⟩))
    dsimp [y]
    linarith
  have pos (e) : 0 ≤ y e := by
    by_cases k : 0 < r e
    · exact zero_le_one.trans (one e k)
    rw [same e k]
    exact h.1 e
  have le : y ≤ x := fun e => sub_le_self _ (mul_nonneg p.le (hr.1 e))
  refine ⟨y,⟨pos,?_,?_,?_⟩,le,card_lt_card ?_⟩
  · intro e t
    exact (le e).trans_eq (h.2.1 _ t) |>.antisymm (pos e)
  · intro v
    have q : divg y v = divg x v - rate i * divg r v := by
      simp only [divg,y,mul_sub,sum_sub_distrib,mul_sum]
      congr 1
      apply sum_congr rfl
      intro e _
      ring
    rw [q,h.2.2.1,hc,mul_zero,sub_zero]
  · intro S ne sub
    by_cases k : ∃ e ∈ cutIn S, 0 < r e
    · obtain ⟨e,he,pe⟩ := k
      exact (one e pe).trans (single_le_sum (fun e _ => pos e) he)
    push_neg at k
    exact (h.2.2.2 S ne sub).trans_eq
      (sum_congr rfl (fun e he => (same e (not_lt_of_ge (k e he))).symm))
  have zi : y i = 1 := by
    rw [show y i = x i - (x i - 1) / r i * r i from rfl,div_mul_cancel₀ _ pi.ne']
    ring
  refine ⟨fun e he => mem_filter.mpr ⟨mem_univ e,
    lt_of_lt_of_le (mem_filter.mp he).2 (le e)⟩,?_⟩
  intro k
  exact (lt_irrefl (1:ℝ)) ((mem_filter.mp
    (k (mem_filter.mpr ⟨mem_univ i,hr.2 i pi⟩))).2.trans_eq zi)

/-- This is a comparison lemma. The solver need not run the cancellations. -/
theorem bounded (h : Adm A U x) :
    ∃ y, Adm A U y ∧ y ≤ x ∧ ∀ e, y e ≤ (limit V:ℝ) := by
  suffices ∀ n : ℕ, ∀ z, Adm A U z → (big z).card ≤ n →
      ∃ y, Adm A U y ∧ y ≤ z ∧ ∀ e, y e ≤ (limit V:ℝ) from this _ _ h le_rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro z hz hn
    by_cases k : ∀ e, z e ≤ (limit V:ℝ)
    · exact ⟨_,hz,le_rfl,k⟩
    push_neg at k
    obtain ⟨e,p⟩ := k
    obtain ⟨y,hy,t,lt⟩ := decrease hz p
    obtain ⟨w,hw,u,b⟩ := ih _ (lt.trans_le hn) _ hy le_rfl
    exact ⟨_,hw,u.trans t,b⟩

end Multi
