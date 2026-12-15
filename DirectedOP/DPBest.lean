import DirectedOP.DPRun

namespace DirectedOP
variable {V : Type} [DecidableEq V]

def distinct : List V → List V
  | [] => []
  | x::xs => if x ∈ xs then distinct xs else x :: distinct xs

theorem distinct_mem (v : V) (xs : List V) : v ∈ distinct xs ↔ v ∈ xs := by
  induction xs with
  | nil => simp [distinct]
  | cons x xs ih =>
    rw [distinct]
    split <;> simp only [List.mem_cons,ih] <;> grind

theorem distinct_nodup (xs : List V) : (distinct xs).Nodup := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih =>
    rw [distinct]
    split
    · exact ih
    · rw [List.nodup_cons,distinct_mem]
      exact ⟨by assumption,ih⟩

theorem distinct_sub (xs : List V) : (distinct xs).Sublist xs := by
  induction xs with
  | nil => exact .slnil
  | cons x xs ih =>
    rw [distinct]
    split
    · exact .cons _ ih
    · exact .cons₂ _ ih

namespace DP
variable (J : Instance V) (q : V → Nat) (T : Nat) (a b : V) (H : Rat)

def pass (e : Entry V) : Prop := e.src = a ∧ e.dst = b ∧ cost J e ≤ H
instance (e : Entry V) : Decidable (pass J a b H e) := by unfold pass; infer_instance

def pool :=
  (table J q T (priceOrder (priced J q) J.vertices)).filter
    fun e => decide (pass J a b H e)

def neg (e : Entry V) := -total (priced J q).w e.word
def win := minimumBy (neg J q) (pool J q T a b H)

def bestWord :=
  match win J q T a b H with
  | none => []
  | some e => e.word

theorem pool_dominates (hq : ∀ x, q x ≤ T) {xs : List V}
    (hc : length J a b xs ≤ H) :
    ∃ e ∈ pool J q T a b H, value (priced J q) xs = total (priced J q).w e.word := by
  let I := priced J q
  let vs := priceOrder I J.vertices
  have hm : ∀ x ∈ distinct xs, x ∈ vs :=
    fun x _ => (price_order_spec I J.vertices).2.mem_iff.mpr (J.complete x)
  obtain ⟨p,hp,_,hs,hcost⟩ := table_complete J q T hq vs a b _ (distinct_nodup xs) hm
  have hd := shortcut_length J a b (distinct_sub xs)
  have hpass : pass J a b H ⟨a,b,p⟩ := ⟨rfl,rfl,Rat.le_trans hcost (Rat.le_trans hd hc)⟩
  refine ⟨⟨a,b,p⟩,List.mem_filter.mpr ⟨hp,decide_eq_true hpass⟩,?_⟩
  change value (priced J q) xs = total (priced J q).w p
  rw [← value_same (priced J q) (fun x => distinct_mem x xs),
      ← total_w_eq _ (distinct_nodup xs), cast_score,cast_score,hs]

theorem best_spec (hq : ∀ x, q x ≤ T) (hb : J.d a b ≤ H) :
    let w := bestWord J q T a b H
    length J a b w ≤ H ∧ w.length ≤ J.vertices.length ∧ Separated (priced J q) w ∧
      ∀ xs, length J a b xs ≤ H → value (priced J q) xs ≤ total (priced J q).w w := by
  obtain ⟨e,he,_⟩ := pool_dominates J q T a b H hq (xs:=[]) hb
  obtain ⟨z,hz,hm,_⟩ := min_exists (neg J q) he
  have hw : bestWord J q T a b H = z.word := by
    unfold bestWord win
    rw [hz]
  rw [hw]
  obtain ⟨ht,hpass⟩ := List.mem_filter.mp hm
  have hp : pass J a b H z := of_decide_eq_true hpass
  obtain ⟨hd,hperm⟩ := price_order_spec (priced J q) J.vertices
  obtain ⟨hs,_,hl⟩ := table_sound J q T (hperm.nodup_iff.mpr J.once) hd ht
  have hc := hp.2.2
  unfold cost at hc
  rw [hp.1,hp.2.1] at hc
  refine ⟨hc,hl,hs,?_⟩
  intro xs hxs
  obtain ⟨f,hf,hsc⟩ := pool_dominates J q T a b H hq hxs
  have h := (minimum_spec (neg J q) hz).2 f hf
  unfold neg at h
  grind

def response :=
  Decomp.build (priced J q) (bestWord J q T a b H)

theorem response_spec (hq : ∀ x, q x ≤ T) (hb : J.d a b ≤ H) :
    let z := response J q T a b H
    Decomp.cost J a b z ≤ H ∧ z.size ≤ J.vertices.length ∧
    (∀ v, z.covered v → J.d v b ≤ H) ∧
    ∀ xs, length J a b xs ≤ H → value (priced J q) xs ≤ Decomp.price (priced J q) z := by
  obtain ⟨hc,hl,hs,hp⟩ := best_spec J q T a b H hq hb
  obtain ⟨hc',hl',hv,hh⟩ := Decomp.build_spec (priced J q) J a b _ hs
  exact ⟨hc'.symm ▸ hc,Nat.le_trans (Nat.le_of_eq hl') hl,
    fun v h => eligible_of_length J a b hc v (hv v h),
    fun xs h => Rat.le_trans (hp xs h) hh⟩

end DP
end DirectedOP
