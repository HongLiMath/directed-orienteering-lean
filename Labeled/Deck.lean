import Labeled.Tariff
open Finset
open scoped Classical
noncomputable section
namespace Multi.Core
open PathTSP.Exact
variable {X I : Type} [Fintype X] [DecidableEq X] [DecidableEq I]
  {C : Core X I} {u v : X} {S T : Finset X} {i : I}
  {H : Finset (Block X)} {A : Block X}

abbrev Place (X : Type) := X × Bool
abbrev Line (X : Type) := (Edge X ⊕ Edge X) ⊕ X ⊕ X
def direction : Line X → Edge (Place X)
  | .inl (.inl e) => ((e.1,false),(e.2,false))
  | .inl (.inr e) => ((e.1,true),(e.2,true))
  | .inr (.inl x) => ((x,true),(x,false))
  | .inr (.inr x) => ((x,false),(x,true))

def descent (C : Core X I) (H : Finset (Block X)) (v : X) :=
  max (-(drift id (C.lower H) v)) 0
def ascent (C : Core X I) (H : Finset (Block X)) (v : X) :=
  max (drift id (C.lower H) v) 0

def deck (C : Core X I) (H : Finset (Block X)) : Track (Place X) (Line X) where
  ends := direction
  mass := Sum.elim (Sum.elim (C.lower H) (C.trim H)) (Sum.elim (C.descent H) (C.ascent H))
  fee := Sum.elim (Sum.elim C.tariff C.tariff) fun _ => 0

theorem balance_trim (h : C.Sound) (H : Finset (Block X)) (v : X) :
    drift id (C.trim H) v = -drift id (C.lower H) v := by
  change drift id ((C.flow-C.lower H)-(C.saved H).solve) v = _
  rw [drift_sub,drift_sub]
  have a := (equal_iff _).mpr h.feasible.2.2.1 v
  have b := (equal_iff _).mpr (h.savings_bal H) v
  simp only [drift,a,b,sub_self,zero_sub,sub_zero]

theorem deck_through (C : Core X I) (H : Finset (Block X)) (v : X) (b : Bool) :
    (C.deck H).through (v,b) =
      if b then inflow id (C.trim H) v + C.ascent H v
      else inflow id (C.lower H) v + C.descent H v := by
  cases b <;> simp [Track.through,inflow,atPoint,deck,direction,Fintype.sum_sum_type,Line]

theorem deck_out (C : Core X I) (H : Finset (Block X)) (v : X) (b : Bool) :
    outflow (C.deck H).ends (C.deck H).mass (v,b) =
      if b then outflow id (C.trim H) v + C.descent H v
      else outflow id (C.lower H) v + C.ascent H v := by
  cases b <;> simp [outflow,atPoint,deck,direction,Fintype.sum_sum_type,Line]

theorem Sound.deck_ok (h : C.Sound) (H : Finset (Block X)) : (C.deck H).OK := by
  constructor
  · rintro ((e|e)|v|v)
    · exact h.lower_nn H e
    · exact h.trim_nn H e
    · exact le_max_right _ _
    exact le_max_right _ _
  · rintro ((e|e)|v|v)
    · exact h.tariff_nn e
    · exact h.tariff_nn e
    · exact le_rfl
    exact le_rfl
  rintro ⟨v,b⟩
  change (C.deck H).through _ = _
  rw [deck_through,deck_out]
  have t := balance_trim h H v
  have k : C.ascent H v - C.descent H v = drift id (C.lower H) v := by
    unfold ascent descent
    rcases le_total (drift id (C.lower H) v) 0 with g|g
    · rw [max_eq_right g,max_eq_left (neg_nonneg.mpr g),zero_sub,neg_neg]
    rw [max_eq_left g,max_eq_right (neg_nonpos.mpr g),sub_zero]
  unfold drift at t k
  cases b <;> simp only [Bool.false_eq_true,if_false,if_true] <;> linarith

theorem Sound.deck_cost (h : C.Sound) (H : Finset (Block X)) :
    (C.deck H).total ≤ C.full := by
  rw [← h.tariff_total]
  simp only [Track.total,Line,Fintype.sum_sum_type,deck,Sum.elim_inl,Sum.elim_inr,
    zero_mul,sum_const_zero,add_zero,← sum_add_distrib]
  apply sum_le_sum
  intro e _
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ (h.tariff_nn e)
  have m := h.trim_le H e
  unfold upper at m
  linarith

theorem Sound.no_lift (h : C.Sound) (H : Finset (Block X)) (j : v ∈ C.clients) :
    C.ascent H v = 0 := by
  apply max_eq_right
  rw [← Rat.cast_nonpos (K:=ℝ),drift_divg]
  exact h.drain H j

theorem Sound.client_through (h : C.Sound) (H : Finset (Block X)) (j : v ∈ C.clients)
    (k : 0 < C.weight v) : (C.deck H).through (v,true) ≤ 1 := by
  rw [deck_through,if_pos rfl,h.no_lift H j,add_zero,← h.singleton_mass v k]
  exact atPoint_le _ (fun e => (h.trim_le H e).trans (sub_le_self _ (h.lower_nn H e))) v

end Multi.Core
