import DirectedOP.Euler

/-! The unused arcs are independent of edge costs. This lets us compare
two test metrics to show that decomposition never creates a forbidden arc. -/
namespace DirectedOP.MD
variable {V : Type} [DecidableEq V]

theorem euler_residual {vs D : List V} {es : List (Arc V)} {us : List (Action V)}
    (hw : within vs es) (hb : Balanced es)
    (hc : ∀ u ∈ us, u.atLabel ∈ D ∧ u.atLabel ∈ u.walk.labels ∧ ∀ v ∈ u.walk.labels, v ∈ vs)
    (k : Nat) :
    ∃ r, ∀ J : Instance V, actionCost J (euler es us k) + arcTotal J.d r =
      actionCost J us + arcTotal J.d es := by
  induction k generalizing es us with
  | zero => exact ⟨es,fun _ => rfl⟩
  | succ k ih =>
    rw [euler]
    cases he : bridge us es with
    | none => exact ⟨es,fun _ => rfl⟩
    | some e =>
      obtain ⟨hm,hx,_⟩ := bridge_some he
      obtain ⟨hW,hB,hv,_,_,hcost,_⟩ := trail_spec hw hb hm
      let q := circuit es e
      let r := (trail es e).rest
      obtain ⟨hA,_,heq,_⟩ := graft_spec q us hx hv hc
      obtain ⟨s,p⟩ := ih hW hB hA
      refine ⟨s,fun J => ?_⟩
      change actionCost J (euler r (graft q us) k) + arcTotal J.d s = _
      have e1 : arcTotal J.d es = q.cost J + arcTotal J.d r := hcost J
      rw [p J,heq J,e1,Rat.add_assoc]

theorem unpack_residual {vs D : List V} {es : List (Arc V)}
    (hd : ∀ v ∈ D, v ∈ vs) (he : EulerCover vs D es) :
    ∃ r, ∀ J : Instance V, actionCost J (unpack D es) + arcTotal J.d r = arcTotal J.d es := by
  have hc : ∀ u ∈ D.map trivial, u.atLabel ∈ D ∧ u.atLabel ∈ u.walk.labels ∧
      ∀ v ∈ u.walk.labels, v ∈ vs := by
    intro u hu
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hu
    refine ⟨hv,.head _,?_⟩
    intro w h
    have e : w = v := List.mem_singleton.mp h
    exact hd _ (e.symm ▸ hv)
  obtain ⟨r,h⟩ := euler_residual he.1 he.2.1 hc es.length
  exact ⟨r,fun J => by rw [unpack,h J,trivial_cost,Rat.zero_add]⟩

variable {G H : Instance V}

omit [DecidableEq V] in
theorem longer (m : ∀ x y, G.d x y ≤ H.d x y) (s t : V) (xs : List V) :
    length G s t xs ≤ length H s t xs := by
  induction xs generalizing s with
  | nil => exact m _ _
  | cons u xs ih =>
    rw [length,length]
    have := ih u
    have := m s u
    grind

omit [DecidableEq V] in
theorem more (m : ∀ x y, G.d x y ≤ H.d x y) (us : List (Action V)) :
    actionCost G us ≤ actionCost H us :=
  total.mono fun _ _ => longer m _ _ _

omit [DecidableEq V] in
theorem each_equal (m : ∀ x y, G.d x y ≤ H.d x y) {us : List (Action V)}
    (e : actionCost G us = actionCost H us) :
    ∀ u ∈ us, u.walk.cost G = u.walk.cost H := by
  induction us with
  | nil => simp
  | cons v vs ih =>
    change v.walk.cost G + actionCost G vs = v.walk.cost H + actionCost H vs at e
    have a : v.walk.cost G ≤ v.walk.cost H := longer m _ _ _
    have b := more m vs
    intro u k
    rcases List.mem_cons.mp k with rfl|k
    · grind
    exact ih (by grind) _ k

theorem unpack_equal {vs D : List V} {es : List (Arc V)}
    (hd : ∀ v ∈ D, v ∈ vs) (he : EulerCover vs D es)
    (m : ∀ x y, G.d x y ≤ H.d x y) (e : arcTotal G.d es = arcTotal H.d es) :
    ∀ u ∈ unpack D es, u.walk.cost G = u.walk.cost H := by
  obtain ⟨r,k⟩ := unpack_residual hd he
  have a := k G
  have b := k H
  have x := more m (unpack D es)
  have y : arcTotal G.d r ≤ arcTotal H.d r := total.mono fun _ _ => m _ _
  apply each_equal m
  grind

end DirectedOP.MD
