import DirectedOP.Unroll

namespace DirectedOP.MD
open Circle
variable {V : Type} [DecidableEq V]

def bridge (us : List (Action V)) (es : List (Arc V)) :=
  let W := reached us
  es.find? fun e => decide (e.1 ∈ W ∧ e.2 ∉ W)

theorem bridge_none {vs : List V} {us : List (Action V)} {es : List (Arc V)}
    (hw : within vs es) (hr : Rooted vs (reached us) es) (h : bridge us es = none) :
    ∀ v ∈ vs, v ∈ reached us := by
  intro v hv
  apply Classical.byContradiction
  intro hn
  let S := vs.filter fun y => decide (y ∉ reached us)
  have mem (x : V) : x ∈ S ↔ x ∈ vs ∧ x ∉ reached us := by simp [S]
  have hm : v ∈ S := (mem _).mpr ⟨hv,hn⟩
  have he : S ≠ [] := by intro h0;rw [h0] at hm;contradiction
  obtain ⟨e,hem,hs,ht⟩ := hr S he (fun x hx => ((mem x).mp hx).1)
    (fun x hx => ((mem x).mp hx).2)
  have ha : e.1 ∈ reached us := by
    apply Classical.byContradiction
    intro hh
    exact hs ((mem _).mpr ⟨(hw _ hem).1,hh⟩)
  exact List.find?_eq_none.mp h e hem (decide_eq_true ⟨ha,((mem _).mp ht).2⟩)

theorem bridge_some {us : List (Action V)} {es : List (Arc V)} {e : Arc V}
    (h : bridge us es = some e) :
    e ∈ es ∧ e.1 ∈ reached us ∧ e.2 ∉ reached us := by
  have hm := List.find?_some h
  exact ⟨List.mem_of_find?_eq_some h, of_decide_eq_true hm⟩

theorem rooted_after {vs : List V} {us : List (Action V)} {es rest : List (Arc V)}
    {q : Circle V} (hr : Rooted vs (reached us) es)
    (hm : ∀ v, v ∈ reached (graft q us) ↔ v ∈ reached us ∨ v ∈ q.labels)
    (he : ∀ u ∈ es, u ∈ rest ∨ (u.1 ∈ q.labels ∧ u.2 ∈ q.labels)) :
    Rooted vs (reached (graft q us)) rest := by
  intro S hn hs hd
  obtain ⟨e,hx,h1,h2⟩ := hr S hn hs (fun v hv hh => hd v hv ((hm _).mpr (.inl hh)))
  refine ⟨e,?_,h1,h2⟩
  exact (he e hx).resolve_right (fun h => hd e.2 h2 ((hm _).mpr (.inr h.2)))

def euler (es : List (Arc V)) (us : List (Action V)) : Nat → List (Action V)
  | 0 => us
  | k+1 =>
    match bridge us es with
    | none => us
    | some e =>
      let z := trail es e
      euler z.rest (graft ⟨e.1,z.path⟩ us) k

def Realized (J : Instance V) (vs D : List V) (es : List (Arc V))
    (us out : List (Action V)) :=
  CoversDepots vs D out ∧ (∀ v ∈ vs, v ∈ reached out) ∧
  actionCost J out ≤ actionCost J us + arcTotal J.d es ∧
  (reached out).length ≤ (reached us).length + es.length

omit [DecidableEq V] in
theorem realized_stop (J : Instance V) {vs D : List V}
    {es : List (Arc V)} {us : List (Action V)}
    (hc : CoversDepots vs D us) (hd : ∀ v ∈ vs, v ∈ reached us) :
    Realized J vs D es us us := by
  have hn : 0 ≤ arcTotal J.d es := total.nonneg (fun e _ => J.nonneg _ _)
  exact ⟨hc,hd,by grind,Nat.le_add_right _ _⟩

theorem euler_spec (J : Instance V) {vs D : List V} {es : List (Arc V)}
    {us : List (Action V)} (hw : within vs es) (hb : Balanced es)
    (hr : Rooted vs (reached us) es) (hc : CoversDepots vs D us)
    (k : Nat) (hk : es.length ≤ k) :
    Realized J vs D es us (euler es us k) := by
  induction k generalizing es us with
  | zero =>
    rw [euler]
    apply realized_stop J hc
    have he : es = [] := by simpa using hk
    exact bridge_none hw hr (by rw [he];rfl)
  | succ k ih =>
    rw [euler]
    cases he : bridge us es with
    | none => exact realized_stop J hc (bridge_none hw hr he)
    | some e =>
      obtain ⟨hm,hx,_⟩ := bridge_some he
      obtain ⟨hW,hB,hv,_,hu,hcost,hlen⟩ := trail_spec hw hb hm
      let q := circuit es e
      let r := (trail es e).rest
      obtain ⟨hA,hmem,heq,hsize⟩ := graft_spec q us hx hv hc.1
      have hc' : CoversDepots vs D (graft q us) :=
        ⟨hA,fun v h => (hmem v).mpr (.inl (hc.2 v h))⟩
      have hR : Rooted vs (reached (graft q us)) r := rooted_after hr hmem hu
      have hlen' : r.length + q.labels.length = es.length := hlen
      have hpos : 0 < q.labels.length := Nat.zero_lt_succ _
      obtain ⟨hv',hm',he',hl'⟩ := ih hW hB hR hc' (by change r.length ≤ k; omega)
      change Realized J vs D es us (euler r (graft q us) k)
      refine ⟨hv',hm',?_,?_⟩
      · have eq1 : arcTotal J.d es = q.cost J + arcTotal J.d r := hcost J
        have eq2 := heq J
        change actionCost J (euler r (graft q us) k) ≤ actionCost J (graft q us) + arcTotal J.d r at he'
        grind
      · change (reached (euler r (graft q us) k)).length ≤ (reached (graft q us)).length+r.length at hl'
        omega

def trivial (v : V) : Action V := ⟨v,⟨v,[]⟩⟩

omit [DecidableEq V] in
theorem trivial_cost (J : Instance V) (D : List V) : actionCost J (D.map trivial) = 0 := by
  rw [actionCost,total.map]
  apply Eq.trans _ (total.zero D)
  apply total.congr
  intro v _
  exact J.diag v

omit [DecidableEq V] in
theorem trivial_reached (D : List V) : reached (D.map trivial) = D := by
  induction D with
  | nil => rfl
  | cons v vs ih => rw [List.map_cons,reached_cons,ih];rfl

def unpack (D : List V) (es : List (Arc V)) := euler es (D.map trivial) es.length

theorem unpack_spec (J : Instance V) {vs D : List V} {es : List (Arc V)}
    (hd : ∀ v ∈ D, v ∈ vs) (he : EulerCover vs D es) :
    let out := unpack D es
    CoversDepots vs D out ∧ (∀ v ∈ vs, v ∈ reached out) ∧
    actionCost J out ≤ arcTotal J.d es ∧ (reached out).length ≤ D.length + es.length := by
  obtain ⟨hw,hb,hr⟩ := he
  have h0 : CoversDepots vs D (D.map trivial) := by
    refine ⟨?_,by rw [trivial_reached];exact fun _ h => h⟩
    intro u hu
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hu
    refine ⟨hv,.head _,?_⟩
    intro w h
    have : w = v := List.mem_singleton.mp h
    exact hd _ (this.symm ▸ hv)
  have h1 : Rooted vs (reached (D.map trivial)) es := by rwa [trivial_reached]
  have hh := euler_spec J hw hb h1 h0 _ (Nat.le_refl _)
  unfold Realized at hh
  rw [trivial_reached,trivial_cost,Rat.zero_add] at hh
  exact hh

end DirectedOP.MD
