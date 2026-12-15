import DirectedOP.Drain
namespace DirectedOP.MD
open Circle

variable {V : Type} [DecidableEq V]

def trail (es : List (Arc V)) (e : Arc V) :=
  let r := es.erase e
  follow e.2 e.1 r r.length

def circuit (es : List (Arc V)) (e : Arc V) : Circle V :=
  ⟨e.1,(trail es e).path⟩

theorem trail_spec {vs : List V} {es : List (Arc V)} {e : Arc V}
    (hw : within vs es) (hb : Balanced es) (he : e ∈ es) :
    let r := (trail es e).rest
    let q := circuit es e
    within vs r ∧ Balanced r ∧ (∀ v ∈ q.labels, v ∈ vs) ∧ e.2 ∈ q.labels ∧
    (∀ u ∈ es, u ∈ r ∨ (u.1 ∈ q.labels ∧ u.2 ∈ q.labels)) ∧
    (∀ J : Instance V, arcTotal J.d es = q.cost J + arcTotal J.d r) ∧
    r.length + q.labels.length = es.length := by
  obtain ⟨x,y⟩ := e
  obtain ⟨hx,hy⟩ := hw _ he
  have ht : TraceOK vs y x (es.erase (x,y)) (trail es (x,y)) :=
    follow_spec _ (Nat.le_refl _) hy (fun u h => hw _ (List.mem_of_mem_erase h))
      (drains_erase (drains_refl hb) he)
  obtain ⟨hW,hB,hp,hm,hused,hc,hl⟩ := ht
  refine ⟨hW,hB,?_,hm,?_,?_,?_⟩
  · intro v hv
    rcases List.mem_cons.mp hv with rfl|hv
    · exact hx
    · exact hp _ hv
  · intro u hu
    by_cases h : u = (x,y)
    · subst u;exact .inr ⟨.head _,hm⟩
    exact hused u ((List.mem_erase_of_ne h).mpr hu)
  · intro J
    have h := hc J.d x
    rw [arc_cost] at h
    rw [remove_arc he]
    exact h
  · have := List.length_pos_of_mem he
    rw [List.length_erase_of_mem he] at hl
    simp only [circuit, labels, List.length_cons]
    omega

def joinAt (u : Action V) (q : Circle V) : Action V :=
  ⟨u.atLabel, ⟨q.base,u.walk.rotated q.base ++ q.base :: q.body⟩⟩

theorem joinAt_mem {u : Action V} {q : Circle V} (hx : q.base ∈ u.walk.labels) (v : V) :
    v ∈ (joinAt u q).walk.labels ↔ v ∈ u.walk.labels ∨ v ∈ q.labels := by
  rw [u.walk.rotate_mem q.base hx]
  simp only [joinAt,labels,List.mem_cons,List.mem_append]
  grind

theorem joinAt_cost (J : Instance V) {u : Action V} {q : Circle V}
    (hx : q.base ∈ u.walk.labels) :
    (joinAt u q).walk.cost J = u.walk.cost J + q.cost J := by
  change length J q.base q.base (u.walk.rotated q.base ++ q.base :: q.body) = _
  rw [join_length, rotate_cost J _ _ hx]
  rfl

def reached (us : List (Action V)) : List V := us.flatMap fun u => u.walk.labels

def CoversDepots (vs D : List V) (us : List (Action V)) :=
  (∀ u ∈ us, u.atLabel ∈ D ∧ u.atLabel ∈ u.walk.labels ∧ ∀ v ∈ u.walk.labels, v ∈ vs) ∧
  ∀ v ∈ D, v ∈ reached us

def graft (q : Circle V) : List (Action V) → List (Action V)
  | [] => []
  | u::us => if q.base ∈ u.walk.labels then joinAt u q :: us else u::graft q us

omit [DecidableEq V] in
theorem reached_cons (u : Action V) (us : List (Action V)) :
    reached (u::us) = u.walk.labels ++ reached us := by simp [reached]

theorem graft_spec {vs D : List V} (q : Circle V) (us : List (Action V))
    (hx : q.base ∈ reached us) (hq : ∀ v ∈ q.labels, v ∈ vs)
    (hs : ∀ u ∈ us, u.atLabel ∈ D ∧ u.atLabel ∈ u.walk.labels ∧ ∀ v ∈ u.walk.labels, v ∈ vs) :
    (∀ u ∈ graft q us, u.atLabel ∈ D ∧ u.atLabel ∈ u.walk.labels ∧ ∀ v ∈ u.walk.labels, v ∈ vs) ∧
    (∀ v, v ∈ reached (graft q us) ↔ v ∈ reached us ∨ v ∈ q.labels) ∧
    (∀ J : Instance V, actionCost J (graft q us) = actionCost J us + q.cost J) ∧
    (reached (graft q us)).length = (reached us).length + q.labels.length := by
  induction us with
  | nil => contradiction
  | cons u us ih =>
    rw [reached_cons] at hx
    rw [graft]
    obtain ⟨hd,hm,hw⟩ := hs u (.head _)
    split
    · rename_i h
      refine ⟨?_,?_,?_,?_⟩
      · intro z hz
        rcases List.mem_cons.mp hz with rfl|hz
        · refine ⟨hd,(joinAt_mem h _).mpr (.inl hm),?_⟩
          intro v hv
          exact ((joinAt_mem h v).mp hv).elim (hw v) (hq v)
        · exact hs z (.tail _ hz)
      · intro v
        rw [reached_cons,reached_cons,List.mem_append,joinAt_mem h,List.mem_append]
        grind
      · intro J
        unfold actionCost
        rw [total,total,joinAt_cost J h]
        grind
      · have hr := locate_spec q.base u.walk.labels h
        rw [reached_cons,reached_cons]
        simp only [List.length_append,joinAt,labels,List.length_cons,rotated]
        have he := congrArg List.length hr
        simp only [labels,List.length_cons,List.length_append] at he
        omega
    · rename_i h
      obtain ⟨h1,h2,h3,h4⟩ := ih ((List.mem_append.mp hx).resolve_left h)
        (fun z hz => hs z (.tail _ hz))
      refine ⟨?_,?_,?_,?_⟩
      · intro z hz
        rcases List.mem_cons.mp hz with rfl|hz
        · exact ⟨hd,hm,hw⟩
        · exact h1 _ hz
      · intro v
        rw [reached_cons,reached_cons,List.mem_append,h2,List.mem_append]
        grind
      · intro J
        specialize h3 J
        unfold actionCost at *
        rw [total,total,h3]
        grind
      · rw [reached_cons,reached_cons,List.length_append,List.length_append]
        omega

end DirectedOP.MD
