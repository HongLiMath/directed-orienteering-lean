import DirectedOP.DepotLP
namespace DirectedOP

variable {V : Type}

theorem total_perm {α : Type} {l r : List α} (p : l.Perm r) (f : α → Rat) :
    total f l = total f r := by
  induction p with
  | nil => rfl
  | cons x h ih => rw [total,total,ih]
  | swap x y l => simp only [total];grind
  | trans a b ha hb => exact ha.trans hb

namespace MD
open Circle

variable [DecidableEq V]

theorem remove_arc {es : List (Arc V)} {e : Arc V} (he : e ∈ es) (f : V → V → Rat) :
    arcTotal f es = f e.1 e.2 + arcTotal f (es.erase e) :=
  total_perm (List.perm_cons_erase he) _

def Drains (es : List (Arc V)) (s t : V) :=
  ∀ v, arcTotal (enters [v]) es + bit [v] s =
       arcTotal (leaves [v]) es + bit [v] t

theorem drains_refl {es : List (Arc V)} {s : V} (h : Balanced es) : Drains es s s :=
  fun v => congrArg (· + bit [v] s) (h v)

theorem drains_end {es : List (Arc V)} {s : V} (h : Drains es s s) : Balanced es := by
  intro v
  exact Rat.add_right_cancel _ (h v)

theorem drains_erase {es : List (Arc V)} {s t z : V} (h : Drains es s t)
    (he : (s,z) ∈ es) : Drains (es.erase (s,z)) z t := by
  intro v
  have hv := h v
  rw [remove_arc he,remove_arc he] at hv
  have hw := net_arc [v] s z
  dsimp only at hv
  grind

theorem outgoing_exists {es : List (Arc V)} {s t : V} (h : Drains es s t)
    (hne : s ≠ t) : ∃ e ∈ es, e.1 = s := by
  apply Classical.byContradiction
  intro hn
  have hz : arcTotal (leaves [s]) es = 0 := by
    apply Eq.trans _ (total.zero es)
    apply total.congr
    intro e he
    have hne' : e.1 ≠ s := fun h => hn ⟨e,he,h⟩
    simp [leaves,enters,hne']
  have hp : 0 ≤ arcTotal (enters [s]) es := by
    apply total.nonneg
    intro e _
    unfold enters
    split <;> decide
  have hs := h s
  rw [hz] at hs
  simp only [bit,List.mem_singleton,if_neg (Ne.symm hne)] at hs
  grind

def next? (s : V) (es : List (Arc V)) := es.find? (fun e => decide (e.1 = s))

theorem next_exists {es : List (Arc V)} {s t : V} (h : Drains es s t)
    (hne : s ≠ t) : ∃ z, next? s es = some (s,z) ∧ (s,z) ∈ es := by
  obtain ⟨e,he,hsrc⟩ := outgoing_exists h hne
  unfold next?
  cases ha : es.find? (fun e => decide (e.1 = s)) with
  | none =>
    have := List.find?_eq_none.mp ha _ he
    simp [hsrc] at this
  | some a =>
    obtain ⟨x,z⟩ := a
    have hsrc' := List.find?_some ha
    have hx : x = s := of_decide_eq_true hsrc'
    subst x
    exact ⟨z,rfl,List.mem_of_find?_eq_some ha⟩

structure Trail (V : Type) where
  path : List V
  rest : List (Arc V)

/-- Continue a trail to t after consuming the initial edge. -/
def follow (s t : V) (es : List (Arc V)) : Nat → Trail V
  | 0 => ⟨[],es⟩
  | k+1 =>
    if s = t then ⟨[],es⟩
    else
      match next? s es with
      | none => ⟨[],es⟩
      | some e =>
        let u := follow e.2 t (es.erase e) k
        ⟨s::u.path,u.rest⟩

def TraceOK (vs : List V) (s t : V) (es : List (Arc V)) (z : Trail V) : Prop :=
  within vs z.rest ∧ Balanced z.rest ∧
  (∀ v ∈ z.path, v ∈ vs) ∧ s ∈ t::z.path ∧
  (∀ e ∈ es, e ∈ z.rest ∨ (e.1 ∈ t::z.path ∧ e.2 ∈ t::z.path)) ∧
  (∀ (c : V → V → Rat) u, c u s + arcTotal c es =
    arcSum c u t z.path + arcTotal c z.rest) ∧
  z.rest.length + z.path.length = es.length

theorem follow_spec {vs : List V} {s t : V} {es : List (Arc V)} (k : Nat)
    (hk : es.length ≤ k) (hs : s ∈ vs) (hw : within vs es) (hd : Drains es s t) :
    TraceOK vs s t es (follow s t es k) := by
  induction k generalizing es s with
  | zero =>
    have he : es = [] := by simpa using hk
    have hst : s = t := by
      apply Classical.byContradiction
      intro hh
      obtain ⟨e,hm,_⟩ := outgoing_exists hd hh
      rw [he] at hm
      contradiction
    subst s
    rw [follow]
    exact ⟨hw,drains_end hd,by simp,.head _,fun e he => .inl he,
      fun _ _ => rfl,by simp⟩
  | succ k ih =>
    rw [follow]
    split
    · rename_i he
      subst s
      exact ⟨hw,drains_end hd,by simp,.head _,fun e he => .inl he,
        fun _ _ => rfl,by simp⟩
    · rename_i hne
      obtain ⟨z,hfind,hm⟩ := next_exists hd hne
      rw [hfind]
      have hlen := List.length_erase_of_mem hm
      have hpos := List.length_pos_of_mem hm
      have hw' : within vs (es.erase (s,z)) := fun e h => hw e (List.mem_of_mem_erase h)
      obtain ⟨hW,hB,hp,hz,hx,hc,hl⟩ :=
        ih (by omega : (es.erase (s,z)).length ≤ k) (hw _ hm).2 hw' (drains_erase hd hm)
      let r := follow z t (es.erase (s,z)) k
      change TraceOK vs s t es ⟨s::r.path,r.rest⟩
      refine ⟨hW,hB,?_,.tail _ (.head _),?_,?_,?_⟩
      · intro v hv
        rcases List.mem_cons.mp hv with rfl|hv
        · exact hs
        · exact hp v hv
      · intro e he
        by_cases heq : e = (s,z)
        · subst e
          change z ∈ t::r.path at hz
          right
          simp only [List.mem_cons] at hz ⊢
          grind
        · rcases hx e ((List.mem_erase_of_ne heq).mpr he) with hu|⟨h1,h2⟩
          · exact .inl hu
          · right
            unfold r
            simp only [List.mem_cons] at h1 h2 ⊢
            grind
      · intro c u
        change c u s + arcTotal c es = arcSum c u t (s::r.path) + arcTotal c r.rest
        rw [remove_arc hm,arcSum]
        have heq : c s z + arcTotal c (es.erase (s,z)) =
            arcSum c s t r.path + arcTotal c r.rest := hc c s
        dsimp only
        grind
      · dsimp only at hl
        simp only [List.length_cons,r]
        omega

end MD
end DirectedOP
