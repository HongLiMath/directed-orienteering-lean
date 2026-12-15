import DirectedOP.DPCells

namespace DirectedOP.DP
variable {V : Type} [DecidableEq V] (J : Instance V) (q : V → Nat) (T : Nat)

def base (vs : List V) : List (Entry V) :=
  vs.flatMap (fun a => vs.map (fun b => ⟨a,b,[]⟩))

def splice (x : V) (e f : Entry V) : Entry V :=
  ⟨e.src, f.dst, e.word ++ x :: f.word⟩

def combine (x : V) (es : List (Entry V)) :=
  es ++ es.flatMap fun e =>
    ((es.filter (fun f => decide (e.dst = x ∧ f.src = x)))).map (splice x e)

/-- The previous layer is evaluated once and shared across all endpoint pairs. -/
def table : List V → List (Entry V)
  | [] => base J.vertices
  | x::xs =>
    let es := table xs
    pack J q T (combine x es)

theorem combine_iff (x : V) (es : List (Entry V)) (e : Entry V) :
    e ∈ combine x es ↔ e ∈ es ∨
      ∃ u ∈ es, ∃ v ∈ es, u.dst = x ∧ v.src = x ∧ splice x u v = e := by
  simp only [combine,List.mem_append,List.mem_flatMap,List.mem_map,List.mem_filter,decide_eq_true_eq]
  grind

theorem pack_limit {es : List (Entry V)} {e : Entry V} (h : e ∈ pack J q T es) :
    e.word.length ≤ J.vertices.length := by
  obtain ⟨k,hk,hmin⟩ := List.mem_filterMap.mp h
  have he := of_decide_eq_true (List.mem_filter.mp (minimum_spec (cost J) hmin).1).2
  subst k
  obtain ⟨a,_,h1⟩ := List.mem_flatMap.mp hk
  obtain ⟨b,_,h2⟩ := List.mem_flatMap.mp h1
  obtain ⟨k,hk,h3⟩ := List.mem_flatMap.mp h2
  obtain ⟨t,_,ht⟩ := List.mem_map.mp h3
  simp only [key,Prod.mk.injEq] at ht
  have := List.mem_range.mp hk
  omega

theorem table_sound {xs : List V} (hn : xs.Nodup) (hd : Desc (priced J q) xs)
    {e : Entry V} (he : e ∈ table J q T xs) :
    Separated (priced J q) e.word ∧ (∀ v ∈ e.word, v ∈ xs) ∧
    e.word.length ≤ J.vertices.length := by
  induction xs generalizing e with
  | nil =>
    obtain ⟨a,_,h⟩ := List.mem_flatMap.mp he
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp h
    exact ⟨separated_empty _,by simp, Nat.zero_le _⟩
  | cons x xs ih =>
    rw [List.nodup_cons] at hn
    obtain ⟨hh,ht⟩ := List.pairwise_cons.mp hd
    rw [table] at he
    have hlen := pack_limit J q T he
    rcases (combine_iff _ _ _).mp (pack_sound J q T he) with hu | ⟨u,hu,v,hv,_,_,rfl⟩
    · obtain ⟨hs,hm,_⟩ := ih hn.2 ht hu
      exact ⟨hs,fun v h => .tail _ (hm v h),hlen⟩
    · obtain ⟨hl,hu',_⟩ := ih hn.2 ht hu
      obtain ⟨hr,hv',_⟩ := ih hn.2 ht hv
      refine ⟨separated_pivot _ hl hr (fun h => hn.1 (hu' _ h))
        (fun h => hn.1 (hv' _ h)) (fun y hy => hh _ (hu' _ hy)),?_,hlen⟩
      intro y hy
      change y ∈ u.word ++ x :: v.word at hy
      rcases List.mem_append.mp hy with h|h
      · exact .tail _ (hu' y h)
      · rcases List.mem_cons.mp h with rfl|h'
        · exact .head _
        · exact .tail _ (hv' _ h')

def Represents (es : List (Entry V)) (a b : V) (w : List V) : Prop :=
  ∃ p, (Entry.mk a b p) ∈ es ∧ p.length = w.length ∧
    score q p = score q w ∧ length J a b p ≤ length J a b w

theorem represents_pack {es : List (Entry V)} {a b : V} {w : List V}
    (hq : ∀ v, q v ≤ T) (hlen : w.length ≤ J.vertices.length)
    (h : Represents J q es a b w) : Represents J q (pack J q T es) a b w := by
  obtain ⟨p,hp,hl,hs,hc⟩ := h
  obtain ⟨⟨i,j,r⟩,hr,hkey,hh⟩ := pack_dominates J q T hp
    (mem_keys J hq (Nat.le_trans (Nat.le_of_eq hl) hlen))
  simp only [key, Prod.mk.injEq] at hkey
  obtain ⟨rfl,rfl,he,he'⟩ := hkey
  exact ⟨r,hr,he.trans hl,he'.trans hs,Rat.le_trans hh hc⟩

omit [DecidableEq V] in
theorem score_join (l r : List V) (x : V) :
    score q (l ++ x::r) = score q l + (q x + score q r) := by
  simp [score]

theorem table_complete (hq : ∀ v, q v ≤ T) (xs : List V) (a b : V) (w : List V)
    (hn : w.Nodup) (hm : ∀ v ∈ w, v ∈ xs) :
    Represents J q (table J q T xs) a b w := by
  induction xs generalizing a b w with
  | nil =>
    have hw : w = [] := by cases w with
      | nil => rfl
      | cons x xs => exact False.elim (List.not_mem_nil (hm x (.head _)))
    subst w
    exact ⟨[],List.mem_flatMap.mpr ⟨a,J.complete a,List.mem_map.mpr
      ⟨b,J.complete b,rfl⟩⟩,rfl,rfl,Rat.le_refl⟩
  | cons x xs ih =>
    rw [table]
    apply represents_pack J q T hq (nodup_bound _ _ hn (fun {v} _ => J.complete v))
    by_cases hx : x ∈ w
    · obtain ⟨l,r,rfl⟩ := List.mem_iff_append.mp hx
      rw [List.nodup_append,List.nodup_cons] at hn
      have hl : ∀ v ∈ l, v ∈ xs := by
        intro v hv
        have hne : v ≠ x := hn.2.2 v hv x (.head _)
        exact (List.mem_cons.mp (hm v (List.mem_append_left _ hv))).resolve_left hne
      have hr : ∀ v ∈ r, v ∈ xs := by
        intro v hv
        have hne : v ≠ x := by rintro rfl; exact hn.2.1.1 hv
        exact (List.mem_cons.mp (hm v (List.mem_append_right _ (.tail _ hv)))).resolve_left hne
      obtain ⟨p,hp,lp,sp,cp⟩ := ih a x l hn.1 hl
      obtain ⟨t,ht,lt,st,ct⟩ := ih x b r hn.2.1.2 hr
      refine ⟨p ++ x::t,(combine_iff _ _ _).mpr (.inr ⟨_,hp,_,ht,rfl,rfl,rfl⟩),?_,?_,?_⟩
      · simp [lp,lt]
      · rw [score_join,score_join,sp,st]
      · rw [join_length,join_length]
        grind
    · have ht : ∀ v ∈ w, v ∈ xs := by
        intro v hv
        exact (List.mem_cons.mp (hm v hv)).resolve_left (by grind)
      obtain ⟨p,hp,h⟩ := ih a b w hn ht
      exact ⟨p,(combine_iff _ _ _).mpr (.inl hp),h⟩

end DirectedOP.DP
