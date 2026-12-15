import DirectedOP.ReductionToTours

namespace DirectedOP.Linear
variable {V : Type} [DecidableEq V]

/-- Restrict a function to a stored table before eliminating the next variable. -/
def store (xs : List V) (f : Vec V) : Vec V :=
  let entries := xs.map fun x => (x,f x)
  fun x => readVec x entries

theorem lookup {xs : List V} {x : V} (hx : x ∈ xs) (f : Vec V) :
    store xs f x = f x := by
  unfold store
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    simp only [List.map_cons,readVec]
    split
    · grind
    · apply ih;grind

theorem dot_store (xs : List V) (f g : Vec V) :
    dot (store xs f) g xs = dot f g xs := by
  apply total.congr
  intro v hv
  rw [lookup hv]

theorem dot_remove {xs : List V} {x : V} (hx : x ∈ xs) (f g : Vec V) :
    dot f g xs = f x * g x + dot f g (xs.erase x) := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    by_cases h : y = x
    · subst y
      rw [List.erase_cons_head]
      rfl
    · have hs := ih (by grind)
      rw [List.erase_cons_tail (by simp [h])]
      unfold dot at *
      rw [total,total,hs]
      grind

def eliminate (xs : List V) (x : V) (p f : Vec V) :=
  let scale := f x / p x
  store xs (fun v => f v - scale * p v)

def extend (xs : List V) (x : V) (p w : Vec V) : Vec V :=
  let s := -dot p w xs / p x
  fun v => if v = x then s else w v

theorem dot_extend {xs : List V} {x : V} (hn : xs.Nodup) (hx : x ∈ xs) (p f w : Vec V) :
    dot f (extend (xs.erase x) x p w) xs =
    f x * (-dot p w (xs.erase x) / p x) + dot f w (xs.erase x) := by
  rw [dot_remove hx]
  have h : extend (xs.erase x) x p w x = -dot p w (xs.erase x) / p x := if_pos rfl
  rw [h]
  apply congrArg (f x * (-dot p w (xs.erase x) / p x) + ·)
  apply total.congr
  intro y hy
  have hne : y ≠ x := by
    rintro rfl
    exact (List.Nodup.not_mem_erase hn) hy
  unfold extend
  simp only [if_neg hne]

theorem satisfy_pivot {xs : List V} {x : V} (hn : xs.Nodup) (hx : x ∈ xs)
    {p : Vec V} (hp : p x ≠ 0) (w : Vec V) :
    dot p (extend (xs.erase x) x p w) xs = 0 := by
  rw [dot_extend hn hx,Rat.mul_comm (p x),Rat.div_mul_cancel hp,Rat.neg_add_cancel]

theorem satisfy_other {xs : List V} {x : V} (hn : xs.Nodup) (hx : x ∈ xs)
    {p : Vec V} (hp : p x ≠ 0) (f w : Vec V)
    (he : dot (eliminate (xs.erase x) x p f) w (xs.erase x) = 0) :
    dot f (extend (xs.erase x) x p w) xs = 0 := by
  let ys := xs.erase x
  rw [dot_extend hn hx]
  unfold eliminate at he
  dsimp only at he
  rw [dot_store,dot_comm,dot_sub,dot_scale,dot_comm w f,dot_comm w p] at he
  have hq : f x * (-dot p w ys / p x) = -(f x/p x * dot p w ys) := by
    rw [Rat.div_def,Rat.div_def]
    grind
  change f x * (-dot p w ys / p x) + dot f w ys = 0
  rw [hq]
  unfold ys
  grind

omit [DecidableEq V] in
theorem homogeneous_zero {xs : List V} (p w : Vec V) (hp : ∀ v ∈ xs, p v = 0) :
    dot p w xs = 0 := by
  apply Eq.trans _ (total.zero xs)
  apply total.congr
  intro v hv
  rw [hp v hv,Rat.zero_mul]

/-- A nonzero vector in the null space of a wide matrix. One coordinate
is exactly one. Each pivot deletes an equation and a column. -/
def kernel (xs : List V) : List (Vec V) → Vec V
  | [] => fun _ => 1
  | p :: ps =>
    match xs.find? (fun v => decide (p v ≠ 0)) with
    | none => kernel xs ps
    | some x =>
      let ys := xs.erase x
      let w := kernel ys (ps.map (eliminate ys x p))
      extend ys x p w
termination_by ps => ps.length
decreasing_by all_goals simp

def Solves (xs : List V) (ps : List (Vec V)) (w : Vec V) :=
  (∃ x ∈ xs, w x = 1) ∧ ∀ p ∈ ps, dot p w xs = 0

theorem kernel_spec (xs : List V) (ps : List (Vec V)) (hn : xs.Nodup)
    (hl : ps.length < xs.length) :
    Solves xs ps (kernel xs ps) := by
  cases ps with
    | nil =>
      cases xs with
      | nil => simp at hl
      | cons x xs =>
        rw [kernel]
        exact ⟨⟨x,.head _,rfl⟩,by simp⟩
    | cons p ps =>
      rw [kernel]
      cases he : xs.find? (fun v => decide (p v ≠ 0)) with
      | none =>
        obtain ⟨hw,hg⟩ := kernel_spec xs ps hn (by simp at hl; omega)
        refine ⟨hw,?_⟩
        intro f hf
        rcases List.mem_cons.mp hf with rfl|hf
        · apply homogeneous_zero
          intro v hv
          have := List.find?_eq_none.mp he v hv
          simpa using this
        · exact hg _ hf
      | some x =>
        have hx := List.mem_of_find?_eq_some he
        have hp : p x ≠ 0 := by have hpp := List.find?_some he; exact of_decide_eq_true hpp
        let ys := xs.erase x
        let fs := ps.map (eliminate ys x p)
        have hlen : fs.length < ys.length := by
          rw [List.length_cons] at hl
          unfold fs ys
          rw [List.length_map,List.length_erase_of_mem hx]
          omega
        obtain ⟨⟨v,hv,hw⟩,hg⟩ := kernel_spec ys fs (hn.erase x) hlen
        have hne : v ≠ x := by rintro rfl;exact (List.Nodup.not_mem_erase hn) hv
        refine ⟨⟨v,List.mem_of_mem_erase hv,?_⟩,?_⟩
        · change extend ys x p (kernel ys fs) v = 1
          simp [extend,hne,hw]
        intro f hf
        rcases List.mem_cons.mp hf with rfl|hf
        · exact satisfy_pivot hn hx hp _
        · exact satisfy_other hn hx hp f _ (hg _ (List.mem_map_of_mem hf))

termination_by ps.length
decreasing_by
  all_goals simp_all only [List.length_cons]
  all_goals try omega
  all_goals simp
end DirectedOP.Linear
