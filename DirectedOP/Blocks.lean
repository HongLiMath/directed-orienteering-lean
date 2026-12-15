import DirectedOP.Stable

namespace DirectedOP
variable {V : Type}

/-- A contracted interval of the original word. A singleton has no body. -/
structure Block (V : Type) where
  label : V
  body : Option (List V)

namespace Block

def single (x : V) : Block V := ⟨x,none⟩

def after (x : Block V) :=
  match x.body with
  | none => []
  | some m => m ++ [x.label]

def before (x : Block V) :=
  match x.body with
  | none => []
  | some m => x.label :: m

def orig (x : Block V) := x.label :: x.after
def deep (bs : List (Block V)) := bs.flatMap orig
def face (bs : List (Block V)) := bs.map label

def merge (x : Block V) (m : List (Block V)) (y : Block V) : Block V :=
  ⟨x.label, some (x.after ++ deep m ++ y.before)⟩

theorem orig_end (x : Block V) : x.orig = x.before ++ [x.label] := by
  unfold orig before after
  cases x.body <;> rfl

theorem merge_orig {x y : Block V} (m : List (Block V)) (h : x.label = y.label) :
    (merge x m y).orig = x.orig ++ deep m ++ y.orig := by
  rw [orig_end y]
  change x.label :: ((x.after ++ deep m ++ y.before) ++ [x.label]) = _
  simp only [List.append_assoc,orig,List.cons_append,h]

theorem deep_nil : deep ([] : List (Block V)) = [] := rfl
theorem face_nil : face ([] : List (Block V)) = [] := rfl
theorem deep_cons (x : Block V) (xs : List (Block V)) :
    deep (x::xs) = x.orig ++ deep xs := by simp [deep]
theorem face_cons (x : Block V) (xs : List (Block V)) :
    face (x::xs) = x.label :: face xs := rfl
theorem deep_append (l r : List (Block V)) : deep (l++r) = deep l ++ deep r := by
  simp [deep]
theorem face_append (l r : List (Block V)) : face (l++r) = face l ++ face r := by
  simp [face]
theorem deep_single (xs : List V) : deep (xs.map single) = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.map_cons,deep_cons,ih]; rfl
theorem face_single (xs : List V) : face (xs.map single) = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.map_cons,face_cons,ih]; rfl

theorem preserve {x y : Block V} (l m r : List (Block V)) (h : x.label = y.label) :
    deep (l ++ merge x m y :: r) = deep (l ++ x :: (m ++ y::r)) := by
  simp only [deep_append, deep_cons, merge_orig m h, List.append_assoc]

variable (I : Instance V)
def reserve (x : Block V) := peak I x.orig - I.w x.label

theorem reserve_nonneg (x : Block V) : 0 ≤ reserve I x := by
  have := le_peak I (xs:=x.orig) (v:=x.label) (.head _)
  unfold reserve
  grind

theorem reserve_sum (m : List (Block V)) : 0 ≤ total (reserve I) m :=
  total.nonneg fun x _ => reserve_nonneg I x

theorem reserve_initial (xs : List V) : total (reserve I) (xs.map single) = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons,total,ih]
    have := I.positive x
    change peak I [x] - I.w x + 0 = 0
    rw [peak,peak]
    grind

theorem deep_upper (bs : List (Block V)) :
    peak I (deep bs) ≤ total (reserve I) bs + peak I (face bs) := by
  induction bs with
  | nil =>
    rw [deep_nil,face_nil,total,peak]
    grind
  | cons x xs ih =>
    rw [deep_cons,face_cons,peak_append,peak,total]
    have h0 := reserve_nonneg I x
    have h1 := reserve_sum I xs
    have he : peak I x.orig = reserve I x + I.w x.label := by unfold reserve; grind
    grind

theorem peak_score (xs : List V) : peak I xs ≤ total I.w xs :=
  peak_le I (total_w_nonneg I xs)
    (fun v h => total.term (fun y _ => I.positive y) v h)

theorem upper_general {x y : Block V} (m : List (Block V)) (h : x.label = y.label) :
    reserve I (merge x m y) + I.w x.label ≤
    reserve I x + total (reserve I) m + reserve I y + peak I (x.label :: face m) := by
  change peak I (merge x m y).orig - I.w x.label + _ ≤ _
  rw [merge_orig m h, peak_append, peak_append,peak]
  have hd := deep_upper I m
  have hx := reserve_nonneg I x
  have hy' := reserve_nonneg I y
  have hr := reserve_sum I m
  have he : peak I x.orig = reserve I x + I.w x.label := by unfold reserve; grind
  have hf : peak I y.orig = reserve I y + I.w y.label := by unfold reserve; grind
  grind

end Block

def Separated (I : Instance V) (xs : List V) : Prop :=
  ∀ l x m r, xs = l ++ x :: (m ++ x :: r) → I.w x ≤ peak I m

namespace Block
variable (I : Instance V)

theorem interior {x y : Block V} {l m r : List (Block V)}
    (h : x.label = y.label) (hs : Separated I (deep (l++x::(m++y::r)))) :
    I.w x.label ≤ peak I (deep m) := by
  apply hs (deep l ++ x.before) x.label (deep m) (y.after ++ deep r)
  simp only [deep_append, deep_cons, orig_end x, List.append_assoc,List.singleton_append]
  rw [h]
  rfl

theorem upper_hidden {x y : Block V} (m : List (Block V)) (h : x.label = y.label)
    (hs : I.w x.label ≤ peak I (deep m)) :
    reserve I (merge x m y) + I.w x.label ≤
    reserve I x + total (reserve I) m + reserve I y + total I.w (face m) := by
  have hm := deep_upper I m
  have hp := peak_score I (face m)
  have hx := reserve_nonneg I x
  have hy := reserve_nonneg I y
  have he : peak I x.orig = reserve I x + I.w x.label := by unfold reserve; grind
  have hf : peak I y.orig = reserve I y + I.w y.label := by unfold reserve; grind
  change peak I (merge x m y).orig - I.w x.label + _ ≤ _
  rw [merge_orig m h,peak_append,peak_append]
  grind



variable [DecidableEq V]

def net (I : Instance V) (xs : List V) := value I xs - peak I xs

theorem charge {x y : Block V} {l m r : List (Block V)}
    (h : x.label = y.label) (hs : Separated I (deep (l++x::(m++y::r))))
    (he : Erasable I x.label (face m)) (ht : Stable I (x.label :: face m)) :
    total I.w (x.label::face m) + reserve I (merge x m y) ≤
      reserve I x + total (reserve I) m + reserve I y + 8 * net I (x.label::face m) := by
  have hb := stable_net I _ ht
  unfold net
  rcases he with hfirst|hsecond
  · have hhid := upper_hidden I m h (interior I h hs)
    rw [total] at hb ⊢
    grind
  · have hgen := upper_general I m h
    have := I.positive x.label
    grind

def adjusted (bs : List (Block V)) :=
  total I.w (face bs) - total (reserve I) bs

theorem adjusted_step {x y : Block V} {l m r : List (Block V)}
    (h : x.label = y.label) (hs : Separated I (deep (l++x::(m++y::r))))
    (he : Erasable I x.label (face m)) (ht : Stable I (x.label :: face m)) :
    adjusted I (l++x::(m++y::r)) ≤
      adjusted I (l++merge x m y :: r) + 8 * net I (x.label :: face m) := by
  have hb := charge I h hs he ht
  rw [total] at hb
  unfold adjusted
  simp only [face_cons,face_append,total.append,total]
  have hx : (merge x m y).label = x.label := rfl
  grind

end Block
end DirectedOP
