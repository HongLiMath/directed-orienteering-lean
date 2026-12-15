import DirectedOP.Join
namespace DirectedOP
variable {V : Type} [DecidableEq V]

/-- Return the parts before and after the first occurrence. -/
def locate (x : V) : List V → List V × List V
  | [] => ([],[])
  | v::vs =>
    if v = x then ([],vs)
    else
      let p := locate x vs
      (v::p.1,p.2)

theorem locate_spec (x : V) (xs : List V) (h : x ∈ xs) :
    xs = (locate x xs).1 ++ x :: (locate x xs).2 := by
  induction xs with
  | nil => contradiction
  | cons v vs ih =>
    rw [locate]
    split
    · rename_i he; subst v; rfl
    · have hm : x ∈ vs := by grind
      exact congrArg (v :: ·) (ih hm)

namespace Circle
def rotated (q : Circle V) (x : V) :=
  let p := locate x q.labels
  p.2 ++ p.1

theorem rotate_cost (J : Instance V) (q : Circle V) (x : V) (hx : x ∈ q.labels) :
    length J x x (q.rotated x) = q.cost J := by
  have h := locate_spec x q.labels hx
  unfold rotated
  cases he : locate x q.labels with
  | mk l r =>
    rw [he] at h
    change q.base::q.body = l ++ x :: r at h
    change length J x x (r ++ l) = length J q.base q.base q.body
    cases l with
    | nil =>
      rw [List.nil_append] at h
      obtain ⟨he1,he2⟩ := List.cons.inj h
      rw [List.append_nil,he1,he2]
    | cons y l =>
      rw [List.cons_append] at h
      obtain ⟨he1,he2⟩ := List.cons.inj h
      rw [he1,he2,join_length,join_length,Rat.add_comm]

theorem rotate_mem (q : Circle V) (x : V) (hx : x ∈ q.labels) (v : V) :
    v ∈ q.labels ↔ v = x ∨ v ∈ q.rotated x := by
  have h := locate_spec x q.labels hx
  unfold rotated
  generalize locate x q.labels = p at h ⊢
  rw [h]
  simp only [List.mem_append,List.mem_cons]
  grind

def insert (q : Circle V) (x : V) (xs : List V) :=
  let p := locate x xs
  p.1 ++ x :: (q.rotated x ++ x :: p.2)

theorem insert_cost (J : Instance V) (a b : V) (q : Circle V) (x : V) (xs : List V)
    (hx : x ∈ q.labels) (hp : x ∈ xs) :
    length J a b (q.insert x xs) = length J a b xs + q.cost J := by
  have h := locate_spec x xs hp
  unfold insert
  generalize locate x xs = p at h ⊢
  rw [h,join_length,join_length,join_length,rotate_cost J q x hx]
  grind

theorem insert_mem (q : Circle V) (x : V) (xs : List V) (hx : x ∈ q.labels)
    (hp : x ∈ xs) (v : V) :
    v ∈ q.insert x xs ↔ v ∈ xs ∨ v ∈ q.labels := by
  have h := locate_spec x xs hp
  have h' := q.rotate_mem x hx v
  unfold insert
  generalize locate x xs = p at h ⊢
  rw [h]
  simp only [List.mem_append,List.mem_cons] at *
  grind

theorem insert_size (q : Circle V) (x : V) (xs : List V) (hx : x ∈ q.labels)
    (hp : x ∈ xs) :
    (q.insert x xs).length = xs.length + q.labels.length := by
  have h := locate_spec x xs hp
  have h' := locate_spec x q.labels hx
  unfold insert rotated
  generalize locate x xs = p at h ⊢
  generalize locate x q.labels = r at h' ⊢
  rw [h,h']
  simp only [List.length_append,List.length_cons]
  omega

end Circle
end DirectedOP
