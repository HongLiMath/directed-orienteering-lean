import DirectedOP.Search

namespace DirectedOP
variable {V : Type}

structure Circle (V : Type) where
  base : V
  body : List V

namespace Circle
def labels (q : Circle V) := q.base :: q.body
def cost (J : Instance V) (q : Circle V) := length J q.base q.base q.body
theorem nonneg (J : Instance V) (q : Circle V) : 0 ≤ cost J q := by
  exact Rat.le_trans (J.nonneg _ _) (direct_le J _ _ _)
end Circle

namespace Gap
open Block
def cycle (g : Gap V) : Circle V := ⟨g.x.label,face g.m⟩

theorem remove_cost (J : Instance V) (a b : V) (g : Gap V) (h : g.x.label = g.y.label) :
    length J a b (face g.source) =
      length J a b (face g.output) + g.cycle.cost J := by
  simp only [source,output,face_append,face_cons,cycle,Circle.cost,merge,join_length,h]
  grind

theorem remove_size (g : Gap V) :
    (face g.output).length + g.cycle.labels.length = (face g.source).length := by
  simp only [face,cycle,Circle.labels,output,source,List.length_map,List.length_append,List.length_cons]
  omega

theorem shorter (g : Gap V) : g.output.length < g.source.length := by
  simp only [output,source,List.length_append,List.length_cons]
  omega

theorem remove_subset (g : Gap V) :
    (∀ v ∈ face g.output, v ∈ face g.source) ∧
    (∀ v ∈ g.cycle.labels, v ∈ face g.source) := by
  simp only [cycle,Circle.labels,output,source,merge,face_append,face_cons,List.mem_append,List.mem_cons]
  grind
end Gap

structure Decomp (V : Type) where
  seed : List V
  circles : List (Circle V)

namespace Decomp
open Block

def covered (z : Decomp V) (v : V) : Prop :=
  v ∈ z.seed ∨ ∃ q ∈ z.circles, v ∈ q.labels

def size (z : Decomp V) := z.seed.length + (z.circles.map (fun q => q.labels.length)).sum
def cost (J : Instance V) (a b : V) (z : Decomp V) :=
  length J a b z.seed + total (Circle.cost J) z.circles

def prepend (q : Circle V) (z : Decomp V) : Decomp V := ⟨z.seed,q::z.circles⟩

variable [DecidableEq V] (I : Instance V)
def price (z : Decomp V) :=
  2 * value I z.seed + 8 * total (fun q => net I q.labels) z.circles

def erase (bs : List (Block V)) : Nat → Decomp V
  | 0 => ⟨face bs,[]⟩
  | k+1 =>
    match Gap.search I bs with
    | none => ⟨face bs,[]⟩
    | some g => prepend g.cycle (erase g.output k)

def Invariant (J : Instance V) (a b : V) (bs : List (Block V)) (z : Decomp V) :=
  cost J a b z = length J a b (face bs) ∧
  z.size = (face bs).length ∧
  (∀ v, z.covered v → v ∈ face bs) ∧
  adjusted I bs ≤ price I z

theorem stop (J : Instance V) (a b : V) (bs : List (Block V))
    (h : Stable I (face bs)) :
    Invariant I J a b bs ⟨face bs,[]⟩ := by
  have h1 := stable_score I _ h
  have h2 := reserve_sum I bs
  refine ⟨?_,?_,?_,?_⟩
  · simp only [cost,total]; grind
  · simp [size]
  · simp [covered]
  · simp only [adjusted,price,total]; grind

theorem erase_spec (J : Instance V) (a b : V) (bs : List (Block V))
    (k : Nat) (hk : bs.length ≤ k) (hs : Separated I (deep bs)) :
    Invariant I J a b bs (erase I bs k) := by
  induction k generalizing bs with
  | zero =>
    have he : bs = [] := by simpa using hk
    subst bs
    apply stop I
    intro l x m r h
    simp [face] at h
  | succ k ih =>
    rw [erase]
    cases h : Gap.search I bs with
    | none => exact stop I J a b bs (Gap.search_none I h)
    | some g =>
      obtain ⟨he,⟨heq,hgood⟩,hst⟩ := Gap.search_some I h
      subst bs
      have hsep : Separated I (deep g.output) := by
        rw [Gap.output,preserve _ _ _ heq]
        exact hs
      have hlt := g.shorter
      obtain ⟨hc,hl,hcov,hp⟩ := ih g.output (by omega) hsep
      have hb := adjusted_step I (x:=g.x) (y:=g.y) (l:=g.l) (m:=g.m) (r:=g.r)
        heq hs hgood hst
      let z := erase I g.output k
      change Invariant I J a b g.source (prepend g.cycle z)
      refine ⟨?_,?_,?_,?_⟩
      · rw [g.remove_cost J a b heq,← hc]
        unfold cost
        simp only [prepend,total,z]
        grind
      · rw [← g.remove_size,← hl]
        simp only [size,prepend,List.map_cons,List.sum_cons,z]
        omega
      · intro v hv
        apply Or.elim hv
        · exact fun hmem => g.remove_subset.1 _ (hcov _ (.inl hmem))
        · rintro ⟨q,hq,hv⟩
          change q ∈ g.cycle :: z.circles at hq
          rcases List.mem_cons.mp hq with rfl|ht
          · exact g.remove_subset.2 _ hv
          · exact g.remove_subset.1 _ (hcov _ (.inr ⟨q,ht,hv⟩))
      · change adjusted I g.source ≤ adjusted I g.output + 8*net I g.cycle.labels at hb
        change adjusted I g.output ≤ price I z at hp
        simp only [price,prepend,total] at hp ⊢
        grind

def build (xs : List V) := erase I (xs.map single) xs.length

theorem build_spec (J : Instance V) (a b : V) (xs : List V)
    (h : Separated I xs) :
    let z := build I xs
    cost J a b z = length J a b xs ∧ z.size = xs.length ∧
      (∀ v, z.covered v → v ∈ xs) ∧ total I.w xs ≤ price I z := by
  have hh := erase_spec I J a b (xs.map single) xs.length (by simp) (by rwa [deep_single])
  unfold Invariant adjusted at hh
  rw [face_single,reserve_initial] at hh
  exact ⟨hh.1,hh.2.1,hh.2.2.1,by
    unfold build
    have := hh.2.2.2
    grind⟩

end Decomp
end DirectedOP
