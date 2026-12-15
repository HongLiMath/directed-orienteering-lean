import Labeled.Model
/-! Directed transitive closure with an explicit number of rounds. -/
open Finset
open scoped Classical
noncomputable section
namespace Multi.Travel
variable {V : Type} [Fintype V] [DecidableEq V]
  {R : V → V → Prop} {s u v : V} {S : Finset V}

def step (R : V → V → Prop) (S : Finset V) :=
  S ∪ univ.filter fun v => ∃ u ∈ S, R u v
def wave (R : V → V → Prop) (s : V) : ℕ → Finset V
  | 0 => {s}
  | j+1 => step R (wave R s j)
def fromNode (R : V → V → Prop) (s : V) := wave R s (Fintype.card V)
def Closed (R : V → V → Prop) (S : Finset V) := ∀ u ∈ S, ∀ v, R u v → v ∈ S
def height (R : V → V → Prop) (x : V) := (fromNode (fun a b => R b a) x).card

theorem init (R : V → V → Prop) (s : V) (j) : s ∈ wave R s j := by
  induction j with
  | zero => exact mem_singleton_self _
  | succ j ih => rw [wave];exact mem_union_left _ ih

theorem self (R : V → V → Prop) (s : V) : s ∈ fromNode R s := init ..

theorem Closed.limit (c : Closed R S) (h : s ∈ S) (j) : wave R s j ⊆ S := by
  induction j with
  | zero => exact singleton_subset_iff.mpr h
  | succ j ih =>
    rw [wave,step]
    apply union_subset ih
    intro v k
    obtain ⟨u,i,g⟩ := (mem_filter.mp k).2
    exact c _ (ih i) _ g

theorem Closed.bound (c : Closed R S) (h : s ∈ S) : fromNode R s ⊆ S := c.limit h _

theorem closed (R : V → V → Prop) (s : V) : Closed R (fromNode R s) := by
  have stage (j) : Closed R (wave R s j) ∨ j+1 ≤ (wave R s j).card := by
    induction j with
    | zero => exact .inr (card_pos.mpr ⟨s,init R s 0⟩)
    | succ j ih =>
      have a : wave R s j ⊆ wave R s (j+1) := by rw [wave];exact subset_union_left
      by_cases b : wave R s (j+1) ⊆ wave R s j
      · left
        rw [Subset.antisymm b a]
        intro u m v k
        apply b
        rw [wave]
        exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,u,m,k⟩)
      have e := ih.resolve_left fun h => b (h.limit (init _ _ _) _)
      exact .inr (Nat.succ_le_of_lt (lt_of_le_of_lt e (card_lt_card ⟨a,b⟩)))
  exact (stage _).resolve_right (not_le_of_gt (Nat.lt_succ_of_le (card_le_univ _)))

theorem trans (m : v ∈ fromNode R u) : fromNode R v ⊆ fromNode R u :=
  (closed _ _).bound m

theorem once (m : R u v) : v ∈ fromNode R u := closed _ _ _ (self R u) _ m

theorem up (m : R u v) : height R u ≤ height R v := by
  exact card_le_card (trans (once (R:=fun a b => R b a) (u:=v) (v:=u) m))

theorem strict {p : V → ℝ} (b : ∀ u v, R u v → p u ≤ p v) (m : R u v)
    (j : p u < p v) : height R u < height R v := by
  let A := fun a b => R b a
  have z : Closed A (univ.filter fun a => p a ≤ p u) :=
    fun a i c h => mem_filter.mpr ⟨mem_univ _,(b c a h).trans (mem_filter.mp i).2⟩
  have f := z.bound (s:=u) (mem_filter.mpr ⟨mem_univ _,le_rfl⟩)
  exact card_lt_card ⟨trans (once (R:=A) (u:=v) (v:=u) m),fun g =>
    j.not_ge (mem_filter.mp (f (g (self _ _)))).2⟩

end Multi.Travel
