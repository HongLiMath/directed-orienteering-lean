import Rounding.Laminar

/-! A single shortest-path table gives walks that never re-enter a laminar set. -/
open Finset
open scoped Classical
noncomputable section
namespace Multi.Nice
open PathTSP.Exact
variable {V : Type} [Fintype V] [DecidableEq V]

def base (V : Type) [Fintype V] : ℚ := (Fintype.card V:ℚ)+1
def budget (V : Type) [Fintype V] : ℚ := base V ^ Fintype.card V
def level (L : Finset (Finset V)) (s t : V) :=
  (L.filter fun S => s ∉ S ∧ t ∈ S).sup Finset.card

def edgeWeight (L : Finset (Finset V)) (s t : V) : ℚ := base V ^ level L s t

theorem base_ge (V : Type) [Fintype V] : 1 ≤ base V := by simp [base]
theorem base_pos (V : Type) [Fintype V] : 0 < base V := zero_lt_one.trans_le (base_ge _)
theorem budget_nn (V : Type) [Fintype V] : 0 ≤ budget V :=
  pow_nonneg (base_pos V).le _

def graph (q : Edge V → ℚ) (L : Finset (Finset V)) : DirectedOP.Graph V where
  vertices := univ.toList
  once := nodup_toList _
  complete := fun _ => mem_toList.mpr (mem_univ _)
  arc s t := if 0 < q (s,t) then some (edgeWeight L s t) else none
  valid := by
    intro s t r h
    split at h
    · rw [← Option.some.inj h]
      exact pow_nonneg (base_pos V).le _
    contradiction
  w := fun _ => 0
  positive := fun _ => le_rfl

def path (q : Edge V → ℚ) (L : Finset (Finset V)) (s t : V) :=
  (graph q L).witness (budget V) s t

variable {U W S : Finset V} {q : Edge V → ℚ} {y : Finset V → ℚ}
  {L : Finset (Finset V)} {s t : V}

theorem enter_bound (h : W ∈ L) (a : s ∉ W) (b : t ∈ W) (q : Edge V → ℚ) :
    base V ^ W.card ≤ (graph q L).weight (budget V+1) s t := by
  have n : s ≠ t := fun k => a (k.symm ▸ b)
  rw [DirectedOP.Graph.weight,if_neg n]
  simp only [graph]
  split
  · exact pow_le_pow_right₀ (base_ge _) (le_sup (f:=Finset.card) (mem_filter.mpr ⟨h,a,b⟩))
  exact (pow_le_pow_right₀ (base_ge _) (card_le_univ W)).trans
    (le_add_of_nonneg_right zero_le_one)

theorem small_step (l : Laminar U q L y) (h : W ∈ L) (a : s ∈ W) (b : t ∈ W)
    (u : 0 < vector q (s,t)) :
    (graph q L).dist (budget V) s t ≤ base V ^ (W.card - 1) := by
  have p : 0 < q (s,t) := by exact_mod_cast (show 0 < (q (s,t):ℝ) from u)
  refine ((graph q L).dist_min (budget_nn _) s t []).trans ?_
  rw [DirectedOP.Graph.cost,DirectedOP.Graph.weight]
  split
  · exact pow_nonneg (base_pos V).le _
  simp only [graph,p,if_true,Option.getD_some,edgeWeight]
  apply pow_le_pow_right₀ (base_ge _)
  unfold level
  apply Finset.sup_le
  intro T m
  obtain ⟨i,n,j⟩ := mem_filter.mp m
  have u := l.nested T i W h ⟨t,mem_inter.mpr ⟨j,b⟩⟩
  have v : ¬W ⊆ T := fun f => n (f a)
  have g := card_lt_card (show T ⊂ W from ⟨u.resolve_right v,v⟩)
  omega

theorem reach_bound (l : Laminar U q L y) (h : W ∈ L) (a : s ∈ W) (b : t ∈ W) :
    (graph q L).dist (budget V) s t < base V ^ W.card := by
  let c := base V ^ (W.card-1)
  let d := (graph q L).dist (budget V) s
  let K := fun i : ℕ => W.filter fun v => d v ≤ i*c
  have cp : 0 < c := pow_pos (base_pos _) _
  have start (i : ℕ) : s ∈ K i :=
    mem_filter.mpr ⟨a,by unfold d; rw [DirectedOP.Graph.dist_diag _ (budget_nn _)];positivity⟩
  have inc (i : ℕ) : K i ⊆ K (i+1) := by
    intro v hv
    obtain ⟨m,t⟩ := mem_filter.mp hv
    exact mem_filter.mpr ⟨m,t.trans (mul_le_mul_of_nonneg_right
      (by exact_mod_cast Nat.le_succ i) cp.le)⟩
  have step (i : ℕ) (k : t ∉ K i) : (K i).card < (K (i+1)).card := by
    have f : W \ K i ⊂ W := ⟨sdiff_subset,fun j =>
      (mem_sdiff.mp (j a)).2 (start i)⟩
    obtain ⟨e,p,v,w⟩ := l.strong W h _ ⟨t,mem_sdiff.mpr ⟨b,k⟩⟩ f
    have m : e.1 ∈ K i := by
      by_contra g
      exact w.1 (mem_sdiff.mpr ⟨v,g⟩)
    obtain ⟨t',n⟩ := mem_sdiff.mp w.2
    have z := (mem_filter.mp m).2
    have u := small_step l h v t' p
    have r : d e.2 ≤ d e.1 + c :=
      ((graph q L).dist_triangle (budget_nn _) s e.1 e.2).trans (add_le_add le_rfl u)
    have g : e.2 ∈ K (i+1) := mem_filter.mpr ⟨t',by push_cast;linarith⟩
    exact card_lt_card ⟨inc i,fun j => n (j g)⟩
  have cnt (i : ℕ) : t ∈ K i ∨ i+1 ≤ (K i).card := by
    induction i with
    | zero => exact Or.inr (card_pos.mpr ⟨s,start 0⟩)
    | succ i ih =>
      by_cases k : t ∈ K i
      · exact .inl (inc _ k)
      exact .inr (Nat.succ_le_of_lt (lt_of_le_of_lt (ih.resolve_left k) (step i k)))
  have g : t ∈ K (Fintype.card V) := (cnt _).resolve_right
    (not_le_of_gt (Nat.lt_succ_of_le (card_le_univ _)))
  refine lt_of_le_of_lt (mem_filter.mp g).2 ?_
  have wpos := card_pos.mpr (show W.Nonempty from ⟨s,a⟩)
  calc
    _ < base V * c := mul_lt_mul_of_pos_right (by simp [base]) cp
    _ = _ := by rw [show W.card = W.card-1+1 from (Nat.sub_add_cancel wpos).symm];
                  simp [c,pow_succ,mul_comm]

end Multi.Nice
