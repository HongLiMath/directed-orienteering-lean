import DirectedOP.Levels
namespace DirectedOP
variable {V : Type} [DecidableEq V]

namespace Circle
/-- Count entry arcs, including multiplicity. -/
def enters (S : List V) (u v : V) : Rat := if u ∉ S ∧ v ∈ S then 1 else 0
def leaves (S : List V) (u v : V) : Rat := enters S v u

def arcSum (f : V → V → Rat) (s t : V) : List V → Rat
  | [] => f s t
  | v::vs => f s v + arcSum f v t vs

def inbound (S : List V) (q : Circle V) := arcSum (enters S) q.base q.base q.body
def outbound (S : List V) (q : Circle V) := arcSum (leaves S) q.base q.base q.body

theorem net_arc (S : List V) (x y : V) :
    enters S x y - leaves S x y = bit S y - bit S x := by
  unfold leaves enters bit
  by_cases h : x ∈ S <;> by_cases h' : y ∈ S <;> simp [h,h'] <;> grind

theorem net_arcs (S : List V) (x y : V) (xs : List V) :
    arcSum (enters S) x y xs - arcSum (leaves S) x y xs =
      bit S y - bit S x := by
  induction xs generalizing x with
  | nil => exact net_arc S x y
  | cons v xs ih =>
    rw [arcSum,arcSum]
    have := net_arc S x v
    have := ih v
    grind

theorem balance (S : List V) (q : Circle V) : inbound S q = outbound S q := by
  have := net_arcs S q.base q.base q.body
  unfold inbound outbound
  grind

theorem entry_nonneg (S : List V) (x y : V) (xs : List V) :
    0 ≤ arcSum (enters S) x y xs := by
  induction xs generalizing x with
  | nil => rw [arcSum,enters]; split <;> decide
  | cons v vs ih =>
    rw [arcSum]
    exact Rat.add_nonneg (by unfold enters; split <;> decide) (ih v)

theorem entry_pos (S : List V) (x y : V) (xs : List V)
    (h : x ∉ S) (v : V) (hv : v ∈ xs) (hs : v ∈ S) :
    1 ≤ arcSum (enters S) x y xs := by
  induction xs generalizing x with
  | nil => contradiction
  | cons z zs ih =>
    rw [arcSum,enters]
    by_cases hz : z ∈ S
    · rw [if_pos ⟨h,hz⟩]
      have := entry_nonneg S z y zs
      grind
    · rw [if_neg (fun h => hz h.2),Rat.zero_add]
      exact ih z hz (by grind)

def project (vs : List V) (x : V) (q : Circle V) : Circle V :=
  ⟨x,(q.rotated x).filter fun v => decide (v ∈ vs)⟩

theorem project_cost (J : Instance V) (vs : List V) (x : V) (q : Circle V)
    (h : x ∈ q.labels) :
    (project vs x q).cost J ≤ q.cost J := by
  rw [← q.rotate_cost J x h]
  exact shortcut_length J x x (List.filter_sublist)

theorem project_label (vs : List V) (x : V) (q : Circle V)
    (hx : x ∈ vs) (hq : x ∈ q.labels) (v : V) :
    v ∈ (project vs x q).labels ↔ v ∈ q.labels ∧ v ∈ vs := by
  have := rotate_mem q x hq v
  simp only [project,labels,List.mem_cons,List.mem_filter,decide_eq_true_eq]
  unfold labels at *
  simp only [List.mem_cons] at *
  grind

omit [DecidableEq V] in
theorem arc_cost (J : Instance V) (x y : V) (xs : List V) :
    arcSum J.d x y xs = length J x y xs := by
  induction xs generalizing x with
  | nil => rfl
  | cons v vs ih => rw [arcSum,length,ih]

end Circle

def projectList (A : Anchor V) (vs : List V) (qs : List (Circle V)) :=
  qs.map fun q => Circle.project vs (A q) q

theorem project_cost_le (J : Instance V) (A : Anchor V) (vs : List V)
    (qs : List (Circle V)) (hA : IsAnchor A) :
    toursCost J (projectList A vs qs) ≤ toursCost J qs := by
  unfold toursCost projectList
  rw [total.map]
  exact total.mono (fun q _ => Circle.project_cost J vs (A q) q (hA q))

theorem project_in (A : Anchor V) (vs : List V) (qs : List (Circle V))
    (hA : IsAnchor A) (h : ∀ q ∈ qs, A q ∈ vs)
    (p : Circle V) (hp : p ∈ projectList A vs qs) (v : V) (hv : v ∈ p.labels) : v ∈ vs := by
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
  exact ((Circle.project_label vs _ q (h q hq) (hA q) v).mp hv).2

/-- A list of projected cycles represents a circulation, integer before scaling. -/
theorem circulation_balanced (S : List V) (qs : List (Circle V)) :
    total (Circle.inbound S) qs = total (Circle.outbound S) qs :=
  total.congr fun q _ => Circle.balance S q

def UnitCuts (vs D : List V) (t : Rat) (qs : List (Circle V)) : Prop :=
  ∀ S : List V, S ≠ [] → (∀ v ∈ S, v ∈ vs) → (∀ v ∈ S, v ∉ D) →
    t ≤ 32 * total (Circle.inbound S) qs

theorem anchor_cut (J : Instance V) (y : Vec V) (vs S : List V)
    (qs : List (Circle V)) (hqs : ∀ q ∈ qs, anchorOf J y q ∈ vs)
    {v : V} (hv : v ∈ S) (hvs : v ∈ vs) (hfirst : ∀ w ∈ S, rank J y v ≤ rank J y w) :
    visits (anchorOf J y) qs v ≤
      total (Circle.inbound S) (projectList (anchorOf J y) vs qs) := by
  rw [projectList,total.map]
  apply total.mono
  intro q hq
  rw [bit]
  split
  · rename_i h
    obtain ⟨hm,he⟩ := (mem_tail _ _ _).mp h
    have hn : anchorOf J y q ∉ S := by
      intro ha
      have := hfirst _ ha
      have := (earlier J y q h).2
      omega
    have hc := (Circle.project_label vs _ q (hqs q hq)
      (anchor_valid J y q) v).mpr ⟨hm,hvs⟩
    have hbody := (List.mem_cons.mp hc).resolve_left he
    exact Circle.entry_pos S _ _ _ hn v hbody hv
  · exact Circle.entry_nonneg S _ _ _

end DirectedOP
