import Rounding.Stay
import Rounding.Traffic
open Finset
open scoped Classical
noncomputable section
namespace Multi.Nice
variable {V : Type} [Fintype V] [DecidableEq V]
  {U W S : Finset V} {q : Edge V → ℚ} {y : Finset V → ℚ}
  {L : Finset (Finset V)} {s t u : V} {xs : List V}

def steps (s t : V) : List V → Copies V
  | [] => unit s t
  | v::l => unit s v + steps v t l

theorem steps_link (a : seen s t xs ⊆ W) (p : (graph q L).legal s t xs) :
    Link q W s t (steps s t xs) := by
  have leg (s t) (h : (graph q L).legalStep s t) : s = t ∨ 0 < q (s,t) := by
    simpa [DirectedOP.Graph.legalStep,graph] using h
  induction xs generalizing s with
  | nil =>
    exact unit_link (a (by simp [seen])) (a (by simp [seen])) (leg _ _ p)
  | cons u xs ih =>
    rw [seen_cons,insert_subset_iff] at a
    exact (unit_link a.1 (a.2 (by simp [seen])) (leg s u p.1)).add (ih a.2 p.2)

theorem steps_absent (a : ∀ v ∈ seen s t xs, v ∉ S) : hits (steps s t xs) S = 0 := by
  induction xs generalizing s with
  | nil => simp [steps,unit_hits,entry,cross,a t (by simp [seen])]
  | cons u xs ih =>
    rw [seen_cons,forall_mem_insert] at a
    rw [steps,hits_add,ih a.2,unit_hits]
    simp [entry,cross,a.2 u (by simp [seen])]

theorem steps_present (l : Laminar U q L y) (h : S ∈ L) (m : s ∈ S)
    (p : Short q L s t xs) : hits (steps s t xs) S = 0 := by
  induction xs generalizing s with
  | nil => simp [steps,unit_hits,entry,cross,m]
  | cons u xs ih =>
    obtain ⟨e,_,r⟩ := advance p.align
    rw [steps,hits_add,unit_hits]
    have z : entry S (s,u) = 0 := by simp [entry,cross,m]
    rw [z,zero_add]
    by_cases g : u ∈ S
    · exact ih g r
    exact steps_absent (no_return l h m g e)

theorem steps_hit (n : s ∉ S) (v : V) (m : v ∈ seen s t xs) (k : v ∈ S) :
    1 ≤ hits (steps s t xs) S := by
  induction xs generalizing s with
  | nil =>
    have e : v = t := (show v = s ∨ v = t by simpa [seen] using m).resolve_left
      (fun a => n (a ▸ k))
    subst v
    simp [steps,unit_hits,entry,cross,n,k]
  | cons u xs ih =>
    rw [seen_cons,mem_insert] at m
    rw [steps,hits_add,unit_hits]
    by_cases b : u ∈ S
    · simpa [entry,cross,n,b] using hits_nn (steps u t xs) S
    simpa [entry,cross,b] using ih b (m.resolve_left fun a => n (a ▸ k))

theorem at_most_one (l : Laminar U q L y) (h : S ∈ L) (p : Short q L s t xs) :
    hits (steps s t xs) S ≤ 1 := by
  induction xs generalizing s with
  | nil =>
    rw [steps,unit_hits,entry]
    split <;> simp
  | cons u xs ih =>
    have r := (advance p.align).2.2
    rw [steps,hits_add,unit_hits]
    by_cases b : u ∈ S
    · rw [steps_present l h b r,add_zero,entry]
      split <;> simp
    simpa [entry,cross,b] using ih r

theorem steps_count (l : Laminar U q L y) (h : S ∈ L) (p : Short q L s t xs) :
    hits (steps s t xs) S + (if s ∈ S then 1 else 0) =
      if (seen s t xs ∩ S).Nonempty then 1 else 0 := by
  by_cases a : s ∈ S
  · have u : (seen s t xs ∩ S).Nonempty := ⟨s,mem_inter.mpr ⟨by simp [seen],a⟩⟩
    rw [steps_present l h a p,if_pos a,if_pos u,zero_add]
  rw [if_neg a,add_zero]
  split
  · rename_i n
    obtain ⟨v,m⟩ := n
    exact le_antisymm (at_most_one l h p)
      (steps_hit a v (mem_inter.mp m).1 (mem_inter.mp m).2)
  rename_i g
  exact steps_absent (fun v u k => g ⟨v,mem_inter.mpr ⟨u,k⟩⟩)

def walk (q : Edge V → ℚ) (L : Finset (Finset V)) (s t : V) :=
  steps s t (path q L s t)
def visits (q : Edge V → ℚ) (L : Finset (Finset V)) (s t : V) :=
  seen s t (path q L s t)

theorem nice_link (l : Laminar U q L y) (h : W ∈ L) (i : s ∈ W) (j : t ∈ W) :
    Link q W s t (walk q L s t) :=
  steps_link (stays l h i j (path_short ..)) (legal l h i j (path_short ..))

end Multi.Nice
