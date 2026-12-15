import Rounding.Step
open Finset
open scoped Classical
noncomputable section
namespace Multi.Site
open DirectedOP
variable {V : Type} [Fintype V] [DecidableEq V] (P : Site V) [P.Valid]
  {v : V} {a b : P.Tile} {xs : List P.Tile} {R : Finset P.Tile}

def follow (b : P.Tile) : List P.Tile → P.Tile → V → V × Copies V
  | [],a,v => P.step a b v
  | t::xs,a,v =>
    let r := P.step a t v
    let h := follow b xs t r.1
    (h.1,r.2 + h.2)

theorem follows (i : P.Position a v) (p : Pass P.small.flow a b xs) :
    let r := P.follow b xs a v
    P.Position b r.1 ∧ Link P.q P.W v r.1 r.2 ∧
    fare P.y r.2 + P.credit v ≤ (length P.metric a b xs:ℝ) + P.credit r.1 := by
  induction xs generalizing v a with
  | nil => exact P.step_spec i p
  | cons t xs ih =>
    rw [Pass] at p
    obtain ⟨m,l,f⟩ := P.step_spec i p.1
    obtain ⟨n,u,g⟩ := ih m p.2
    rw [follow]
    refine ⟨n,l.add u,?_⟩
    dsimp only
    rw [fare_add,length,Rat.cast_add]
    change _ ≤ (P.bill a t:ℝ) + (length P.metric t b xs:ℝ) + _
    linarith

theorem follows_cross (i : P.Position a v) (p : Pass P.small.flow a b xs)
    (r : R ⊆ P.live) (j : P.proj v ∉ R)
    (m : (Nice.seen a b xs ∩ R).Nonempty) :
    1 ≤ hits (P.follow b xs a v).2 (pre P.proj R) := by
  have n {u t} (g : P.Position t u) (z : P.proj u ∉ R) : t ∉ R := by
    intro h
    exact z ((g.2 (r h)).symm ▸ h)
  have k := n i j
  induction xs generalizing v a with
  | nil =>
    obtain ⟨x,h⟩ := m
    obtain ⟨d,s⟩ := mem_inter.mp h
    have e : x = b := (show x = a ∨ x = b by simpa [Nice.seen] using d).resolve_left
      (fun y => k (y ▸ s))
    subst x
    obtain ⟨g,l,_⟩ := P.step_spec i p
    exact l.crossing (mt mem_pre.mp j) (mem_pre.mpr ((g.2 (r s)).symm ▸ s))
  | cons t xs ih =>
    rw [Pass] at p
    obtain ⟨g,l,_⟩ := P.step_spec i p.1
    rw [follow]
    dsimp only
    rw [hits_add]
    by_cases u : P.proj (P.step a t v).1 ∈ R
    · have z : 1 ≤ hits (P.step a t v).2 (pre P.proj R) :=
        l.crossing (mt mem_pre.mp j) (mem_pre.mpr u)
      exact z.trans (le_add_of_nonneg_right (hits_nn _ _))
    have f : (Nice.seen t b xs ∩ R).Nonempty := by
      obtain ⟨x,h⟩ := m
      obtain ⟨d,s⟩ := mem_inter.mp h
      rw [Nice.seen_cons,mem_insert] at d
      exact ⟨x,mem_inter.mpr ⟨d.resolve_left (fun e => k (e ▸ s)),s⟩⟩
    exact (ih g p.2 u f (n g u)).trans (le_add_of_nonneg_left (hits_nn _ _))

end Multi.Site
