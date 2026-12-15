import Restore.Event
open Finset
open scoped Classical
noncomputable section
namespace Multi
open PathTSP.Exact
variable {V E J : Type} [Fintype V] [Fintype E] [Fintype J]
  [DecidableEq V] [DecidableEq E] [DecidableEq J]

namespace Track
variable {T : Track V E} {F : Finset (E × ℕ)} {e : E × ℕ}

def fixed (T : Track V E) (F : Finset (E × ℕ)) (P : V → Prop) :=
  ∀ e ∈ F, P (T.src e) ↔ P (T.dst e)

def chosen (T : Track V E) (F : Finset (E × ℕ)) (P : V → Prop) :=
  F.filter fun e => P (T.src e)

theorem Conserves.constant (c : T.Conserves F) {p : V → ℝ}
    (h : ∀ e ∈ F, p (T.src e) ≤ p (T.dst e)) :
    ∀ e ∈ F, p (T.src e) = p (T.dst e) := by
  intro e j
  by_contra n
  exact (sum_lt_sum h ⟨e,j,(h e j).lt_of_ne n⟩).ne (c p).symm

theorem Conserves.steady (c : T.Conserves F) {P : V → Prop}
    (h : ∀ e ∈ F, P (T.src e) → P (T.dst e)) : T.fixed F P := by
  let p := fun v => if P v then (1:ℝ) else 0
  have b : ∀ e ∈ F, p (T.src e) ≤ p (T.dst e) := by
    intro e j
    by_cases k : P (T.src e)
    · simp [p,k,h e j k]
    simp [p,k]
    split <;> norm_num
  refine fun e j => ⟨h e j,fun m => ?_⟩
  by_contra n
  have z := c.constant b e j
  simp [p,m,n] at z

theorem Conserves.restrict (c : T.Conserves F) {P : V → Prop} (h : T.fixed F P) :
    T.Conserves (T.chosen F P) := by
  intro p
  have b := c (fun v => if P v then p v else 0)
  rw [chosen,sum_filter,sum_filter,← b]
  apply sum_congr rfl
  intro e k
  simp only [h _ k]

theorem fixed.neg {P : V → Prop} (h : T.fixed F P) : T.fixed F (fun v => ¬P v) :=
  fun e k => not_congr (h e k)

def follows (T : Track V E) (F : Finset (E × ℕ)) (u v : V) :=
  ∃ e ∈ F, T.src e = u ∧ T.dst e = v

def attached (T : Track V E) (D : V → Prop) (v : V) :=
  ∃ u : V, D u ∧ v ∈ Travel.fromNode (T.follows T.events) u

theorem attached_self {D : V → Prop} {v : V} (a : D v) : T.attached D v :=
  ⟨v,a,Travel.self ..⟩

theorem Rounded.attached (a : T.Rounded) (D : V → Prop) :
    T.fixed T.events (T.attached D) := by
  apply a.conserves.steady
  rintro e k ⟨u,m,p⟩
  exact ⟨u,m,Travel.closed _ _ _ p _ ⟨e,k,rfl,rfl⟩⟩

theorem attached_induct {P D : V → Prop} (a : ∀ v, D v → P v)
    (b : ∀ e ∈ T.events, T.attached D (T.src e) → P (T.src e) → P (T.dst e))
    {v : V} (k : T.attached D v) : P v := by
  obtain ⟨u,m,d⟩ := k
  let S := univ.filter (fun x => T.attached D x ∧ P x)
  have h : Travel.Closed (T.follows T.events) S := by
    rintro s j t ⟨e,i,rfl,rfl⟩
    obtain ⟨w,p⟩ := (mem_filter.mp j).2
    refine mem_filter.mpr ⟨mem_univ _,?_,b e i w p⟩
    obtain ⟨q,n,r⟩ := w
    exact ⟨q,n,Travel.closed _ _ _ r _ ⟨e,i,rfl,rfl⟩⟩
  have z : u ∈ S := mem_filter.mpr ⟨mem_univ _,attached_self m,a u m⟩
  exact (mem_filter.mp (h.bound z d)).2.2

end Track
end Multi
