import Rounding.Residual
import Rounding.Traffic

open Finset
open scoped Classical
noncomputable section
namespace Multi
open DirectedOP DirectedOP.MD PathTSP.Exact

variable {V : Type} [Fintype V] [DecidableEq V] {s t : V} {q : Edge V → ℚ} {z : Copies V}
def meter (q : Edge V → ℚ) (a b : V) : ℚ :=
  if a = b then 0 else if 0 < q (a,b) then 1 else 2

def test (q : Edge V → ℚ) : Instance V where
  vertices := univ.toList
  once := nodup_toList _
  complete := fun _ => mem_toList.mpr (mem_univ _)
  d := meter q
  diag := by simp [meter]
  nonneg := by intro x y; unfold meter; split_ifs <;> norm_num
  triangle := by
    intro x y z
    by_cases a : x = y
    · subst x; simp [meter]
    by_cases b : y = z
    · subst z; simp [meter]
    simp only [meter,if_neg a,if_neg b]
    split_ifs <;> norm_num
  w := fun _ => 0
  positive := fun _ => le_rfl

theorem no_decrease (q : Edge V → ℚ) (a b : V) :
    (test 1).d a b ≤ (test q).d a b := by
  change meter 1 a b ≤ meter q a b
  simp only [meter,Pi.one_apply]
  split_ifs <;> norm_num at *

def Pass (q : Edge V → ℚ) (s t : V) : List V → Prop
  | [] => s = t ∨ 0 < q (s,t)
  | x::xs => (s = x ∨ 0 < q (s,x)) ∧ Pass q x t xs

theorem permitted {xs : List V} (e : length (test 1) s t xs = length (test q) s t xs) :
    Pass q s t xs := by
  have single (u v) (k : (test 1).d u v = (test q).d u v) : u = v ∨ 0 < q (u,v) := by
    by_contra! n
    simp [test,meter,n.1,not_lt.mpr n.2] at k
  induction xs generalizing s with
  | nil => exact single _ _ e
  | cons u xs ih =>
    rw [length,length] at e
    have a := no_decrease q s u
    have b := longer (no_decrease q) u t xs
    exact ⟨single _ _ (by linarith),ih (by linarith)⟩

def actions (B : Finset V) (z : Copies V) := unpack B.toList (output univ.toList z)

theorem equal_meter (h : Supported (vector q) (liftNat z)) :
    arcTotal (test 1).d (output univ.toList z) = arcTotal (test q).d (output univ.toList z) := by
  apply total.congr
  intro a m
  obtain ⟨e,_,r⟩ := List.mem_flatMap.mp m
  obtain ⟨b,rfl⟩ := List.mem_replicate.mp r
  have i : 0 < q a := by
    have p := h a (by simp [liftNat,b])
    simpa [vector] using p
  simp [test,meter,i]

variable {B : Finset V}

theorem output_all (J : Instance V) (h : Adm univ (univ \ B) (liftNat z)) :
    EulerCover univ.toList B.toList (output univ.toList z) ∧
    (arcTotal J.d (output univ.toList z):ℝ) = load z (vector (costs J)) := by
  apply output_spec
  simpa [MD.active,MD.clients] using h

theorem actions_spec (J : Instance V) (a : Supported (vector q) (liftNat z))
    (h : Adm univ (univ \ B) (liftNat z)) :
    (∀ u ∈ actions B z, u.atLabel ∈ B ∧ u.atLabel ∈ u.walk.labels ∧
      Pass q u.atLabel u.atLabel (u.walk.rotated u.atLabel)) ∧
    (∀ v, v ∈ reached (actions B z)) ∧
    (actionCost J (actions B z):ℝ) ≤ load z (vector (costs J)) := by
  obtain ⟨c,d⟩ := output_all J h
  have m (v) (_ : v ∈ B.toList) : v ∈ (univ : Finset V).toList := by simp
  obtain ⟨k,w,r,_⟩ := unpack_spec J m c
  refine ⟨?_,fun v => w v (by simp),?_⟩
  · intro u b
    obtain ⟨i,j,_⟩ := k.1 _ b
    refine ⟨mem_toList.mp i,j,permitted ?_⟩
    rw [Circle.rotate_cost _ _ _ j,Circle.rotate_cost _ _ _ j]
    exact unpack_equal m c (no_decrease q) (equal_meter a) u b
  rw [← d]
  exact_mod_cast r

end Multi
