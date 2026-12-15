import Labeled.Relay
import Labeled.Propagate
open Finset
open scoped Classical
noncomputable section
namespace Multi.Core
open PathTSP.Exact
variable {X I : Type} [Fintype X] [DecidableEq X] [DecidableEq I]
  {C : Core X I} {u v : X} {S T : Finset X} {i : I}
  {H : Finset (Block X)} {A : Block X}

def lower (C : Core X I) (H : Finset (Block X)) (e : Edge X) :=
  (C.relay H).solve (.inl e)
def upper (C : Core X I) (H : Finset (Block X)) (e : Edge X) :=
  C.flow e - C.lower H e

theorem Sound.parts (h : C.Sound) (H : Finset (Block X)) (e : Edge X) :
    C.forced e ≤ C.lower H e ∧ C.lower H e ≤ C.allowed e :=
  ⟨Rat.cast_le.mp ((h.relay_min H).minimum.valid.lo (.inl e)),
    Rat.cast_le.mp ((h.relay_min H).minimum.valid.hi (.inl e))⟩

theorem Sound.lower_nn (h : C.Sound) (H : Finset (Block X)) (e : Edge X) : 0 ≤ C.lower H e :=
  (h.bounds e).1.trans (h.parts H e).1

theorem Sound.upper_nn (h : C.Sound) (H : Finset (Block X)) (e : Edge X) : 0 ≤ C.upper H e :=
  sub_nonneg.mpr ((h.parts H e).2.trans (h.bounds e).2.2)

theorem Sound.lower_edge (h : C.Sound) {e : Edge X} (m : 0 < C.lower H e) :
    C.depth e.1 ≤ C.depth e.2 := by
  by_contra n
  have k := (h.parts H e).2
  rw [allowed,if_neg n] at k
  exact m.not_ge k

theorem Sound.upper_edge (h : C.Sound) {e : Edge X} (m : 0 < C.upper H e) :
    C.depth e.2 ≤ C.depth e.1 := by
  by_contra! n
  have k := (h.parts H e).1
  rw [forced,if_pos n] at k
  exact (sub_pos.mp m).not_ge k

theorem Sound.drain (h : C.Sound) (H : Finset (Block X)) (j : v ∈ C.clients) :
    divg (vector (C.lower H)) v ≤ 0 := by
  let z := vector (C.relay H).solve
  have f := (h.relay_min H).minimum.valid
  have b := f.balanced v
  rw [Lab.flux,Fintype.sum_sum_type] at b
  change divg (vector (C.lower H)) v +
    ∑ e : Edge X, (sign v e:ℝ) * z (.inr e) = 0 at b
  have k (e : Edge X) : 0 ≤ (sign v e:ℝ) * z (.inr e) := by
    by_cases m : e.1 = v
    · have a : z (.inr e) ≤ ((0:ℚ):ℝ) := by
        simpa [relay,m,(mem_sdiff.mp j).2,z] using f.hi (.inr e)
      have l : ((0:ℚ):ℝ) ≤ z (.inr e) := f.lo (.inr e)
      rw [le_antisymm a l,Rat.cast_zero,mul_zero]
    have a : 0 ≤ z (.inr e) := by simpa [relay,z] using f.lo (.inr e)
    exact mul_nonneg (by simp [sign,m];split <;> norm_num) a
  have g := sum_nonneg (s:=univ) (fun e _ => k e)
  linarith

def residual (C : Core X I) (H : Finset (Block X)) (u v : X) :=
  C.depth u = C.depth v ∧
    (0 < C.lower H (u,v) ∨ (0 < C.upper H (v,u) ∧ ¬leaves H (v,u)))
def level (C : Core X I) (H : Finset (Block X)) := Travel.height (C.residual H)

theorem Sound.residual_potential (h : C.Sound) (H : Finset (Block X)) :
    ∃ p : X → ℝ, (∀ u v, C.residual H u v → p u ≤ p v) ∧
      ∀ u v, C.depth u = C.depth v → 0 < C.lower H (u,v) →
        leaves H (u,v) → p u < p v := by
  obtain ⟨p,b⟩ := (h.relay_min H).dual
  have j (u v) (d : C.depth u = C.depth v) (a : 0 < C.lower H (u,v)) :
      (if leaves H (u,v) then (1:ℝ) else 0) ≤ p v - p u := by
    have l : C.forced (u,v) < C.lower H (u,v) := by simpa [forced,d] using a
    have q := b.right (.inl (u,v)) (Rat.cast_lt.mpr l)
    by_cases s : leaves H (u,v) <;> simpa [relay,diff,s] using q
  refine ⟨p,fun u v q => ?_,fun u v d a l => ?_⟩
  · rcases q with ⟨d,a|⟨a,c⟩⟩
    · have k := j u v d a
      split at k <;> linarith
    have l : C.lower H (v,u) < C.allowed (v,u) := by
      simpa [allowed,d] using (sub_pos.mp a : C.lower H (v,u) < C.flow (v,u))
    have k := b.left (.inl (v,u)) (Rat.cast_lt.mpr l)
    simpa [relay,diff,c,sub_nonpos] using k
  have k := j u v d a
  rw [if_pos l] at k
  linarith

end Multi.Core
