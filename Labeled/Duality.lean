import Labeled.Slope
import Labeled.Solve
open Finset
open scoped Classical
noncomputable section
namespace Multi.Lab
open PathTSP Exact Farkas

variable {E V : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {P : Lab V E} {x d : E → ℝ}

def pin (L : E → Prop) (i e : E) : ℝ := if i=e ∧ L i then 1 else 0
def plane (P : Lab V E) (L U : E → Prop) : Key V E → E → ℝ
  | .inl v => fun e => P.incidence v e
  | .inr (.inl v) => fun e => -(P.incidence v e:ℝ)
  | .inr (.inr (.inl i)) => pin L i
  | .inr (.inr (.inr i)) => fun e => -pin U i e

theorem prices (P : Lab V E) (L U : E → Prop) (w : E → ℝ)
    (h : ∀ d, P.even d → (∀ i, L i → 0 ≤ d i) → (∀ i, U i → d i ≤ 0) →
      0 ≤ mix w d) :
    ∃ p : V → ℝ, ∀ i, (¬U i → diff p (P.atEdge i) ≤ w i) ∧
      (¬L i → w i ≤ diff p (P.atEdge i)) := by
  have g (d : E → ℝ) (a : ∀ k, mix (P.plane L U k) d ≥ 0) : 0 ≤ mix w d := by
    apply h
    · intro v
      have b := a (.inr (.inl v))
      simp only [plane,mix,neg_mul,sum_neg_distrib] at b
      exact le_antisymm (neg_nonneg.mp b) (a (.inl v))
    · intro i l
      simpa [mix,plane,pin,l,ite_mul] using a (.inr (.inr (.inl i)))
    intro i u
    simpa [mix,plane,pin,u,neg_mul,ite_mul] using a (.inr (.inr (.inr i)))
  obtain ⟨q,b,m⟩ := cone _ _ g
  let p := fun v => q (.inl v) - q (.inr (.inl v))
  refine ⟨p,fun i => ?_⟩
  have k : w i = diff p (P.atEdge i) +
      (if L i then q (.inr (.inr (.inl i))) else 0) -
      (if U i then q (.inr (.inr (.inr i))) else 0) := by
    rw [m,← sum_sign]
    simp only [Key,Fintype.sum_sum_type,plane,mul_neg,sum_neg_distrib,p,sub_mul,
      sum_sub_distrib,incidence,pin,mul_ite,mul_one,mul_zero,ite_and]
    simp only [sum_ite_eq',mem_univ,if_true]
    ring
  rw [k]
  constructor
  · intro u
    rw [if_neg u,sub_zero]
    exact le_add_of_nonneg_right (by split;exact b _;exact le_rfl)
  intro l
  rw [if_neg l,add_zero]
  exact sub_le_self _ (by split;exact b _;exact le_rfl)

structure Potential (P : Lab V E) (x : E → ℝ) (p : V → ℝ) : Prop where
  left : ∀ i, x i < P.hi i → diff p (P.atEdge i) ≤ (P.price i:ℝ)
  right : ∀ i, (P.lo i:ℝ) < x i → (P.price i:ℝ) ≤ diff p (P.atEdge i)

theorem Matched.dual (h : P.Matched x) : ∃ p, P.Potential x p := by
  obtain ⟨p,b⟩ := P.prices (fun i => x i = (P.lo i:ℝ)) (fun i => x i = (P.hi i:ℝ))
    (vector P.price) (fun _ a c e => h.direction ⟨a,c,e⟩)
  exact ⟨p,fun i k => (b i).1 k.ne,fun i k => (b i).2 k.ne'⟩

def Free (P : Lab V E) (x : E → ℝ) (e : E) :=
  x e ≠ (P.lo e:ℝ) ∧ x e ≠ (P.hi e:ℝ)

theorem Matched.separate (h : P.Matched x) (i : E) :
    ∃ p, ∀ e, P.Free x e → diff p (P.atEdge e) = if e=i then 1 else 0 := by
  let L := fun e => ¬ P.Free x e
  have j (d) (a : P.even d) (l : ∀ i, L i → 0 ≤ d i) (u : ∀ i, L i → d i ≤ 0) :
      0 ≤ mix (fun e => if e=i then 1 else 0) d := by
    have r (e) (k : x e = (P.lo e:ℝ)) : L e := fun f => f.1 k
    have s (e) (k : x e = (P.hi e:ℝ)) : L e := fun f => f.2 k
    have z := h.rigid ⟨a,fun e k => l e (r e k),fun e k => u e (s e k)⟩
      ⟨a.minus,fun e k => neg_nonneg.mpr (u e (r e k)),
        fun e k => neg_nonpos.mpr (l e (s e k))⟩
    simp [mix,z]
  obtain ⟨p,b⟩ := P.prices L L _ j
  exact ⟨p,fun e k => le_antisymm ((b e).1 (not_not.mpr k)) ((b e).2 (not_not.mpr k))⟩

def above (p : V → ℝ) (r : ℝ) := univ.filter fun v => r < p v

omit [DecidableEq V] in
theorem ascend {p : V → ℝ} {e : Edge V} {r : ℝ} (h : cross (above p r) e) :
    0 < diff p e := by
  simp only [above,cross,mem_filter,mem_univ,true_and,not_lt] at h
  exact sub_pos.mpr (h.1.trans_lt h.2)

omit [DecidableEq V] in
theorem descend {p : V → ℝ} {e : Edge V} {r : ℝ} (h : cross (above p r) e.swap) :
    diff p e < 0 := by
  simp only [above,cross,mem_filter,mem_univ,true_and,not_lt,Prod.fst_swap,Prod.snd_swap] at h
  exact sub_neg.mpr (h.1.trans_lt h.2)

omit [DecidableEq V] in
theorem enters {p : V → ℝ} {e : Edge V} (h : 0 < diff p e) :
    cross (above p (p e.1)) e := by
  simp [cross,above,sub_pos.mp h]

end Multi.Lab
