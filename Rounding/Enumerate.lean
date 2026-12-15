import Rounding.Key
import BoxLP.Shore

/-! At most n² tight customer sets, using at most n³ order optimizations. -/
open Finset
open scoped Classical
noncomputable section
namespace Multi
open PathTSP.Exact
variable {V : Type} [Fintype V] [DecidableEq V] {U S : Finset V}
  {A : Finset (Edge V)} {q : Edge V → ℚ} {a b i : V}

def force (q : Edge V → ℚ) (a b : V) : Edge V → ℚ :=
  fun e => q e + if e = (b,a) then 2 else 0

def qCap (q : Edge V → ℚ) (S : Finset V) := ∑ e ∈ cutIn S, q e

def testCut (U : Finset V) (q : Edge V → ℚ) (a b i : V) :=
  let v := force q a b
  shore (U.erase i) a (width v) v

def avoid (U : Finset V) (q : Edge V → ℚ) (a b i : V) :=
  decide (a ≠ i ∧ qCap (force q a b) (testCut U q a b i) = 1)

def candidate (U : Finset V) (q : Edge V → ℚ) (a b : V) :=
  U.filter fun i => avoid U q a b i = false

def enumerate (U : Finset V) (q : Edge V → ℚ) :=
  (univ.image (fun z : V × V => candidate U q z.1 z.2)).filter
    fun S => S.Nonempty ∧ qCap q S = 1

theorem enum_card (U : Finset V) (q : Edge V → ℚ) :
    (enumerate U q).card ≤ Fintype.card V * Fintype.card V := by
  rw [← Fintype.card_prod]
  exact (card_filter_le ..).trans (card_image_le.trans (card_le_univ _))

omit [DecidableEq V] in
theorem qCap_one : qCap q S = 1 ↔ cap (vector q) S = 1 := by
  rw [← Rat.cast_inj (α := ℝ)]
  simp [qCap,vector,cap]

theorem force_cap (aS : a ∈ S) (b : V) (q : Edge V → ℚ) :
    cap (vector (force q a b)) S = cap (vector q) S + if b ∈ S then 0 else 2 := by
  simp only [cap,vector,force,Rat.cast_add,apply_ite Rat.cast,Rat.cast_ofNat,
    Rat.cast_zero,sum_add_distrib,sum_ite_eq']
  by_cases k : b ∈ S <;> simp [cutIn,cross,aS,k]

theorem avoid_ok (h : Adm A U (vector q)) (m : a ∈ U) (b i : V) :
    avoid U q a b i = true ↔ ∃ S, tight U (vector q) S ∧ a ∈ S ∧ b ∈ S ∧ i ∉ S := by
  rw [avoid,decide_eq_true_eq,qCap_one]
  by_cases e : a = i
  · subst i
    simp
    exact fun S _ g _ => g
  let x := force q a b
  let L := testCut U q a b i
  have p (j) : 0 ≤ vector x j := by
    have u : 0 ≤ (q j:ℝ) := h.1 _
    simp only [vector,x,force,Rat.cast_add]
    exact add_nonneg u (by split <;> norm_num)
  have t : IsLeastCut (U.erase i) a (vector x) L := by
    unfold L testCut
    rw [(shore_spec (U.erase i) a (width_ok x)).1]
    exact best_cut (mem_erase.mpr ⟨e,m⟩) p
  have l : L ⊆ U := Subset.trans t.sub (erase_subset ..)
  have n : L.Nonempty := ⟨a,t.anchor⟩
  have g := h.2.2.2 _ n l
  have r : cap (vector x) L = cap (vector q) L + if b ∈ L then 0 else 2 :=
    force_cap t.anchor _ _
  have o : i ∉ L := fun z => notMem_erase _ _ (t.sub z)
  change a ≠ i ∧ cap (vector x) L = 1 ↔ _
  constructor
  · rintro ⟨_,d⟩
    have k : b ∈ L := by
      by_contra u
      rw [if_neg u] at r
      linarith
    rw [if_pos k] at r
    exact ⟨L,⟨⟨n,l⟩,by linarith⟩,t.anchor,k,o⟩
  rintro ⟨T,k,am,bm,im⟩
  have sub : T ⊆ U.erase i := fun j hj => mem_erase.mpr
    ⟨fun e => im (e ▸ hj),k.1.2 hj⟩
  have u := t.least _ am sub
  have cost : cap (vector x) T = 1 := by
    rw [show x = force q a b from rfl,force_cap am,k.2,if_pos bm,add_zero]
  rw [cost] at u
  exact ⟨e,le_antisymm u (by split at r <;> linarith)⟩

theorem candidate_eq (h : Adm A U (vector q)) (s : tight U (vector q) S)
    (g : Key U (vector q) S a b) : candidate U q a b = S := by
  ext i
  rw [candidate,mem_filter,Bool.eq_false_iff,Ne,avoid_ok h (s.1.2 g.1)]
  constructor
  · rintro ⟨_,r⟩
    by_contra n
    exact r ⟨_,s,g.1,g.2.1,n⟩
  intro m
  refine ⟨s.1.2 m,?_⟩
  rintro ⟨T,t,u,v,z⟩
  exact z (g.2.2 T t u v m)

theorem enumerate_ok (h : Adm A U (vector q)) :
    S ∈ enumerate U q ↔ tight U (vector q) S := by
  rw [enumerate,mem_filter,qCap_one]
  constructor
  · rintro ⟨r,n,m⟩
    refine ⟨⟨n,?_⟩,m⟩
    obtain ⟨a,_,e⟩ := mem_image.mp r
    rw [← e]
    exact filter_subset _ _
  intro s
  obtain ⟨a,b,t⟩ := key_exists h s
  exact ⟨mem_image.mpr ⟨(a,b),mem_univ _,candidate_eq h s t⟩,s.1.1,s.2⟩

end Multi
