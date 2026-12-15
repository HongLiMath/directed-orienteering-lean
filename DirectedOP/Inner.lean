import DirectedOP.InnerStep

namespace DirectedOP
open Scale
variable {V : Type} [DecidableEq V] (J : Instance V) (a b : V) (H : Rat)
  (A : Anchor V) (y : Vec V)

/-- Left is a separating price vector. Right is a collection of responses. -/
abbrev Answer (V : Type) := Sum (V → Nat) (List (Decomp V))

def test (h : Vec V) : Nat → Answer V
  | 0 => .inr []
  | k+1 =>
    let q := prices h
    let z := DP.response J q (count J) a b H
    let c := dense J (Decomp.credit A z)
    if (stepCost J : Rat) < gap J.vertices (asRat q) y c then .inl q
    else
      match test (dense J (raise h y c)) k with
      | .inl d => .inl d
      | .inr zs => .inr (z::zs)

def InnerInvariant (h : Vec V) (k : Nat) : Answer V → Prop
  | .inl d => Separates J a b H y d
  | .inr zs =>
    zs.length = k ∧ (∀ z ∈ zs, ValidResponse J a b H z) ∧
    ∃ f : Vec V,
      energy J.vertices f ≤ energy J.vertices h + (k : Rat)*(3*(stepCost J : Rat)) ∧
      ∀ v, h v + (k : Rat)*y v ≤ f v + total (fun z => Decomp.credit A z v) zs

theorem test_spec (ha : IsAnchor A) (hb : J.d a b ≤ H) (hy : Box 1 y)
    (h : Vec V) (k i : Nat) (hi : i+k = count J) (hh : Box (i : Rat) h) :
    InnerInvariant J a b H A y h k (test J a b H A y h k) := by
  induction k generalizing i h with
  | zero =>
    rw [test,InnerInvariant]
    refine ⟨rfl,by simp,h,?_,?_⟩
    · change _ ≤ _ + 0 * _
      grind
    · intro v
      rw [total]
      change _ + 0 * _ ≤ _
      grind
  | succ k ih =>
    let q := prices h
    let z := DP.response J q (count J) a b H
    let c := Decomp.credit A z
    have hq : ∀ v, q v ≤ count J := fun v => Nat.le_trans (prices_le hh v) (by omega)
    have hresp := response_theorem A J ha a b H hq hb
    have hz : ValidResponse J a b H z := ⟨hresp.1,hresp.2.1,hresp.2.2.1⟩
    have hc : Box (capacity J : Rat) c := hresp.2.2.2.1
    rw [test]
    simp only [dense_eq]
    by_cases hfail : (stepCost J : Rat) < gap J.vertices (asRat q) y c
    · rw [if_pos hfail]
      exact separator J a b H A ha hb hq hfail
    rw [if_neg hfail]
    have hpass : gap J.vertices (asRat q) y c ≤ (stepCost J : Rat) := by grind
    have he := raise_energy J hy (fun v => (hh v).1) hc hpass
    have ht := ih (raise h y c) (i+1) (by omega) (raise_box hy hh (fun v => (hc v).1))
    cases heq : test J a b H A y (raise h y c) k with
    | inl d =>
      rw [heq] at ht
      exact ht
    | inr zs =>
      rw [heq,InnerInvariant] at ht
      obtain ⟨hl,hvalid,f,hf,hbal⟩ := ht
      change InnerInvariant J a b H A y h (k+1) (.inr (z::zs))
      rw [InnerInvariant]
      refine ⟨by rw [List.length_cons,hl],?_,f,?_,?_⟩
      · intro w hw
        rcases List.mem_cons.mp hw with rfl|hu
        · exact hz
        · exact hvalid _ hu
      · rw [Rat.natCast_add,Rat.add_mul]
        change _ ≤ _ + (_ + 1 * _)
        rw [Rat.one_mul]
        grind
      · intro v
        have hstep : h v + (y v - c v) ≤ raise h y c v := by
          unfold raise rect
          split <;> grind
        have hu := hbal v
        rw [Rat.natCast_add,Rat.add_mul,total]
        change _ + (_ + 1 * _) ≤ f v + (c v + _)
        rw [Rat.one_mul]
        grind

def check := test J a b H A y (fun _ => 0) (count J)

def Covered (zs : List (Decomp V)) :=
  zs.length = count J ∧ (∀ z ∈ zs, ValidResponse J a b H z) ∧
  ∀ v, demand J y v * (count J : Rat) ≤ total (fun z => Decomp.credit A z v) zs

def CheckSpec : Answer V → Prop
  | .inl d => Separates J a b H y d
  | .inr zs => Covered J a b H A y zs

theorem check_spec (ha : IsAnchor A) (hb : J.d a b ≤ H) (hy : Box 1 y) :
    CheckSpec J a b H A y (check J a b H A y) := by
  have hh : Box ((0 : Nat) : Rat) (fun _ : V => 0) :=
    fun _ => ⟨Rat.le_refl,Rat.le_refl⟩
  have h := test_spec J a b H A y ha hb hy _ (count J) 0 (by omega) hh
  unfold check
  cases he : test J a b H A y (fun _ => 0) (count J) with
  | inl d => rw [he] at h; exact h
  | inr zs =>
    rw [he,InnerInvariant] at h
    obtain ⟨hl,hval,f,hf,hbal⟩ := h
    rw [energy_zero,Rat.zero_add] at hf
    refine ⟨hl,hval,?_⟩
    intro v
    have hv := hbal v
    have hu := end_bound J f hf v
    have hn : 0 ≤ total (fun z => Decomp.credit A z v) zs :=
      total.nonneg (fun z _ => (Decomp.credit_bounds A z v).1)
    unfold demand rect
    split
    · rwa [Rat.zero_mul]
    · rw [mul_sub_left,margin_eq J a,Rat.mul_comm (y v)]
      grind

end DirectedOP
