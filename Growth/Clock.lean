import Growth.Fuel
import Growth.Catalog
open Finset
open scoped Classical
noncomputable section
namespace Multi.Core
variable {X I : Type} [Fintype X] [DecidableEq X] [DecidableEq I]
  {C : Core X I} {J K H U : Finset (Block X)} {i : ℕ}

def Advanced (C : Core X I) (J : Finset (Block X)) (i : ℕ) :=
  i = 0 ∨ i * (C.floorPay / 50)^50 < C.potential J

theorem Advanced.bound (h : C.Sound) (l : C.Light J) (a : C.Advanced J i) :
    i ≤ restarts (Fintype.card X) := by
  rcases a with rfl|a
  · exact Nat.zero_le _
  by_contra! r
  have g : (restarts (Fintype.card X):ℚ) ≤ (i:ℚ) := by exact_mod_cast r.le
  exact a.not_ge ((l.upper h).trans (mul_le_mul_of_nonneg_right g (by positivity)))

theorem Advanced.more (a : C.Advanced J i)
    (g : C.potential J + (C.floorPay/50)^50 < C.potential K) :
    C.Advanced K (i+1) := by
  right
  have k : (i:ℚ) * (C.floorPay/50)^50 ≤ C.potential J := by
    rcases a with rfl|a
    · simpa using C.potential_nn J
    exact a.le
  rw [Nat.cast_succ,add_mul,one_mul]
  exact lt_of_le_of_lt (add_le_add k le_rfl) g

def ticks (n a b c : ℕ) := (a * (n^3+1) + b) * (n+1) + c
def fuel (n : ℕ) := (restarts n + 1) * (n^3+1) * (n+1)

theorem tick_high {n a b c d e f : ℕ} (g : d < a) (p : e ≤ n^3) (q : f ≤ n) :
    ticks n d e f < ticks n a b c := by
  have x := Nat.mul_le_mul_right (n^3+1) (Nat.succ_le_of_lt g)
  rw [Nat.succ_mul] at x
  have y := Nat.mul_le_mul_right (n+1)
    (show d*(n^3+1)+e+1 ≤ a*(n^3+1)+b by omega)
  rw [Nat.succ_mul] at y
  unfold ticks
  omega

theorem tick_mid {n a b c e f : ℕ} (p : e < b) (q : f ≤ n) :
    ticks n a e f < ticks n a b c := by
  have y := Nat.mul_le_mul_right (n+1)
    (show a*(n^3+1)+e+1 ≤ a*(n^3+1)+b by omega)
  rw [Nat.succ_mul] at y
  unfold ticks
  omega

def remaining (C : Core X I) (J U H : Finset (Block X)) (i : ℕ) :=
  let n := Fintype.card X
  ticks n (restarts n-i) (n^3 - (C.marks J U).card) H.card

omit [DecidableEq I] in
theorem max_fuel (C : Core X I) (J U H : Finset (Block X)) (s : H.card ≤ Fintype.card X) :
    C.remaining J U H 0 < fuel (Fintype.card X) := by
  unfold remaining fuel
  dsimp only
  simpa [ticks] using tick_high (b:=0) (c:=0)
    (Nat.lt_succ_self (restarts (Fintype.card X)))
    (Nat.sub_le (Fintype.card X ^ 3) (C.marks J U).card) s

end Multi.Core
