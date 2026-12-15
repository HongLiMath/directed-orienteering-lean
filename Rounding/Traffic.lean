import Rounding.Readout
open Finset
open scoped Classical
noncomputable section
namespace Multi
open Farkas
variable {V : Type} [Fintype V] [DecidableEq V]

def load (z : Copies V) (w : Weights V) := mix w (liftNat z)
def hits (z : Copies V) (S : Finset V) := cap (liftNat z) S
def onSet (W : Finset V) (q : Edge V → ℚ) (z : Copies V) :=
  ∀ e, z e ≠ 0 → e.1 ∈ W ∧ e.2 ∈ W ∧ 0 < q e
def net (z : Copies V) (v : V) := divg (liftNat z) v

structure Link (q : Edge V → ℚ) (W : Finset V) (s t : V) (z : Copies V) : Prop where
  used : onSet W q z
  delta : ∀ v, net z v = (sign v (s,t):ℝ)

omit [DecidableEq V] in
@[simp] theorem load_add (a b : Copies V) (w : Weights V) :
    load (a+b) w = load a w + load b w := by
  simp [load,mix,liftNat,mul_add,sum_add_distrib]

omit [DecidableEq V] in
@[simp] theorem hits_add (a b : Copies V) (S : Finset V) :
    hits (a+b) S = hits a S + hits b S := by
  simp [hits,cap,liftNat,sum_add_distrib]

@[simp] theorem net_add (a b : Copies V) (v : V) : net (a+b) v = net a v + net b v := by
  simp [net,divg,liftNat,mul_add,sum_add_distrib]

omit [DecidableEq V] in
@[simp] theorem hits_zero (S : Finset V) : hits 0 S = 0 := by simp [hits,cap,liftNat]
omit [DecidableEq V] in
@[simp] theorem load_zero (w : Weights V) : load 0 w = 0 := by simp [load,mix,liftNat]
@[simp] theorem net_zero (v : V) : net 0 v = 0 := by simp [net,divg,liftNat]

omit [DecidableEq V] in
theorem hits_nn (z : Copies V) (S : Finset V) : 0 ≤ hits z S :=
  sum_nonneg fun _ _ => Nat.cast_nonneg _

variable {z r : Copies V} {q : Edge V → ℚ} {W S : Finset V} {u v t : V}

omit [Fintype V] [DecidableEq V] in
theorem onSet.add (a : onSet W q z) (b : onSet W q r) : onSet W q (z+r) := by
  intro e k
  by_cases h : z e = 0
  · exact b e (by simpa [h] using k)
  exact a e h

theorem Link.idle (q : Edge V → ℚ) (W : Finset V) (u : V) : Link q W u u 0 :=
  ⟨by simp [onSet],fun i => by simp [sign]⟩

theorem Link.add (a : Link q W u v z) (b : Link q W v t r) : Link q W u t (z+r) := by
  refine ⟨a.used.add b.used,fun i => ?_⟩
  rw [net_add,a.delta,b.delta,← Int.cast_add]
  simp only [sign]
  congr 1
  abel

theorem Link.monotone (a : Link q W u v z) (h : W ⊆ S) : Link q S u v z :=
  ⟨fun _ k => ⟨h (a.used _ k).1,h (a.used _ k).2.1,(a.used _ k).2.2⟩,a.delta⟩

theorem Link.closed (a : Link q W u u z) : circ (liftNat z) := by
  intro v
  change net z v = _
  rw [a.delta]
  simp [sign]

theorem Link.crossing (a : Link q W u v z) (j : u ∉ S) (k : v ∈ S) : 1 ≤ hits z S := by
  have e : ∑ i ∈ S, divg (liftNat z) i = (1:ℝ) := by
    change ∑ i ∈ S, net z i = _
    simp [a.delta,sign,sum_sub_distrib,j,k]
  unfold divg at e
  rw [sum_comm] at e
  simp only [← sum_mul,sign_sum,sub_mul,ite_mul,one_mul,zero_mul,sum_sub_distrib] at e
  rw [hits,cap,cutIn,sum_filter]
  rw [← e]
  exact sub_le_self _ (sum_nonneg fun i _ => by split <;> simp [liftNat])

def unit (s t : V) : Copies V := fun e => if s ≠ t ∧ e = (s,t) then 1 else 0

theorem unit_load (w : Weights V) (s t : V) (d : ∀ v, w (v,v) = 0) :
    load (unit s t) w = w (s,t) := by
  by_cases m : s = t
  · simp [load,unit,mix,liftNat,m,d]
  simp [load,mix,unit,liftNat,m,mul_ite]

theorem unit_hits (s t : V) (S : Finset V) : hits (unit s t) S = entry S (s,t) := by
  rw [hits,← cap_eq]
  exact unit_load _ _ _ (fun v => by simp [entry,cross])

theorem unit_link (l : u ∈ W) (r : v ∈ W) (a : u = v ∨ 0 < q (u,v)) :
    Link q W u v (unit u v) := by
  by_cases n : u = v
  · subst v
    have z : unit u u = 0 := by funext e;simp [unit]
    rw [z]
    exact Link.idle ..
  constructor
  · intro e k
    have j : e = (u,v) := by simpa [unit,n] using k
    rw [j]
    exact ⟨l,r,a.resolve_left n⟩
  intro i
  simp [net,divg,liftNat,unit,n,mul_ite]

end Multi
