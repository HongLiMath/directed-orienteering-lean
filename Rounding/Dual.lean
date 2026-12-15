import Rounding.Tangent
open Finset
open scoped Classical
noncomputable section
namespace Multi
open Farkas
variable {V : Type} [Fintype V] [DecidableEq V]

abbrev Weight (V : Type) := Finset V → ℝ
def entry (S : Finset V) (e : Edge V) : ℝ := if cross S e then 1 else 0
def toll (y : Weight V) (e : Edge V) := ∑ S, y S * entry S e
def diff (p : V → ℝ) (e : Edge V) := p e.2 - p e.1
def Supported (x r : Weights V) := ∀ e, r e ≠ 0 → 0 < x e

/-- A dual restricted to the support of an optimum. Only entering cuts
are priced here. An Eulerian multiset pays the same for half of each
two-way cut. -/
structure Price (U : Finset V) (w x : Weights V) (y : Weight V) : Prop where
  nn : ∀ S, 0 ≤ y S
  active : ∀ S, 0 < y S → tight U x S
  linear : ∃ p, ∀ e, 0 < x e → w e = diff p e + toll y e

variable {A : Finset (Edge V)} {U S : Finset V} {w x r : Weights V} {y : Weight V}

omit [DecidableEq V] in
theorem cap_eq (x : Weights V) (S : Finset V) :
    mix (entry S) x = cap x S := by
  simp [mix,entry,cap,cutIn,sum_filter,ite_mul]

theorem sum_sign (p : V → ℝ) (e : Edge V) : ∑ v, p v * sign v e = diff p e := by
  simp [sign,diff,mul_sub,sum_sub_distrib,mul_ite]

theorem price_identity (h : Price U w x y) (z : Supported x r) (b : circ r) :
    mix w r = ∑ S, y S * cap r S := by
  obtain ⟨p,g⟩ := h.linear
  have t : mix (diff p) r = 0 := by
    calc
      _ = ∑ v, p v * divg r v := by
        simp only [divg,mix,mul_sum,← mul_assoc]
        rw [sum_comm (s:=univ) (t:=univ) (f:=fun v e => p v * (sign v e : ℝ) * r e)]
        simp only [← sum_mul,sum_sign]
      _ = 0 := by simp [b _]
  have a : mix w r = mix (diff p) r + mix (toll y) r := by
    rw [mix,mix,mix,← sum_add_distrib]
    apply sum_congr rfl
    intro e _
    by_cases k : r e = 0
    · simp [k]
    rw [g e (z e k),add_mul]
  rw [a,t,zero_add]
  simp only [mix,toll,← cap_eq,sum_mul,mul_sum,mul_assoc]
  rw [sum_comm]

theorem price_total (h : Price U w x y) (a : Adm A U x) :
    mix w x = ∑ S, y S := by
  rw [price_identity h (fun e t => (a.1 e).lt_of_ne (Ne.symm t)) a.2.2.1]
  apply sum_congr rfl
  intro S _
  rcases (h.nn S).eq_or_lt with g|g
  · rw [← g,zero_mul]
  rw [(h.active S g).2,mul_one]

abbrev Index (V : Type) := V ⊕ V ⊕ Edge V ⊕ Edge V ⊕ Finset V

def absent (x : Weights V) (a e : Edge V) : ℝ :=
  if x a = 0 ∧ a = e then 1 else 0
def normals (U : Finset V) (x : Weights V) : Index V → Weights V
  | .inl v => fun e => (sign v e : ℝ)
  | .inr (.inl v) => fun e => -(sign v e : ℝ)
  | .inr (.inr (.inl a)) => absent x a
  | .inr (.inr (.inr (.inl a))) => fun e => -absent x a e
  | .inr (.inr (.inr (.inr S))) => fun e => if tight U x S then entry S e else 0

theorem tangent_of {d : Weights V} (q : ∀ j, mix (normals U x j) d ≥ 0) :
    Tangent U x d := by
  refine ⟨?_,?_,?_⟩
  · intro e g
    have p := q (.inr (.inr (.inl e)))
    have n := q (.inr (.inr (.inr (.inl e))))
    simp [normals,mix,absent,g,ite_mul,neg_mul] at p n
    linarith
  · intro v
    have p : 0 ≤ divg d v := q (.inl v)
    have n := q (.inr (.inl v))
    simp only [normals,mix,neg_mul,sum_neg_distrib] at n
    exact le_antisymm (neg_nonneg.mp n) p
  intro S t
  simpa only [normals,t,if_true,cap_eq] using q (.inr (.inr (.inr (.inr S))))

theorem Optimal.priced (h : Optimal A U w x) : ∃ y, Price U w x y := by
  obtain ⟨q,b,m⟩ := cone (normals U x) w (fun _ g => h.direction (tangent_of g))
  let p := fun v => q (.inl v) - q (.inr (.inl v))
  let y := fun S => if tight U x S then q (.inr (.inr (.inr (.inr S)))) else 0
  refine ⟨y,fun S => ?_,fun S pos => ?_,p,fun e pe => ?_⟩
  · unfold y
    split
    · exact b _
    exact le_rfl
  · by_contra t
    simp [y,t] at pos
  have z (a : Edge V) : absent x a e = 0 := by
    by_cases k : a = e
    · simp [absent,k,pe.ne']
    simp [absent,k]
  rw [m]
  simp only [Index,Fintype.sum_sum_type,normals,z,neg_zero,mul_zero,sum_const_zero,
    zero_add,mul_neg,sum_neg_distrib]
  rw [← sum_sign,← add_assoc,← sub_eq_add_neg,← sum_sub_distrib]
  congr 1
  · simp only [p,sub_mul]
  unfold toll
  apply sum_congr rfl
  intro S _
  by_cases g : tight U x S <;> simp [y,g]

end Multi
