import BoxLP.MinimumCut
open Finset
open scoped Classical
noncomputable section
namespace Multi
open PathTSP LP
variable {V : Type} [Fintype V] [DecidableEq V]

def scaleUp (x : Weights V) : Weights V := fun e => (limit V:ℝ) * x e

theorem factor_pos (V : Type) [Fintype V] : 0 < (limit V:ℝ) := by
  exact_mod_cast Nat.zero_lt_succ _

def balance (v : V) : LP.Row (Edge V) := ⟨sign v,0⟩
def banned (e : Edge V) := upper {e} 0
def base (A : Finset (Edge V)) :=
  ((univ.image balance) ∪ univ.image (fun v => (balance v).rev)) ∪ Aᶜ.image banned

def demand (S : Finset V) : LP.Row (Edge V) :=
  ⟨fun e => if e ∈ cutIn S then -(limit V : ℤ) else 0,-1⟩
def sets (U : Finset V) := U.powerset.filter Finset.Nonempty
def master (A : Finset (Edge V)) (U : Finset V) := base A ∪ (sets U).image demand

variable {A : Finset (Edge V)} {U : Finset V} {x : Weights V}

omit [DecidableEq V] in
theorem cap_scale (x : Weights V) (S : Finset V) :
    cap (scaleUp x) S = (limit V:ℝ) * cap x S := by simp [cap,scaleUp,mul_sum]

theorem demand_score (S : Finset V) (x : Weights V) :
    (demand S).score x = 1 - (limit V:ℝ) * cap x S := by
  simp [demand,LP.Row.normal,LP.Row.score,dotProduct,ite_mul,
    cap,mul_sum,neg_mul,sum_neg_distrib]
  ring

theorem base_ok (p : Box x) :
    (∀ r ∈ base A, r.score x ≤ 0) ↔ (∀ e, e ∉ A → scaleUp x e = 0) ∧ circ (scaleUp x) := by
  have h (v : V) : (balance v).score x = divg x v := by
    simp [balance,LP.Row.normal,LP.Row.score,dotProduct,divg]
  have g (v : V) : divg (scaleUp x) v = (limit V:ℝ) * divg x v := by
    simp only [scaleUp,divg,mul_sum]
    apply sum_congr rfl
    intro e _
    ring
  have f := factor_pos V
  simp only [base,forall_mem_union,forall_mem_image,mem_univ,true_implies,mem_compl,
    rev_score,banned,up_score,Int.cast_zero,mass,sum_singleton,sub_zero,h,neg_nonpos]
  constructor
  · rintro ⟨⟨c,d⟩,q⟩
    refine ⟨fun e n => ?_,fun v => ?_⟩
    · simp [scaleUp,le_antisymm (q n) (p e).1]
    rw [g,le_antisymm (@c v) (@d v),mul_zero]
  rintro ⟨s,c⟩
  have k (v) : divg x v = 0 := by
    have t := c v
    rw [g] at t
    exact (mul_eq_zero.mp t).resolve_left f.ne'
  refine ⟨⟨fun v => (k v).le,fun v => (k v).ge⟩,?_⟩
  intro e n
  exact ((mul_eq_zero.mp (s e n)).resolve_left f.ne').le

theorem master_eq :
    Feas (master A U) x ↔ Box x ∧ Adm A U (scaleUp x) := by
  simp only [Feas,master,forall_mem_union,forall_mem_image,sets,mem_filter,
    mem_powerset,demand_score,sub_nonpos]
  constructor
  · rintro ⟨p,b,c⟩
    obtain ⟨a,g⟩ := (base_ok p).mp b
    refine ⟨p,fun e => mul_nonneg (factor_pos V).le (p e).1,a,g,fun S n h => ?_⟩
    rw [cap_scale]
    exact c ⟨h,n⟩
  rintro ⟨p,_,a,g,c⟩
  refine ⟨p,(base_ok p).mpr ⟨a,g⟩,?_⟩
  rintro S ⟨h,n⟩
  rw [← cap_scale]
  exact c S n h

theorem master_bound (A : Finset (Edge V)) (U : Finset V) :
    Bounds (master A U) (limit V) := by
  have p : (1:ℝ) ≤ 2^(limit V) := one_le_pow₀ (by norm_num)
  have t : (limit V:ℝ) ≤ 2^(limit V) := by
    exact_mod_cast (Nat.lt_two_pow_self (n:=limit V)).le
  have b (v : V) : (balance v).small (limit V) := by
    refine ⟨by simp [balance],fun e => ?_⟩
    by_cases h : e.2 = v <;> by_cases k : e.1 = v <;>
      simp [balance,LP.Row.normal,sign,h,k] <;> linarith
  intro r m
  simp only [master,base,mem_union,mem_image] at m
  rcases m with ((⟨v,_,rfl⟩|⟨v,_,rfl⟩)|⟨e,_,rfl⟩)|⟨S,_,rfl⟩
  · exact b v
  · exact (b v).rev
  · exact up_small _ (by simp)
  refine ⟨by simpa [demand] using p,fun e => ?_⟩
  by_cases k : e ∈ cutIn S <;> simp [LP.Row.normal,demand,k]; linarith

def checks (A : Finset (Edge V)) (U : Finset V) (x : Weights V) :=
  base A ∪ U.image (fun a => demand (best U a x))

def inspector (A : Finset (Edge V)) (U : Finset V) : Probe (master A U) where
  localRows := checks A U
  sound := by
    intro x b r m
    rcases mem_union.mp m with h|h
    · exact mem_union_left _ h
    obtain ⟨v,hv,rfl⟩ := mem_image.mp h
    have k := best_cut hv (x:=x) (fun e => (b e).1)
    exact mem_union_right _ (mem_image_of_mem _
      (mem_filter.mpr ⟨mem_powerset.mpr k.sub,⟨v,k.anchor⟩⟩))
  detect := by
    intro x b r m _
    rcases mem_union.mp m with h|h
    · exact ⟨r,mem_union_left _ h,le_rfl⟩
    obtain ⟨S,hs,rfl⟩ := mem_image.mp h
    obtain ⟨sub,ne⟩ := mem_filter.mp hs
    have s := mem_powerset.mp sub
    obtain ⟨a,ha⟩ := ne
    have k := best_cut (s ha) (x:=x) (fun e => (b e).1)
    refine ⟨_,mem_union_right _ (mem_image_of_mem _ (s ha)),?_⟩
    rw [demand_score,demand_score]
    exact sub_le_sub_left (mul_le_mul_of_nonneg_left (k.least S ha s) (factor_pos V).le) _

def localBound (n m : ℕ) := n+n+m+n

theorem checks_count (A : Finset (Edge V)) (U : Finset V) (x : Weights V) :
    (checks A U x).card ≤ localBound (Fintype.card V) (Fintype.card (Edge V)) := by
  unfold checks base
  exact (card_union_le ..).trans (Nat.add_le_add
    ((card_union_le ..).trans (Nat.add_le_add
      ((card_union_le ..).trans (Nat.add_le_add (image_bound ..) (image_bound ..)))
      (image_bound ..))) (image_bound ..))

end Multi
