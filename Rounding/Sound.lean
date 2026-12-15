import Rounding.Collapse
open Finset
open scoped Classical
noncomputable section
namespace Multi.Site
open Frame PathTSP.Exact
variable {V : Type} [Fintype V] [DecidableEq V] (P : Site V) [P.Valid]
  {S T : Finset V} {v w : V}

theorem Dnn (S : Finset V) : 0 ≤ P.D S := (Nice.diam_bounds P.lm S).1

theorem small_sound : P.small.Sound := by
  have p := P.lm.feasible.1
  refine ⟨⟨push_nn p P.proj,fun e k => False.elim (k (mem_univ _)),
    circ_push P.lm.feasible.2.2.1 _,fun _ => P.admits⟩,push_diag _ _,?_,?_,?_,?_,?_,?_⟩
  · intro S _
    change 0 ≤ P.price S
    unfold price
    split
    · exact P.Dnn _
    split
    · exact add_nonneg (P.lm.nn _) (P.Dnn _)
    exact P.lm.nn _
  · intro S m
    have a := P.lm.active _ (P.visible_in m).1
    refine ⟨a.1.1.image P.proj,?_⟩
    change cap (vector (push P.proj P.q)) (P.port S) = 1
    rw [cap_push,P.port_pre m]
    exact a.2
  · intro S m
    apply strong_push p P.onto
    change Strong (vector P.q) (pre P.proj (P.port S))
    rw [P.port_pre m]
    exact P.lm.strong _ (P.visible_in m).1
  · rintro S i T j ⟨A,m⟩
    obtain ⟨v,rfl⟩ := P.onto A
    have k := mem_inter.mp m
    have g := P.lm.nested _ (P.visible_in i).1 _ (P.visible_in j).1
      ⟨v,mem_inter.mpr ⟨(P.port_iff i).mp k.1,(P.port_iff j).mp k.2⟩⟩
    exact g.imp (fun b => P.port_subset b) (fun b => P.port_subset b)
  · intro S m
    rw [P.loose_eq] at m
    obtain ⟨v,k⟩ := (P.lm.active _ (P.inside m).1).1.1
    change (P.port S).card = 1
    rw [P.tile_kid m k,card_singleton]
  intro S m T sub ne
  change 1 ≤ cap (vector (push P.proj P.q)) T
  rw [cap_push]
  apply P.lm.feasible.2.2.2
  · obtain ⟨A,b⟩ := ne
    obtain ⟨v,rfl⟩ := P.onto A
    exact ⟨v,mem_pre.mpr b⟩
  intro v i
  have j := (P.port_iff m).mp (sub (mem_pre.mp i))
  exact (P.lm.active S (P.visible_in m).1).1.2 j

theorem part_ne (a : S ∈ P.main) : S ≠ P.W :=
  fun e => (P.here a).2.2 (by rw [e])

theorem independent : Disjoint P.M P.K :=
  disjoint_left.mpr (fun _ m n => (mem_sdiff.mp (mem_filter.mp n).1).2 m)

theorem apart : Disjoint P.main P.border := disjoint_left.mpr
  (fun _ m n => P.part_ne m (P.border_iff.mp n).1)

theorem price_M (h : S ∈ P.M) : P.price S = P.y S := by
  have n := disjoint_left.mp P.independent h
  rw [price,if_neg (P.part_ne (mem_union_left _ h)),if_neg n]

theorem price_K (h : S ∈ P.K) : P.price S = P.y S + P.D S := by
  rw [price,if_neg (P.part_ne (mem_union_right _ h)),if_pos h]

theorem costs :
    P.small.full = mass P.y P.M + (∑ S ∈ P.K, (P.y S + P.D S)) + P.boundary ∧
    P.small.extra = ∑ S ∈ P.K, (P.y S + P.D S) := by
  have j : ∑ S ∈ P.K, P.price S = ∑ S ∈ P.K, (P.y S + P.D S) :=
    sum_congr rfl fun _ h => P.price_K h
  constructor
  · change ∑ S ∈ P.visible, P.price S = _
    have a : ∑ S ∈ P.border, P.price S = P.boundary := by
      by_cases k : P.W ∈ P.L <;> simp [border,boundary,price,k]
    rw [visible,sum_union P.apart,main,sum_union P.independent,a,j]
    rw [show ∑ S ∈ P.M, P.price S = mass P.y P.M from sum_congr rfl fun _ h => P.price_M h]
  rw [Core.extra,P.loose_eq]
  exact j

end Multi.Site
