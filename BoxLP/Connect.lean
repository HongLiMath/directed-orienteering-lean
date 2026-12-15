import BoxLP.Sparse
import BoxLP.Optimize

open Finset
open scoped Classical
noncomputable section
namespace DirectedOP.MD
open Multi PathTSP.Exact
variable {V : Type} [DecidableEq V]

theorem cast_total {I : Type} [DecidableEq I] (f : I → ℚ) {l : List I} (h : l.Nodup) :
    (total f l:ℝ) = ∑ i ∈ l.toFinset, (f i:ℝ) := by
  induction l with
  | nil => simp [total]
  | cons i l ih =>
    obtain ⟨g,t⟩ := List.nodup_cons.mp h
    rw [total,Rat.cast_add,ih t,List.toFinset_cons,sum_insert (by simpa using g)]

def writeFlow (vs : List V) (q : Edge V → ℚ) : Flow V :=
  (active vs).toList.map (fun e => (e,q e))

theorem write_size (vs : List V) (q : Edge V → ℚ) :
    (writeFlow vs q).length ≤ vs.length * vs.length := by
  simp only [writeFlow,List.length_map,length_toList,active,card_product]
  exact Nat.mul_le_mul (List.toFinset_card_le vs) (List.toFinset_card_le vs)

section
variable [Fintype V] {vs D : List V} {q : Edge V → ℚ}

theorem write_rep (h : Adm (active vs) (clients vs D) (vector q)) :
    Represents (writeFlow vs q) (vector q) := by
  intro c
  rw [integral,writeFlow,total.map,cast_total _ (nodup_toList _),toList_toFinset,PathTSP.cost]
  rw [← sum_subset (subset_univ (active vs)) (fun e _ ne => by rw [h.2.1 _ ne,mul_zero])]
  apply sum_congr rfl
  intro e _
  simp [vector,coeffs,mul_comm]

theorem write_feas (h : Adm (active vs) (clients vs D) (vector q)) :
    Feasible vs D (writeFlow vs q) := by
  apply ofAdm (write_rep h) h
  intro u hu
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp hu
  refine ⟨?_,?_⟩
  · simpa [active,allowed] using mem_toList.mp he
  have p : 0 ≤ (q e:ℝ) := h.1 e
  exact_mod_cast p

def costs (J : Instance V) : Edge V → ℚ := fun e => J.d e.1 e.2

def solveFinite (J : Instance V) (vs D : List V) : Flow V :=
  writeFlow vs (Multi.dense (active vs) (clients vs D) (costs J))

theorem solveFinite_opt (J : Instance V) (h : ∃ F, Feasible vs D F) :
    Optimal J vs D (solveFinite J vs D) := by
  obtain ⟨F,hF⟩ := h
  have k := dense_spec (c:=costs J) (fun e => J.nonneg e.1 e.2) ⟨_,toAdm hF⟩
  refine ⟨write_feas k.1,fun P hP => ?_⟩
  rw [← Rat.cast_le (K:=ℝ),solveFinite,(write_rep k.1) J.d,(collect_rep P) J.d]
  exact k.2 _ (toAdm hP)
end

def finiteIndex (J : Instance V) : Fintype V :=
  ⟨J.vertices.toFinset,fun v => List.mem_toFinset.mpr (J.complete v)⟩

def exactLP : LPAlg V := fun J vs D =>
  letI : Fintype V := finiteIndex J
  solveFinite J vs D

theorem exactLP_ok : SolvesLP (exactLP (V:=V)) := by
  intro J vs D _ _ _ _ h
  letI : Fintype V := finiteIndex J
  exact solveFinite_opt J h

theorem exactLP_size (J : Instance V) (vs D : List V) :
    (exactLP J vs D).length ≤ vs.length * vs.length := by
  letI : Fintype V := finiteIndex J
  exact write_size vs (Multi.dense (active vs) (clients vs D) (costs J))

def withRounding (rnd : RoundAlg V) (G : Graph V)
    (s t : V) (B : ℚ) (hb : 0 ≤ B) := viaLP exactLP rnd G s t B hb

theorem withRounding_infeasible (rnd : RoundAlg V) (G : Graph V)
    (s t : V) (B : ℚ) (hb : 0 ≤ B) :
    withRounding rnd G s t B hb = none ↔ ¬ ∃ o, G.feasible s t B o :=
  viaLP_infeasible exactLP rnd G s t B hb

theorem withRounding_spec {rnd : RoundAlg V} (hr : RoundsLP rnd)
    (G : Graph V) (s t : V) (B : ℚ) (hb : 0 ≤ B) {xs : List V}
    (hz : withRounding rnd G s t B hb = some xs) :
    G.feasible s t B xs ∧
    ∀ o, G.feasible s t B o → G.gain s t o ≤ 1200 * G.gain s t xs :=
  viaLP_spec exactLP_ok hr G s t B hb hz

end DirectedOP.MD
