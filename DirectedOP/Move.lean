import DirectedOP.Eliminate
namespace DirectedOP.Linear

variable {V : Type}

def ratioIndex (xs : List V) (b w : Vec V) :=
  minimumBy (fun x => b x / w x) (xs.filter fun x => decide (0 < w x))

def stepSize (xs : List V) (b w : Vec V) :=
  match ratioIndex xs b w with
  | none => 0
  | some x => b x / w x

def moved (xs : List V) (b w : Vec V) : Vec V :=
  let t := stepSize xs b w
  fun x => b x - t*w x

theorem step_spec {xs : List V} {b w : Vec V} (hb : ∀ v ∈ xs, 0 ≤ b v)
    (hw : ∃ v ∈ xs, w v = 1) :
    0 ≤ stepSize xs b w ∧
    (∃ v ∈ xs, moved xs b w v = 0) ∧ ∀ v ∈ xs, 0 ≤ moved xs b w v := by
  obtain ⟨z,hz,hone⟩ := hw
  have hm : z ∈ xs.filter (fun x => decide (0 < w x)) :=
    List.mem_filter.mpr ⟨hz,decide_eq_true (by rw [hone];decide)⟩
  obtain ⟨u,hu,hmem,_⟩ := min_exists (fun x => b x / w x) hm
  have hmin := (minimum_spec _ hu).2
  obtain ⟨hux,hpu⟩ := List.mem_filter.mp hmem
  have hp : 0 < w u := of_decide_eq_true hpu
  have he : stepSize xs b w = b u / w u := by
    rw [stepSize,ratioIndex,hu]
  have hs : 0 ≤ stepSize xs b w := by
    rw [he]
    exact quotient_nonneg (hb _ hux) hp
  refine ⟨hs,⟨u,hux,?_⟩,?_⟩
  · unfold moved
    rw [he,quotient_eq hp]
    grind
  · intro v hv
    have hv' := hb _ hv
    by_cases h : 0 < w v
    · have ht := hmin v (List.mem_filter.mpr ⟨hv,decide_eq_true h⟩)
      have hh := Rat.mul_le_mul_of_nonneg_right ht (Rat.le_of_lt h)
      rw [quotient_eq h,← he] at hh
      unfold moved
      grind
    · have hh := Rat.mul_le_mul_of_nonneg_left (show w v ≤ 0 by grind) hs
      rw [Rat.mul_zero] at hh
      unfold moved
      grind

theorem dot_preserved {xs : List V} {w g : Vec V} (b : Vec V)
    (h : dot g w xs = 0) : dot g (moved xs b w) xs = dot g b xs := by
  unfold moved
  rw [dot_sub,dot_scale,h,Rat.mul_zero]
  grind

end DirectedOP.Linear

namespace DirectedOP.Compress
open Linear Row

variable {V : Type}
def blank : Row V := ⟨[],0,0,[]⟩

def get (R : List (Row V)) (i : Nat) := R[i]?.getD blank
def keys (R : List (Row V)) := List.range R.length
def weights (R : List (Row V)) (i : Nat) := (get R i).weight

theorem get_map (R : List (Row V)) : ((keys R).map (get R)) = R := by
  apply List.ext_getElem
  · simp [keys]
  · intro i _ hi
    simp [keys,get,hi]

theorem get_mem {R : List (Row V)} {i : Nat} (h : i ∈ keys R) : get R i ∈ R := by
  have h' : get R i ∈ (keys R).map (get R) := List.mem_map_of_mem h
  rwa [get_map] at h'

def rebuild (R : List (Row V)) (w : Vec Nat) :=
  (keys R).map fun i => weightAs (get R i) (w i)

theorem rebuild_dot (R : List (Row V)) (w : Vec Nat) (g : Row V → Rat)
    (hx : ∀ r z, g (r.weightAs z) = g r) :
    total (fun r => r.weight*g r) (rebuild R w) =
      dot (fun i => g (get R i)) w (keys R) := by
  rw [rebuild,total.map,dot_comm]
  apply total.congr
  intro i _
  rw [hx]
  rfl

theorem original_dot (R : List (Row V)) (g : Row V → Rat) :
    total (fun r => r.weight*g r) R =
      dot (fun i => g (get R i)) (weights R) (keys R) := by
  have h := total.map (fun r => r.weight * g r) (get R) (keys R)
  rw [get_map] at h
  rw [dot_comm]
  exact h

theorem preserve_feature (R : List (Row V)) (w : Vec Nat) (g : Row V → Rat)
    (hx : ∀ r z, g (r.weightAs z) = g r)
    (he : dot (fun i => g (get R i)) w (keys R) = 0) :
    total (fun r => r.weight*g r) (rebuild R (moved (keys R) (weights R) w)) =
      total (fun r => r.weight*g r) R := by
  rw [rebuild_dot R _ g hx,original_dot R g,dot_preserved _ he]



variable [DecidableEq V] {J : Instance V} {a b : V} {H : Rat} {R : List (Row V)}

def features (J : Instance V) (R : List (Row V)) : List (Vec Nat) :=
  (fun _ => 1) :: (fun i => (get R i).extra) ::
    J.vertices.map (fun v i => bit (get R i).path v)

def shift (J : Instance V) (R : List (Row V)) :=
  let w := kernel (keys R) (features J R)
  rebuild R (moved (keys R) (weights R) w)

theorem shift_same {w : Vec Nat} (hw : Solves (keys R) (features J R) w) :
    Same (rebuild R (moved (keys R) (weights R) w)) R := by
  have hm := preserve_feature R w (fun _ => 1) (fun _ _ => rfl) (hw.2 _ (.head _))
  simp only [Rat.mul_one] at hm
  refine ⟨hm, preserve_feature R w extra (fun _ _ => rfl) (hw.2 _ (.tail _ (.head _))),?_⟩
  intro v
  apply preserve_feature R w (fun r => bit r.path v) (fun _ _ => rfl)
  exact hw.2 _ (.tail _ (.tail _ (List.mem_map.mpr ⟨v,J.complete v,rfl⟩)))

theorem shift_spec (hr : Row.Proper J a b H R) (hl : J.vertices.length+2 < R.length) :
    Row.Proper J a b H (shift J R) ∧ Same (shift J R) R ∧
    (shift J R).length = R.length ∧ ∃ r ∈ shift J R, r.weight = 0 := by
  let w := kernel (keys R) (features J R)
  have hw : Solves (keys R) (features J R) w :=
    kernel_spec _ _ List.nodup_range (by simp [keys,features,hl])
  have hb : ∀ i ∈ keys R, 0 ≤ weights R i :=
    fun i h => (hr _ (get_mem h)).1
  obtain ⟨_,⟨i,hi,he⟩,hnew⟩ := step_spec hb hw.1
  refine ⟨?_,shift_same hw,?_,?_⟩
  · intro s hs
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hs
    exact sound_reweight (hr _ (get_mem hj)) (hnew j hj)
  · simp [shift,rebuild,keys]
  · exact ⟨_,List.mem_map.mpr ⟨i,hi,rfl⟩,he⟩

end DirectedOP.Compress
