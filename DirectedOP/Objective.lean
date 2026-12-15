import DirectedOP.Projection

namespace DirectedOP
open Scale

variable {V : Type} (J : Instance V) (b : V) (H : Rat)

def eligibleList := J.vertices.filter fun v => decide (J.d v b ≤ H)
def topPrize := peak J (eligibleList J b H)
def mask (v : V) := if J.d v b ≤ H then J.w v else 0

theorem top_nonneg : 0 ≤ topPrize J b H := peak_nonneg _ _

theorem mask_bounds (v : V) :
    0 ≤ mask J b H v ∧ mask J b H v ≤ J.w v ∧ mask J b H v ≤ topPrize J b H := by
  have h := J.positive v
  unfold mask
  split
  · rename_i hv
    exact ⟨h,Rat.le_refl,le_peak J (xs:=eligibleList J b H)
      (List.mem_filter.mpr ⟨J.complete v,decide_eq_true hv⟩)⟩
  · exact ⟨Rat.le_refl,h,top_nonneg J b H⟩

def ascent (v : V) :=
  if topPrize J b H = 0 then 0
  else ((-(count J : Rat)) / topPrize J b H) * mask J b H v

theorem ascent_bounds (v : V) :
    -(count J : Rat) ≤ ascent J b H v ∧ ascent J b H v ≤ (count J : Rat) := by
  let t : Rat := count J
  let M := topPrize J b H
  have ht : 0 ≤ t := Rat.natCast_nonneg
  have hm : 0 ≤ M := top_nonneg J b H
  obtain ⟨h0,_,hu⟩ := mask_bounds J b H v
  change 0 ≤ mask J b H v at h0
  change mask J b H v ≤ M at hu
  unfold ascent
  change -t ≤ (if M = 0 then 0 else -t/M * mask J b H v) ∧
    (if M = 0 then 0 else -t/M * mask J b H v) ≤ t
  split
  · grind
  · rename_i hn
    have hp : 0 < M := by grind
    have he : -t/M * M = -t := Rat.div_mul_cancel hn
    have heq : -t/M * mask J b H v * M = -(t * mask J b H v) := by
      rw [Rat.mul_comm (-t/M),Rat.mul_assoc,he,Rat.mul_neg,Rat.mul_comm]
    have hlo := Rat.mul_le_mul_of_nonneg_left hu ht
    have hhi := Rat.mul_nonneg ht h0
    have htm := Rat.mul_nonneg ht hm
    constructor <;> apply Rat.le_of_mul_le_mul_right _ hp
    · rw [Rat.neg_mul,heq]; grind
    · rw [heq]; grind

def merit (y : Vec V) := dot J.w (demand J y) J.vertices

theorem merit_nonneg (a : V) {y : Vec V} (hy : Box 1 y) : 0 ≤ merit J y :=
  total.nonneg (fun v _ => Rat.mul_nonneg (J.positive v) (demand_bounds J a hy v).1)

theorem objective_loss (a : V) {y : Vec V} (hy : Box 1 y) :
    100 * dot (mask J b H) y J.vertices ≤ 100 * merit J y + 2 * topPrize J b H := by
  let M := topPrize J b H
  have hm : dot (mask J b H) y J.vertices ≤
      total (fun v => J.w v * demand J y v + M * margin J) J.vertices := by
    apply total.mono
    intro v _
    obtain ⟨h0,hw,hM⟩ := mask_bounds J b H v
    obtain ⟨hd,_,hdy⟩ := demand_bounds J a hy v
    have h1 := Rat.mul_le_mul_of_nonneg_left hdy h0
    rw [Rat.mul_add] at h1
    have h2 := Rat.mul_le_mul_of_nonneg_right hw hd
    have h3 := Rat.mul_le_mul_of_nonneg_right hM (margin_nonneg J a)
    change _ ≤ M * margin J at h3
    grind
  rw [total.add,total.constant] at hm
  have hq : 100 * ((n J : Rat) * (M * margin J)) = 2*M := by
    have he : 100 * ((n J : Rat) * (M * margin J)) =
        (100 * (n J : Rat) * margin J) * M := by grind
    rw [he, margin_loss J a]
  change dot (mask J b H) y J.vertices ≤ merit J y + (n J : Rat) * (M * margin J) at hm
  change _ ≤ _ + 2*M
  grind

variable [DecidableEq V]

theorem mask_score {o : List V} (h : Eligible J b H o) :
    dot (mask J b H) (bit o) J.vertices = value J o := by
  rw [value_dot,dot,dot]
  apply total.congr
  intro v _
  by_cases hv : v ∈ o
  · rw [mask,if_pos (h v hv)]
  · simp [bit,hv]

theorem zero_top {o : List V} (h : Eligible J b H o) (hz : topPrize J b H = 0) :
    value J o = 0 := by
  rw [← mask_score J b H h,dot]
  apply Eq.trans _ (total.zero J.vertices)
  apply total.congr
  intro v _
  obtain ⟨h0,_,hm⟩ := mask_bounds J b H v
  have h' : mask J b H v = 0 := by grind
  rw [h',Rat.zero_mul]

def Enough (y : Vec V) (o : List V) :=
  100 * value J o ≤ 100 * merit J y + 3 * topPrize J b H

theorem ascent_gap (a : V) {y : Vec V} (hy : Box 1 y) {o : List V}
    (ho : Eligible J b H o) (hlow : ¬ Enough J b H y o) :
    1 ≤ gap J.vertices (ascent J b H) y (bit o) := by
  let M := topPrize J b H
  let t : Rat := count J
  let p := mask J b H
  let d := value J o - dot p y J.vertices
  have hm : 0 ≤ M := top_nonneg J b H
  have hl : 100 * dot p y J.vertices ≤ 100 * merit J y + 2*M := objective_loss J b H a hy
  change ¬100 * value J o ≤ 100 * merit J y + 3*M at hlow
  have hn : M ≠ 0 := by
    intro he
    have hz := zero_top J b H ho he
    have := merit_nonneg J a hy
    grind
  have hp : 0 < M := by grind
  have hd : M < 100 * d := by unfold d; grind
  have ht : 100 ≤ t := count_hundred J a
  have hc := Rat.mul_le_mul_of_nonneg_right ht (show 0 ≤ d by grind)
  have hu : M ≤ t * d := by grind
  have hvec : ascent J b H = fun v => -t/M * p v := by
    funext v
    exact if_neg hn
  unfold gap
  rw [hvec,dot_comm,dot_scale,dot_comm _ p,dot_sub,mask_score J b H ho]
  apply Rat.le_of_mul_le_mul_right _ hp
  rw [Rat.one_mul]
  have he : (-t/M) * (dot p y J.vertices - value J o) * M = t * d := by
    rw [Rat.mul_comm (-t/M), Rat.mul_assoc, Rat.div_mul_cancel hn]
    unfold d
    grind
  rwa [he]

end DirectedOP
