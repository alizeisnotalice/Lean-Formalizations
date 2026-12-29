module
public import R532.ActualCFJLZProjectionBoxes

@[expose] public section
noncomputable section
namespace R532.CFJLZSelection
open Set Finset Filter MeasureTheory
open scoped Classical BigOperators ENNReal NNReal Topology

abbrev ProjectionLabel := GridIndex×ℤ

def projectionLabel (v S r:ℝ)(z:Plane):ProjectionLabel :=
  (gridKey (0,0) (S^2*r) z,axisKey 0 (S*r) (z.1+v*z.2))

theorem axisKey_shift_int {w:ℝ}(hw:0<w)(x:ℝ)(n:ℤ):
    axisKey 0 w (x+(n:ℝ)*w)=axisKey 0 w x+n:=by
  unfold axisKey
  rw [sub_zero,sub_zero,add_div,mul_div_cancel_right₀ _ hw.ne',Int.floor_add_intCast]

theorem axisKey_dist_int {w:ℝ}(hw:0<w)(x y:ℝ)(m:ℕ)
    (h:|x-y| ≤ (m:ℝ)*w):
    axisKey 0 w x∈Set.Icc (axisKey 0 w y-(m:ℤ)) (axisKey 0 w y+(m:ℤ)) :=by
  have hh:=abs_le.mp h
  have h₁:y+(-(m:ℝ))*w ≤ x:=by nlinarith only [hh.1]
  have h₂:x ≤ y+(m:ℝ)*w:=by nlinarith only [hh.2]
  have hL:=axisKey_mono 0 hw h₁
  have hR:=axisKey_mono 0 hw h₂
  have hLL:=axisKey_shift_int hw y (-(m:ℤ))
  have hRR:=axisKey_shift_int hw y (m:ℤ)
  push_cast at hLL hRR
  rw [hLL] at hL
  rw [hRR] at hR
  exact ⟨by simpa [sub_eq_add_neg] using hL,hR⟩

theorem integer_shear_label_range {w:ℝ}(hw:0<w)(x:ℝ)(n:ℤ)(h:|x-(n:ℝ)*w| ≤ 2*w):
    n∈Set.Icc (axisKey 0 w x-2) (axisKey 0 w x+2) :=by
  have h': x/w-2 ≤ (n:ℝ) ∧ (n:ℝ) ≤ x/w+2:=by
    have hh:=abs_le.mp h
    constructor
    · rw [sub_le_iff_le_add,div_le_iff₀ hw]
      nlinarith only [hh.2]
    · have H:(n:ℝ)*w≤x+2*w:=by linarith only [hh.1]
      have H':(n:ℝ)≤(x+2*w)/w:=(le_div_iff₀ hw).mpr H
      rw [add_div,mul_div_cancel_right₀ _ hw.ne'] at H'
      exact H'
  constructor
  · have H: (axisKey 0 w x:ℝ) ≤ x/w:=by unfold axisKey;simpa using Int.floor_le (x/w)
    exact_mod_cast (show (axisKey 0 w x:ℝ)-2 ≤ n by linarith only [H,h'.1])
  · have H:(n:ℤ) ≤ ⌊x/w+2⌋:=Int.le_floor.mpr h'.2
    rw [show (2:ℝ)=((2:ℕ):ℝ) by norm_num,Int.floor_add_natCast] at H
    simpa [axisKey] using H

def projectionLabelNeighborhood (v S r:ℝ)(w:Plane)(m:ℕ):Finset ProjectionLabel :=
  (Finset.Icc (axisKey 0 (S^2*r) w.1-(m:ℤ)) (axisKey 0 (S^2*r) w.1+(m:ℤ)) ×ˢ
   Finset.Icc (axisKey 0 (S^2*r) w.2-(m:ℤ)) (axisKey 0 (S^2*r) w.2+(m:ℤ))) ×ˢ
   Finset.Icc (axisKey 0 (S*r) (w.1+v*w.2)-2) (axisKey 0 (S*r) (w.1+v*w.2)+2)

theorem projectionLabelNeighborhood_card (v S r:ℝ)(w:Plane)(m:ℕ):
    (projectionLabelNeighborhood v S r w m).card=(2*m+1)^2*5 :=by
  unfold projectionLabelNeighborhood
  simp only [Finset.card_product,Int.card_Icc]
  have H (j:ℤ):(j+(m:ℤ)+1-(j-(m:ℤ))).toNat=2*m+1:=by omega
  have H' (j:ℤ):(j+2+1-(j-2)).toNat=5:=by omega
  rw [H,H,H']
  ring

theorem projectionLabelNeighborhood_mem (v:ℝ){S r V:ℝ}(hS:1 ≤ S)(hr:0<r)(hV:|v| ≤ V)
    (m:ℕ)(hm:1+V ≤ m)(z w:Plane)(hw:w∈projectionBox v S r z):
    projectionLabel v S r z∈projectionLabelNeighborhood v S r w m :=by
  have h0:0<S:=by linarith
  have hW:0<S^2*r:=mul_pos (sq_pos_of_pos h0) hr
  have hW':0<S*r:=mul_pos h0 hr
  have hV0:0 ≤ V:=(abs_nonneg _).trans hV
  have H:=projectionBox_coordinate_bound v hS hr.le hV z w hw
  rw [abs_sub_comm w.1 z.1,abs_sub_comm w.2 z.2] at H
  have h1:|z.1-w.1| ≤ (m:ℝ)*(S^2*r):=H.1.trans (mul_le_mul_of_nonneg_right hm hW.le)
  have h2:|z.2-w.2| ≤ (m:ℝ)*(S^2*r):=H.2.trans (by
    have Hm:1 ≤ (m:ℝ):=by linarith
    simpa using mul_le_mul_of_nonneg_right Hm hW.le)
  have hs:=projectionBox_shear_strip v h0 hr z w hw
  have hs':|w.1+v*w.2-(axisKey 0 (S*r) (z.1+v*z.2):ℝ)*(S*r)| ≤ 2*(S*r):=by simpa [mul_assoc] using hs
  unfold projectionLabel projectionLabelNeighborhood gridKey
  exact Finset.mem_product.mpr ⟨Finset.mem_product.mpr
    ⟨Finset.mem_Icc.mpr (axisKey_dist_int hW _ _ m h1),Finset.mem_Icc.mpr (axisKey_dist_int hW _ _ m h2)⟩,
    Finset.mem_Icc.mpr (integer_shear_label_range hW' _ _ hs')⟩

/-- Fixed frequency pair, one real witnessed box per label. The pointwise
overlap is bounded by an explicit integer constant, independently of S,r. -/
theorem projectionBoxes_overlap_card (v:ℝ){S r V:ℝ}(hS:1 ≤ S)(hr:0<r)(hV:|v| ≤ V)
    (m:ℕ)(hm:1+V ≤ m)(L:Finset ProjectionLabel)(z:ProjectionLabel → Plane)
    (hz:∀l∈L,projectionLabel v S r (z l)=l)(w:Plane):
    ((L.filter (fun l=>w∈projectionBox v S r (z l))).card:ℝ) ≤ (2*(m:ℝ)+1)^2*5 :=by
  have hSub:L.filter (fun l=>w∈projectionBox v S r (z l))⊆projectionLabelNeighborhood v S r w m:=by
    intro l hl
    have H:=Finset.mem_filter.mp hl
    have hh:=projectionLabelNeighborhood_mem v hS hr hV m hm (z l) w H.2
    rwa [hz l H.1] at hh
  have H:=Finset.card_le_card hSub
  rw [projectionLabelNeighborhood_card] at H
  exact_mod_cast H

theorem projectionBoxes_mass_sum (ν:Measure Plane)[IsFiniteMeasure ν]
    (v:ℝ){S r V:ℝ}(hS:1 ≤ S)(hr:0<r)(hV:|v| ≤ V)
    (m:ℕ)(hm:1+V ≤ m)(L:Finset ProjectionLabel)(z:ProjectionLabel → Plane)
    (hz:∀l∈L,projectionLabel v S r (z l)=l):
    ∑l∈L,ν.real (projectionBox v S r (z l)) ≤ ((2*(m:ℝ)+1)^2*5)*ν.real univ :=by
  let f:=fun l:ProjectionLabel=>(projectionBox v S r (z l)).indicator (fun _=>1:Plane → ℝ)
  have hf:∀l∈L,Integrable (f l) ν:=
    fun l _=>(integrable_const (1:ℝ)).indicator (projectionBox_measurable v S r (z l))
  calc
    _=∑l∈L,∫w,f l w∂ν:=by
      apply Finset.sum_congr rfl
      intro l hl
      rw [integral_indicator (projectionBox_measurable _ _ _ _),setIntegral_const]
      simp [f,Measure.real]
    _=∫w,∑l∈L,f l w∂ν:=by rw [integral_finsetSum _ hf]
    _ ≤ ∫_ :Plane,((2*(m:ℝ)+1)^2*5)∂ν:=by
      apply integral_mono_of_nonneg
      · exact ae_of_all _ (fun w=>Finset.sum_nonneg (fun l _=>indicator_nonneg (fun _ _=>zero_le_one) _))
      · exact integrable_const _
      · exact ae_of_all _ (fun w=>by
          have hEq:∑l∈L,f l w=((L.filter (fun l=>w∈projectionBox v S r (z l))).card:ℝ):=by
            simp [f,Set.indicator,Finset.sum_filter]
          change ∑l∈L,f l w≤_
          rw [hEq]
          exact projectionBoxes_overlap_card v hS hr hV m hm L z hz w)
    _=_:=by simp [Measure.real,mul_comm]

end R532.CFJLZSelection
