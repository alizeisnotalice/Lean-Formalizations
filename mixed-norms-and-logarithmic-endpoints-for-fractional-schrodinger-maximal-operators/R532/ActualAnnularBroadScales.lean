module
public import R532.ActualAnnularBroadConversion
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section
namespace R532
open Set MeasureTheory Filter
open scoped BigOperators NNReal Topology
noncomputable section

theorem annularWidth_antitone : Antitone annularFreqWidth:=by
  intro j k hj
  unfold annularFreqWidth
  apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
  exact pow_le_pow_right₀ (by norm_num) hj

theorem annularWidth_exists (s:ℝ)(hs:0<s)(h4:s≤4):
    ∃j:ℕ,s≤annularFreqWidth j ∧ annularFreqWidth j<2*s:=by
  obtain ⟨j,hj,hj'⟩:=exists_nat_pow_near
    (show 1≤4/s by apply (le_div_iff₀ hs).mpr;linarith) (show 1<(2:ℝ) by norm_num)
  refine ⟨j,?_,?_⟩
  · unfold annularFreqWidth
    apply (le_div_iff₀ (by positivity)).mpr
    have H: (2:ℝ)^j*s≤4:=(le_div_iff₀ hs).mp hj
    linarith
  · unfold annularFreqWidth
    apply (div_lt_iff₀ (by positivity)).mpr
    have H:= (div_lt_iff₀ hs).mp hj'
    rw[pow_succ] at H
    linarith

theorem annular_widths_for_test (K r b:ℝ)(hK:2≤K)(hb:0<b)(hb1:b<1)
    (hr:K⁻¹≤r)(hr':r≤K^(-b))(hKlarge:2*K^(-b)≤K^(-b/2)):
    ∃j n:ℕ,r≤annularFreqWidth j∧annularFreqWidth j<2*r∧
      annularFreqWidth (j+n)<2*K^(-100:ℝ)∧
      ∀l≤n,K^(-100:ℝ)≤annularFreqWidth (j+l)∧annularFreqWidth (j+l)≤K^(-b/2):=by
  have hK0:0<K:=by linarith
  have hK1:1≤K:=by linarith
  have hr0:0<r:=(inv_pos.mpr hK0).trans_le hr
  have hr4:r≤4:=hr'.trans ((Real.rpow_le_one_of_one_le_of_nonpos hK1 (by linarith)).trans (by norm_num))
  obtain ⟨j,hj,hj'⟩:=annularWidth_exists r hr0 hr4
  have hs:0<K^(-100:ℝ):=Real.rpow_pos_of_pos hK0 _
  obtain ⟨t,ht,ht'⟩:=annularWidth_exists (K^(-100:ℝ)) hs
    ((Real.rpow_le_one_of_one_le_of_nonpos hK1 (by norm_num : (-100:ℝ)≤0)).trans (by norm_num))
  have hsep:2*K^(-100:ℝ)<K⁻¹:=by
    have H:K^(-100:ℝ)≤K^(-3:ℝ):=Real.rpow_le_rpow_of_exponent_le hK1 (by norm_num)
    have H':2*K^(-3:ℝ)<K⁻¹:=by
      rw[Real.rpow_neg hK0.le]
      norm_num only [Real.rpow_ofNat]
      rw[←one_div K,←div_eq_mul_inv]
      have h3:0<K^3:=by positivity
      apply (div_lt_div_iff₀ h3 hK0).mpr
      nlinarith [mul_nonneg (show 0≤K by linarith) (show 0≤K^2-2 by nlinarith [sq_nonneg (K-2)])]
    linarith
  have hlt:annularFreqWidth t<annularFreqWidth j:=(ht'.trans hsep).trans_le (hr.trans hj)
  have hjt:j≤t:=by
    by_contra! H
    exact (not_le_of_gt hlt) (annularWidth_antitone H.le)
  refine ⟨j,t-j,hj,hj',?_,?_⟩
  · rwa[show j+(t-j)=t by omega]
  · intro l hl
    exact ⟨ht.trans (annularWidth_antitone (show j+l≤t by omega)),(annularWidth_antitone (show j≤j+l by omega)).trans
      (hj'.le.trans ((mul_le_mul_of_nonneg_left hr' (by norm_num)).trans hKlarge))⟩

end
end R532
