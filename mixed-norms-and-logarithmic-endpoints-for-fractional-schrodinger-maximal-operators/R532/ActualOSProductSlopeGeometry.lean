module
public import R532.ActualOSProductAxisNC
@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset Metric
open scoped Classical ENNReal NNReal Topology BigOperators Pointwise
noncomputable section
set_option maxHeartbeats 5000000

theorem osSlopeRatio_phys {δ:ℝ}(hδ:0 < δ)(u v w:ℕ):
    osSlopeRatio u v w=(δ*(w:ℝ)-δ*(u:ℝ))/(δ*(v:ℝ)-δ*(w:ℝ)):=by
  rw [←mul_sub,←mul_sub,mul_div_mul_left _ _ hδ.ne']
  rfl

theorem osSlopeFactor_phys {δ:ℝ}(hδ:0 < δ)(u v w:ℕ):
    osSlopeFactor u v w=(δ*(v:ℝ)-δ*(u:ℝ))/(δ*(v:ℝ)-δ*(w:ℝ)):=by
  rw [←mul_sub,←mul_sub,mul_div_mul_left _ _ hδ.ne']
  rfl

theorem osProduct_dir_abs {δ:ℝ}(hδ:0 < δ)(u v:ℕ)(hu:δ*(u:ℝ) ≤ 1)(hv:δ*(v:ℝ) ≤ 1):
    |δ*(u:ℝ)-δ*(v:ℝ)| ≤ 1:=by
  have hU:0 ≤ δ*(u:ℝ):=by positivity
  have hV:0 ≤ δ*(v:ℝ):=by positivity
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem osProduct_slope_bounds {δ L d:ℝ}(hδ:0 < δ)(hL:1 ≤ L)(hd:0 < d)(hdL:1/L ≤ d)
    (u v w:ℕ)(hu:δ*(u:ℝ) ≤ 1)(hv:δ*(v:ℝ) ≤ 1)(hw:δ*(w:ℝ) ≤ 1)
    (huw:d ≤ |δ*(u:ℝ)-δ*(w:ℝ)|)(hvw:d ≤ |δ*(v:ℝ)-δ*(w:ℝ)|):
    v≠w∧osSlopeRatio u v w≠0∧|osSlopeRatio u v w| ≤ L∧
      |(osSlopeRatio u v w)⁻¹| ≤ L∧|osSlopeFactor u v w| ≤ L:=by
  have hVW:δ*(v:ℝ)-δ*(w:ℝ)≠0:=abs_pos.mp (hd.trans_le hvw)
  have hWU:δ*(w:ℝ)-δ*(u:ℝ)≠0:=abs_pos.mp (hd.trans_le (by simpa only [abs_sub_comm] using huw))
  have hvw':v≠w:=by intro he;subst w;simp at hVW
  have hL0:0 < L:=by linarith
  have hWu: d ≤ |δ*(w:ℝ)-δ*(u:ℝ)|:=by rwa [abs_sub_comm]
  have H : 1 ≤ d*L:=by have H':=(div_le_iff₀ hL0).1 hdL;linarith
  refine ⟨hvw',?_,?_,?_,?_⟩
  · rw [osSlopeRatio_phys hδ]
    exact div_ne_zero hWU hVW
  · rw [osSlopeRatio_phys hδ,abs_div]
    apply (div_le_iff₀ (abs_pos.mpr hVW)).2
    exact (osProduct_dir_abs hδ w u hw hu).trans (H.trans (by nlinarith only [mul_le_mul_of_nonneg_right hvw hL0.le]))
  · rw [osSlopeRatio_phys hδ,inv_div,abs_div]
    apply (div_le_iff₀ (abs_pos.mpr hWU)).2
    exact (osProduct_dir_abs hδ v w hv hw).trans (H.trans (by nlinarith only [mul_le_mul_of_nonneg_right hWu hL0.le]))
  · rw [osSlopeFactor_phys hδ,abs_div]
    apply (div_le_iff₀ (abs_pos.mpr hVW)).2
    exact (osProduct_dir_abs hδ v u hv hu).trans (H.trans (by nlinarith only [mul_le_mul_of_nonneg_right hvw hL0.le]))

def osProductNormSlope (u v w₀ w:ℕ):ℝ:= -osSlopeRatio u v w/osSlopeRatio u v w₀

theorem osProduct_slope_inverseLip {δ L d:ℝ}(hδ:0 < δ)(hL:1 ≤ L)(hd:0 < d)(hdL:1/L ≤ d)
    (u v w₀ w w':ℕ)(hu:δ*(u:ℝ) ≤ 1)(hv:δ*(v:ℝ) ≤ 1)(hw:δ*(w:ℝ) ≤ 1)(hw':δ*(w':ℝ) ≤ 1)
    (hUV:d ≤ |δ*(u:ℝ)-δ*(v:ℝ)|)(hVw:v≠w)(hVw':v≠w')
    (hRef:osSlopeRatio u v w₀≠0)(hRefL:|osSlopeRatio u v w₀| ≤ L):
    |δ*(w:ℝ)-δ*(w':ℝ)| ≤ L^2*|osProductNormSlope u v w₀ w-osProductNormSlope u v w₀ w'|:=by
  let a:ℝ:=δ*(u:ℝ)
  let b:ℝ:=δ*(v:ℝ)
  let x:ℝ:=δ*(w:ℝ)
  let y:ℝ:=δ*(w':ℝ)
  have hBx:b-x≠0:=by
    dsimp[b,x]
    rw [←mul_sub]
    exact mul_ne_zero hδ.ne' (sub_ne_zero.mpr (by exact_mod_cast hVw))
  have hBy:b-y≠0:=by
    dsimp[b,y]
    rw [←mul_sub]
    exact mul_ne_zero hδ.ne' (sub_ne_zero.mpr (by exact_mod_cast hVw'))
  have HE:osSlopeRatio u v w-osSlopeRatio u v w'= (b-a)*(x-y)/((b-x)*(b-y)):=by
    rw [osSlopeRatio_phys hδ,osSlopeRatio_phys hδ]
    change (x-a)/(b-x)-(y-a)/(b-y)=_
    field_simp
    ring
  have H0:|b-a| * |x-y| ≤ |osSlopeRatio u v w-osSlopeRatio u v w'|:=by
    rw [HE,abs_div,abs_mul]
    apply le_of_mul_le_mul_right _ (abs_pos.mpr (mul_ne_zero hBx hBy))
    rw [div_mul_cancel₀ _ (abs_ne_zero.mpr (mul_ne_zero hBx hBy))]
    have H: |(b-x)*(b-y)| ≤ 1:=by
      rw [abs_mul]
      exact (mul_le_mul (osProduct_dir_abs hδ v w hv hw) (osProduct_dir_abs hδ v w' hv hw') (abs_nonneg _) (by norm_num)).trans_eq (one_mul _)
    exact (mul_le_mul_of_nonneg_left H (by positivity)).trans_eq (mul_one _)
  have hba:d ≤ |b-a|:=by dsimp[b,a];rwa [abs_sub_comm]
  have hxy:|x-y| ≤ L*|osSlopeRatio u v w-osSlopeRatio u v w'|:=by
    have H: (1/L)*|x-y| ≤ |osSlopeRatio u v w-osSlopeRatio u v w'|:=
      (mul_le_mul_of_nonneg_right (hdL.trans hba) (abs_nonneg _)).trans H0
    have hL0:0 < L:=by linarith
    rw [show (1/L)*|x-y|=|x-y| / L by ring] at H
    exact (div_le_iff₀ hL0).1 H |>.trans_eq (mul_comm _ _)
  have Hnorm:osSlopeRatio u v w-osSlopeRatio u v w'=
      -(osSlopeRatio u v w₀)*(osProductNormSlope u v w₀ w-osProductNormSlope u v w₀ w'):=by
    unfold osProductNormSlope
    field_simp
    ring
  rw [Hnorm,abs_mul,abs_neg] at hxy
  calc
    _ ≤ _:=hxy
    _ ≤ L*(L*|osProductNormSlope u v w₀ w-osProductNormSlope u v w₀ w'|):=by gcongr
    _=_:=by ring

end
end R532
