module
public import R532.ShortInteriorBesselCorrection

@[expose] public section
namespace R532
open MeasureTheory Set Filter
open scoped Classical ENNReal Topology ContDiff
noncomputable section
set_option maxHeartbeats 4000000

def shortInteriorHighFactor (δ γ A u:ℝ):ℝ:=u^(-δ)*(shortInteriorLog (A*u)/shortInteriorLog A)^(-γ)

def shortInteriorHighSlope (δ γ A u:ℝ):ℝ:= -δ-γ*shortInteriorLogSlope (A*u)

theorem shortInteriorHighFactor_pos {A u:ℝ}(hu:0<u)(δ γ:ℝ):0<shortInteriorHighFactor δ γ A u:=by
  unfold shortInteriorHighFactor
  positivity [shortInteriorLog_pos (A*u),shortInteriorLog_pos A]

theorem shortInteriorHighFactor_smooth (δ γ A:ℝ):ContDiffOn ℝ ∞ (shortInteriorHighFactor δ γ A) (Ioi 0):=by
  have hL:ContDiff ℝ ∞ (fun u=>shortInteriorLog (A*u)/shortInteriorLog A):=
    (shortInteriorLog_smooth.comp (contDiff_const.mul contDiff_id)).div_const _
  unfold shortInteriorHighFactor
  exact (contDiffOn_fun_id.rpow_const_of_ne (fun u hu=>(show 0<u from hu).ne')).mul
    ((hL.rpow_const_of_ne (fun u=>ne_of_gt (div_pos (shortInteriorLog_pos _) (shortInteriorLog_pos _)))).contDiffOn)

theorem shortInteriorHighFactor_deriv {A u:ℝ}(hu:0<u)(δ γ:ℝ):
    u*deriv (shortInteriorHighFactor δ γ A) u=shortInteriorHighFactor δ γ A u*shortInteriorHighSlope δ γ A u:=by
  let L:=shortInteriorLog
  let V:=fun y=>L (A*y)/L A
  have hv:0<V u:=div_pos (shortInteriorLog_pos _) (shortInteriorLog_pos _)
  have hL:0<L A:=shortInteriorLog_pos A
  have hU:=((hasDerivAt_id u).rpow_const (p:= -δ) (Or.inl hu.ne'))
  have hV:HasDerivAt V (deriv L (A*u)*A/L A) u:=by
    have H:=((shortInteriorLog_smooth.differentiable (by simp) (A*u)).hasDerivAt.comp u ((hasDerivAt_id u).const_mul A)).div_const (L A)
    convert H using 1
    · rfl
    · simp only [mul_one];rfl
  have H:deriv (shortInteriorHighFactor δ γ A) u=
      (-δ)*u^(-δ-1)*(V u)^(-γ)+(u^(-δ))*((-γ)*(V u)^(-γ-1)*(deriv L (A*u)*A/L A)):=by
    have HH:=(hU.mul (hV.rpow_const (p:= -γ) (Or.inl hv.ne'))).deriv
    change deriv (fun y=>y^(-δ)*(V y)^(-γ)) u=_ at HH
    change deriv (fun y=>y^(-δ)*(V y)^(-γ)) u=_
    rw [HH]
    simp only [id_eq,one_mul]
    ring
  rw [H,show -δ-1=(-δ)+(-1) by ring,show -γ-1=(-γ)+(-1) by ring,Real.rpow_add hu,Real.rpow_add hv,Real.rpow_neg_one,Real.rpow_neg_one]
  unfold shortInteriorHighFactor shortInteriorHighSlope shortInteriorLogSlope
  change _=u^(-δ)*(V u)^(-γ)*(-δ-γ*(A*u*deriv L (A*u)/L (A*u)))
  have hLA:0<L (A*u):=shortInteriorLog_pos _
  unfold V
  field_simp [hu.ne',hL.ne',hLA.ne']
  <;> ring

theorem shortInteriorHighSlope_deriv (δ γ A u:ℝ):
    deriv (shortInteriorHighSlope δ γ A) u= -γ*deriv shortInteriorLogSlope (A*u)*A:=by
  unfold shortInteriorHighSlope
  have H:=(((shortInteriorLogSlope_smooth.differentiable (by simp) (A*u)).hasDerivAt.comp u
    ((hasDerivAt_id u).const_mul A)).const_mul γ).const_sub (-δ)
  change HasDerivAt (fun y=> -δ-γ*shortInteriorLogSlope (A*y)) _ u at H
  rw [H.deriv]
  ring

theorem shortInteriorHighSlope_bound {A u:ℝ}(hA:0<A)(hu:0<u)(δ γ:ℝ):
    |shortInteriorHighSlope δ γ A u|≤|δ|+|γ| ∧
      u*|deriv (shortInteriorHighSlope δ γ A) u|≤5*|γ| *shortInteriorLogSlope (A*u):=by
  have h:=shortInteriorLogSlope_bounds (mul_pos hA hu)
  have h1:=shortInteriorLogSlope_le_one (mul_pos hA hu)
  have hD:=shortInteriorLogSlope_deriv_bound (mul_pos hA hu)
  constructor
  · unfold shortInteriorHighSlope
    refine (abs_sub _ _).trans ?_
    rw [abs_neg,abs_mul,abs_of_pos h.1]
    exact add_le_add le_rfl (mul_le_of_le_one_right (abs_nonneg _) h1)
  · rw [shortInteriorHighSlope_deriv,abs_mul,abs_mul,abs_neg,abs_of_pos hA]
    calc
      _=|γ| *(A*u*|deriv shortInteriorLogSlope (A*u)|):=by ring
      _≤|γ| *(5*shortInteriorLogSlope (A*u)):=mul_le_mul_of_nonneg_left hD (abs_nonneg _)
      _=_:=by ring

theorem shortInteriorHighFactor_deriv2 {A u:ℝ}(hu:0<u)(δ γ:ℝ):
    u^2*deriv (deriv (shortInteriorHighFactor δ γ A)) u=
      shortInteriorHighFactor δ γ A u*((shortInteriorHighSlope δ γ A u)^2-shortInteriorHighSlope δ γ A u+
        u*deriv (shortInteriorHighSlope δ γ A) u):=by
  let f:=shortInteriorHighFactor δ γ A
  let L:=shortInteriorHighSlope δ γ A
  have H:∀ᶠ y in 𝓝 u,deriv f y=f y*L y/y:=(eventually_gt_nhds hu).mono (fun y hy=>by
    apply (eq_div_iff hy.ne').2
    rw [mul_comm]
    exact shortInteriorHighFactor_deriv hy δ γ)
  have hD:HasDerivAt f (deriv f u) u:=((((shortInteriorHighFactor_smooth δ γ A).differentiableOn (by simp)) u hu).differentiableAt (isOpen_Ioi.mem_nhds hu)).hasDerivAt
  have hLD:HasDerivAt L (deriv L u) u:=by
    have hC:ContDiff ℝ ∞ L:=contDiff_const.sub (contDiff_const.mul (shortInteriorLogSlope_smooth.comp (contDiff_const.mul contDiff_id)))
    exact (hC.differentiable (by simp) u).hasDerivAt
  have H':HasDerivAt (fun y=>f y*L y/y) (((deriv f u*L u+f u*deriv L u)*u-f u*L u)/(u^2)) u:=by
    convert ((hD.mul hLD).div (hasDerivAt_id u) hu.ne') using 1 <;> first | rfl | simp [Pi.mul_apply] | ring
  have he:=((H'.congr_of_eventuallyEq H).deriv)
  change u^2*deriv (deriv f) u=f u*((L u)^2-L u+u*deriv L u)
  rw [he]
  have hD':deriv f u=f u*L u/u:=(eq_div_iff hu.ne').2 (by rw [mul_comm];exact shortInteriorHighFactor_deriv hu δ γ)
  rw [hD']
  field_simp [hu.ne']
  <;> ring

end
end R532
