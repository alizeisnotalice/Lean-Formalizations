module
public import R532.ShortInteriorHLSFar

@[expose] public section
namespace R532
open MeasureTheory Set Filter Metric
open scoped Classical ENNReal Topology
noncomputable section
set_option maxHeartbeats 4000000

def shortInteriorNearConstant (D:ℝ):ℝ:=2*(1/2:ℝ)^(D-1)/(1-(1/2:ℝ)^D)

theorem shortInteriorNearConstant_pos {D:ℝ}(hD:0<D):0<shortInteriorNearConstant D:=by
  unfold shortInteriorNearConstant
  have H:(1/2:ℝ)^D<1:=Real.rpow_lt_one (by norm_num) (by norm_num) hD
  positivity

theorem shortInteriorFarConstant_pos {D p:ℝ}(hp:1<p)(hDp:D<1/p):0<shortInteriorFarConstant D p:=by
  have hA:(D-1)*(p/(p-1))+1<0:=by
    have H:D*p<1:=(lt_div_iff₀ (by linarith:0<p)).mp hDp
    have H':(D-1)*(p/(p-1))< -1:=by rw [←mul_div_assoc,div_lt_iff₀ (by linarith:0<p-1)];nlinarith
    linarith
  have H:(2:ℝ)^((D-1)*(p/(p-1))+1)<1:=Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) hA
  unfold shortInteriorFarConstant;positivity

theorem shortInteriorHedberg {D p:ℝ}(hD:0<D)(hp:1<p)(hDp:D<1/p)
    (g:ℝ→ℝ)(hg:Measurable g)(hn:∀x,0≤g x){B:ℝ}(hB:0≤B)(hBound:∀x,g x≤B)
    (hLp:(∫⁻y,ENNReal.ofReal (g y^p))≠⊤)(x:ℝ):
    shortInteriorConvolution (shortInteriorFractionalKernel D) (fun y=>ENNReal.ofReal (g y)) x≤
      ENNReal.ofReal ((shortInteriorNearConstant D+shortInteriorFarConstant D p)*
        ((∫⁻y,ENNReal.ofReal (g y^p)).toReal^(1/p))^(p*D)*(shortInteriorCenteredMax g x)^(1-p*D)):=by
  let L:=((∫⁻y,ENNReal.ofReal (g y^p)).toReal)^(1/p)
  let M:=shortInteriorCenteredMax g x
  let C:=shortInteriorNearConstant D+shortInteriorFarConstant D p
  have hD1:D<1:=hDp.trans (div_lt_one (by linarith:0<p) |>.2 hp)
  have hL:0≤L:=Real.rpow_nonneg ENNReal.toReal_nonneg _
  have hM:0≤M:=ENNReal.toReal_nonneg
  have hC:0<C:=add_pos (shortInteriorNearConstant_pos hD) (shortInteriorFarConstant_pos hp hDp)
  have hLpNorm:(∫⁻y,ENNReal.ofReal (g y^p))^(1/p)=ENNReal.ofReal L:=by unfold L;rw [←ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by positivity),ENNReal.ofReal_toReal hLp]
  have hPd:p*D<1:=by have H: D*p<1:=(lt_div_iff₀ (by linarith:0<p)).mp hDp;linarith [mul_comm p D]
  have hPoint:∀ε>0,shortInteriorConvolution (shortInteriorFractionalKernel D) (fun y=>ENNReal.ofReal (g y)) x≤
      ENNReal.ofReal (C*(L+ε)^(p*D)*(M+ε)^(1-p*D)):=by
    intro ε hε
    let R:=((L+ε)/(M+ε))^p
    have hLε:0<L+ε:=by linarith
    have hMε:0<M+ε:=by linarith
    have hR:0<R:=by unfold R;positivity
    have hNear:=shortInteriorNearKernel_bound hD hD1 hR g hg hn hB hBound x
    have hFar:=shortInteriorFarKernel_bound hD hp hDp hR g hg hn x
    rw [hLpNorm] at hFar
    rw [←ENNReal.ofReal_mul (by positivity [shortInteriorFarConstant_pos hp hDp])] at hFar
    unfold shortInteriorConvolution
    rw [←lintegral_add_compl (fun y=>shortInteriorFractionalKernel D (x-y)*ENNReal.ofReal (g y)) (s:=ball x R) measurableSet_ball]
    refine (add_le_add hNear hFar).trans ?_
    change ENNReal.ofReal (shortInteriorNearConstant D*R^D*M)+ENNReal.ofReal (shortInteriorFarConstant D p*R^(D-1/p)*L)≤_
    rw [←ENNReal.ofReal_add (by positivity [shortInteriorNearConstant_pos hD]) (by positivity [shortInteriorFarConstant_pos hp hDp])]
    apply ENNReal.ofReal_le_ofReal
    have h1:R^D*(M+ε)=(L+ε)^(p*D)*(M+ε)^(1-p*D):=by
      unfold R
      rw [←Real.rpow_mul (by positivity:0≤(L+ε)/(M+ε)),Real.div_rpow hLε.le hMε.le,Real.rpow_sub hMε,Real.rpow_one]
      ring
    have h2:R^(D-1/p)*(L+ε)=(L+ε)^(p*D)*(M+ε)^(1-p*D):=by
      unfold R
      rw [←Real.rpow_mul (by positivity:0≤(L+ε)/(M+ε)),show p*(D-1/p)=p*D-1 by field_simp,Real.div_rpow hLε.le hMε.le,
        Real.rpow_sub hLε,Real.rpow_one,Real.rpow_sub hMε,Real.rpow_one,Real.rpow_sub hMε,Real.rpow_one]
      field_simp
    calc
      _ ≤ shortInteriorNearConstant D*(R^D*(M+ε))+shortInteriorFarConstant D p*(R^(D-1/p)*(L+ε)):=by
        have hN:=shortInteriorNearConstant_pos hD
        have hF:=shortInteriorFarConstant_pos hp hDp
        rw [←mul_assoc,←mul_assoc]
        exact add_le_add (mul_le_mul_of_nonneg_left (by linarith : M≤M+ε) (by positivity)) (mul_le_mul_of_nonneg_left (by linarith : L≤L+ε) (by positivity))
      _=_:=by rw [h1,h2];unfold C;ring
  apply ge_of_tendsto (f:=fun ε:ℝ=>ENNReal.ofReal (C*(L+ε)^(p*D)*(M+ε)^(1-p*D))) (x:=nhdsWithin (0:ℝ) (Ioi 0))
  · have hCont:ContinuousAt (fun ε:ℝ=>ENNReal.ofReal (C*(L+ε)^(p*D)*(M+ε)^(1-p*D))) 0:=by
      apply ENNReal.continuous_ofReal.continuousAt.comp
      exact (continuousAt_const.mul ((continuous_const.add continuous_id).continuousAt.rpow_const (Or.inr (by positivity)))).mul
        ((continuous_const.add continuous_id).continuousAt.rpow_const (Or.inr (by linarith)))
    simpa only [add_zero] using hCont.tendsto.mono_left nhdsWithin_le_nhds
  · filter_upwards [show Ioi (0:ℝ)∈nhdsWithin 0 (Ioi 0) from self_mem_nhdsWithin] with ε hε
    exact hPoint ε hε

theorem shortInteriorHLS {p q:ℝ}(hp:1<p)(hpq:p<q)
    (g:ℝ→ℝ)(hg:Measurable g)(hn:∀x,0≤g x)(hI:Integrable g){B:ℝ}(hB:0≤B)(hBound:∀x,g x≤B)
    (hLp:(∫⁻y,ENNReal.ofReal (g y^p))≠⊤):
    (∫⁻x,(shortInteriorConvolution (shortInteriorFractionalKernel (1/p-1/q)) (fun y=>ENNReal.ofReal (g y)) x)^q)^(1/q)≤
        ENNReal.ofReal ((shortInteriorNearConstant (1/p-1/q)+shortInteriorFarConstant (1/p-1/q) p)*(6*p*2^(p-1)/(p-1))^(1/q))*(∫⁻x,ENNReal.ofReal (g x^p))^(1/p):=by
  let D:=1/p-1/q
  let N:=(∫⁻y,ENNReal.ofReal (g y^p))^(1/p)
  let L:=((∫⁻y,ENNReal.ofReal (g y^p)).toReal)^(1/p)
  let M:=shortInteriorCenteredMax g
  let K:=6*p*2^(p-1)/(p-1)
  let C:=shortInteriorNearConstant D+shortInteriorFarConstant D p
  have hq:0<q:=by linarith
  have hp0:0<p:=by linarith
  have hD:0<D:=sub_pos.mpr (one_div_lt_one_div_of_lt hp0 hpq)
  have hDp:D<1/p:=sub_lt_self _ (by positivity)
  have hL:0≤L:=Real.rpow_nonneg ENNReal.toReal_nonneg _
  have hC:0<C:=add_pos (shortInteriorNearConstant_pos hD) (shortInteriorFarConstant_pos hp hDp)
  have hK:0<K:=by unfold K;positivity
  have hN:N=ENNReal.ofReal L:=by unfold N L;rw [←ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by positivity),ENNReal.ofReal_toReal hLp]
  have hP: (1-p*D)*q=p:=by unfold D;field_simp;ring
  have hP': p*D + p/q=1:=by unfold D;field_simp;ring
  have H:∀x:ℝ,shortInteriorConvolution (shortInteriorFractionalKernel D) (fun y=>ENNReal.ofReal (g y)) x≤
      ENNReal.ofReal (C*L^(p*D))*(ENNReal.ofReal (M x))^(1-p*D):=by
    intro x
    refine (shortInteriorHedberg hD hp hDp g hg hn hB hBound hLp x).trans_eq ?_
    change ENNReal.ofReal (C*L^(p*D)*M x^(1-p*D))=_
    rw [ENNReal.ofReal_mul (by positivity),←ENNReal.ofReal_rpow_of_nonneg (show 0≤M x from ENNReal.toReal_nonneg) (show 0≤1-p*D by rw [show 1-p*D=p/q by linarith];positivity)]
  have HM:Measurable (fun x=>ENNReal.ofReal (M x)):=ENNReal.measurable_ofReal.comp (shortInteriorCenteredMax_measurable g)
  have H1: (∫⁻x,(shortInteriorConvolution (shortInteriorFractionalKernel D) (fun y=>ENNReal.ofReal (g y)) x)^q)≤
      (ENNReal.ofReal (C*L^(p*D)))^q*(∫⁻x,ENNReal.ofReal (M x^p)):=by
    refine (lintegral_mono (fun x=>ENNReal.rpow_le_rpow (H x) hq.le)).trans_eq ?_
    simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hq.le,←ENNReal.rpow_mul,hP,ENNReal.ofReal_rpow_of_nonneg (show 0≤M _ from ENNReal.toReal_nonneg) hp0.le]
    have hMeas:Measurable (fun x=>ENNReal.ofReal (M x^p)):=ENNReal.measurable_ofReal.comp ((shortInteriorCenteredMax_measurable g).pow_const _)
    rw [lintegral_const_mul _ hMeas]
  have H2:=shortInteriorCenteredMax_strong hg hI hn hp
  have H3:=ENNReal.rpow_le_rpow (H1.trans (mul_le_mul_right H2 _)) (show 0≤1/q by positivity)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),←ENNReal.rpow_mul,show q*(1/q)=1 by field_simp,ENNReal.rpow_one,
      ENNReal.mul_rpow_of_nonneg _ _ (by positivity),ENNReal.ofReal_rpow_of_nonneg hK.le (by positivity)] at H3
  have hEq:(∫⁻x,ENNReal.ofReal (g x^p))^(1/q)=ENNReal.ofReal (L^(p/q)):=by
    rw [←ENNReal.ofReal_rpow_of_nonneg hL (by positivity),←hN]
    unfold N
    rw [←ENNReal.rpow_mul,show (1/p)*(p/q)=1/q by field_simp]
  rw [hEq] at H3
  change _≤ENNReal.ofReal (C*K^(1/q))*N
  rw [hN]
  refine H3.trans_eq ?_
  rw [←ENNReal.ofReal_mul (by positivity),←ENNReal.ofReal_mul (by positivity),←ENNReal.ofReal_mul (by positivity)]
  congr 1
  calc
    _=C*K^(1/q)*(L^(p*D)*L^(p/q)):=by ring
    _=_:=by
      by_cases hz:L=0
      · rw [hz,Real.zero_rpow (by positivity:p*D≠0),Real.zero_rpow (by positivity:p/q≠0)];ring
      · rw [←Real.rpow_add (lt_of_le_of_ne hL (Ne.symm hz)),hP',Real.rpow_one]

end
end R532
