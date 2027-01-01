module
public import Gap.Recovery.Section10.ActualPhaseP27Actual

@[expose] public noncomputable section
namespace YauGap.Recovery
open Set Filter MeasureTheory Geometry Heat Endpoint Selection Moving Limit Components Transport
open scoped ContDiff ENNReal NNReal InnerProductSpace Topology

/-- Expand the exact squared-charge constants in M39 into the six
nonnegative costs. The resulting bound is independent of the small
fraction b and δ≤H^λ. -/
theorem p27_uniform_algebra {N Q R A:ℝ}(hN:0≤N)(hQ:0≤Q)(hR:0≤R)(hA:0<A):
    ∃ U≥0,∀ {s t T b H δ Z Y D F J M:ℝ}
      (hs:0<s)(ht:0≤t)(htT:t≤T)(hb:b∈Ioc 0 H)(hH:H≤1)(hδ:0≤δ)(hδH:δ≤H^(49/100:ℝ))
      (hZ:0≤Z)(hY:0≤Y)(hD:0≤D)(hF:0≤F)(hJ:0≤J)(hM:0≤M),
      let Rq:=R*δ*s*J
      let Ec:=3*(2*(3*Q+N^2)*Z+N^2*s^2*t*Y+traceConstant 16*s*b^(49/100:ℝ)*F)
      let Dc:=30*((3*N+2*Real.sqrt (2*Q))^2*Z+4*N^2*s^2*t*Y+2*traceConstant 16*s*b^(49/100:ℝ)*F)
      perturbationDefectBudget s (2*(N^2*D+Rq)) (4*(Ec+Rq)) (4*(Dc+Rq))+
        (2*perturbationFisherConstant*Real.sqrt (2*A))*H^(49/200:ℝ)*M≤
        U*(s⁻¹*Z+s⁻¹*D+s*T*Y+H^(49/200:ℝ)*(F+J+M)):=by
  let c:=16+8/(1-Real.exp (-1))
  let a:=24*(8+c/2)
  let d:=12*(8+5*c)
  let k:=traceConstant 16
  let B₁:=4*a*3*2*(3*Q+N^2)+4*d*30*(3*N+2*Real.sqrt (2*Q))^2
  let B₂:=8*N^2
  let B₃:=4*a*3*N^2+4*d*30*4*N^2
  let B₄:=4*a*3*k+4*d*30*2*k
  let B₅:=(8+4*a+4*d)*R
  let B₆:=2*perturbationFisherConstant*Real.sqrt (2*A)
  let U:=B₁+B₂+B₃+B₄+B₅+B₆
  have hβ:0<1-Real.exp (-1):=sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
  have hc:0≤c:=by unfold c;positivity
  have ha:0≤a:=by unfold a;positivity
  have hd:0≤d:=by unfold d;positivity
  have hk:0≤k:=traceConstant_nonneg (by norm_num)
  have hB₁:0≤B₁:=by unfold B₁;positivity
  have hB₂:0≤B₂:=by unfold B₂;positivity
  have hB₃:0≤B₃:=by unfold B₃;positivity
  have hB₄:0≤B₄:=by unfold B₄;positivity
  have hB₅:0≤B₅:=by unfold B₅;positivity
  have hB₆:0≤B₆:=by unfold B₆; exact mul_nonneg (mul_nonneg (by norm_num) perturbationFisherConstant_nonneg) (Real.sqrt_nonneg _)
  refine ⟨U,by unfold U;positivity,?_⟩
  intro s t T b H δ Z Y D F J M hs ht htT hb hH hδ hδH hZ hY hD hF hJ hM Rq Ec Dc
  have hH₀:0≤H:=hb.1.le.trans hb.2
  have hbH:b^(49/100:ℝ)≤H^(49/100:ℝ):=Real.rpow_le_rpow hb.1.le hb.2 (by norm_num)
  have hpow:H^(49/100:ℝ)≤H^(49/200:ℝ):=Real.rpow_le_rpow_of_exponent_ge (hb.1.trans_le hb.2) hH (by norm_num)
  have hbr:=hbH.trans hpow
  have hδr:=hδH.trans hpow
  have hEq:perturbationDefectBudget s (2*(N^2*D+Rq)) (4*(Ec+Rq)) (4*(Dc+Rq))+B₆*H^(49/200:ℝ)*M=
      B₁*(s⁻¹*Z)+B₂*(s⁻¹*D)+B₃*(s*t*Y)+B₄*(b^(49/100:ℝ)*F)+B₅*(δ*J)+B₆*(H^(49/200:ℝ)*M):=by
    unfold perturbationDefectBudget Rq Ec Dc B₁ B₂ B₃ B₄ B₅ a d k c
    field_simp [hs.ne']
    ring
  change _+B₆*H^(49/200:ℝ)*M≤_
  rw [hEq]
  have hT:0≤T:=ht.trans htT
  have hU (x z:ℝ)(hx:0≤x)(hz:0≤z)(hxU:x≤U):x*z≤U*z:=mul_le_mul_of_nonneg_right hxU hz
  have hb₁:B₁≤U:=by unfold U;linarith
  have hb₂:B₂≤U:=by unfold U;linarith
  have hb₃:B₃≤U:=by unfold U;linarith
  have hb₄:B₄≤U:=by unfold U;linarith
  have hb₅:B₅≤U:=by unfold U;linarith
  have hb₆:B₆≤U:=by unfold U;linarith
  have h₁:=hU B₁ (s⁻¹*Z) hB₁ (mul_nonneg (inv_nonneg.mpr hs.le) hZ) hb₁
  have h₂:=hU B₂ (s⁻¹*D) hB₂ (mul_nonneg (inv_nonneg.mpr hs.le) hD) hb₂
  have h₃: B₃*(s*t*Y)≤U*(s*T*Y):=
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left htT hs.le) hY) hB₃).trans
      (hU B₃ _ hB₃ (by positivity) hb₃)
  have h₄:B₄*(b^(49/100:ℝ)*F)≤U*(H^(49/200:ℝ)*F):=
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hbr hF) hB₄).trans (hU B₄ _ hB₄ (by positivity) hb₄)
  have h₅:B₅*(δ*J)≤U*(H^(49/200:ℝ)*J):=
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hδr hJ) hB₅).trans (hU B₅ _ hB₅ (by positivity) hb₅)
  have h₆:=hU B₆ (H^(49/200:ℝ)*M) hB₆ (by positivity) hb₆
  nlinarith only [h₁,h₂,h₃,h₄,h₅,h₆]

end YauGap.Recovery
