module
public import R532.Gliding.FirstEndpointFinal
public import R532.ActualOscillationDecay

@[expose] public section
namespace R532
open MeasureTheory Set Filter
open scoped Classical ENNReal Topology Interval ContDiff
noncomputable section

def cubicPacketLambda (α a N:ℝ):ℝ:=(a*N^α)^(1/3:ℝ)
def cubicPacketH (α a N:ℝ):ℝ:=cubicPacketLambda α a N/N
def cubicPacketR (α a N:ℝ):ℝ:=(cubicPacketLambda α a N)^2/N
def cubicPacketV (α N:ℝ):ℝ:=α*N^(α-1)

def cubicPacketPhase (α lam x:ℝ):ℝ:=lam^2*((1+x/lam)^α-1-α*x/lam)
def cubicPacketPhaseD (α lam x:ℝ):ℝ:=lam*α*((1+x/lam)^(α-1)-1)
def cubicPacketPhaseDD (α lam x:ℝ):ℝ:=α*(α-1)*(1+x/lam)^(α-2)
def cubicPacketPhaseDDD (α lam x:ℝ):ℝ:=α*(α-1)*(α-2)*(1+x/lam)^(α-3)/lam

theorem cubicPacketPhase_deriv {α lam x:ℝ}(hlam:0<lam)(hx:0<1+x/lam):
    HasDerivAt (cubicPacketPhase α lam) (cubicPacketPhaseD α lam x) x:=by
  have hX:HasDerivAt (fun y:ℝ=>1+y/lam) (1/lam) x:=((hasDerivAt_id x).div_const lam).const_add 1
  have H:=((hX.rpow_const (p:=α) (Or.inl hx.ne')).sub_const 1).sub (((hasDerivAt_id x).const_mul α).div_const lam)
  unfold cubicPacketPhase cubicPacketPhaseD
  convert H.const_mul (lam^2) using 1
  · funext y; simp only [Pi.sub_apply,id_eq]
  · field_simp[hlam.ne'] <;> ring

theorem cubicPacketPhaseD_deriv {α lam x:ℝ}(hlam:0<lam)(hx:0<1+x/lam):
    HasDerivAt (cubicPacketPhaseD α lam) (cubicPacketPhaseDD α lam x) x:=by
  have hX:HasDerivAt (fun y:ℝ=>1+y/lam) (1/lam) x:=((hasDerivAt_id x).div_const lam).const_add 1
  have H:=(hX.rpow_const (p:=α-1) (Or.inl hx.ne')).sub_const 1
  unfold cubicPacketPhaseD cubicPacketPhaseDD
  convert H.const_mul (lam*α) using 1
  · field_simp[hlam.ne'] <;> ring

theorem cubicPacketPhaseDD_deriv {α lam x:ℝ}(hlam:0<lam)(hx:0<1+x/lam):
    HasDerivAt (cubicPacketPhaseDD α lam) (cubicPacketPhaseDDD α lam x) x:=by
  have hX:HasDerivAt (fun y:ℝ=>1+y/lam) (1/lam) x:=((hasDerivAt_id x).div_const lam).const_add 1
  have H:=hX.rpow_const (p:=α-2) (Or.inl hx.ne')
  unfold cubicPacketPhaseDD cubicPacketPhaseDDD
  convert H.const_mul (α*(α-1)) using 1
  · ring

theorem cubicPacketSmall_base {lam x:ℝ}(hlam:1≤lam)(hx:|x|≤1/2):
    (1/2:ℝ)≤1+x/lam ∧ 1+x/lam≤3/2:=by
  have hlam₀:0<lam:=zero_lt_one.trans_le hlam
  have H:=abs_le.mp hx
  have h₁:-(1/2:ℝ)≤x/lam:=(le_div_iff₀ hlam₀).mpr (by nlinarith [H.1])
  have h₂:x/lam≤1/2:=(div_le_iff₀ hlam₀).mpr (by nlinarith [H.2])
  exact ⟨by linarith,by linarith⟩

def cubicCurvatureMin (α:ℝ):ℝ:=α*(1-α)*(3/2:ℝ)^(α-2)
def cubicPhaseBound (α:ℝ):ℝ:=max 1 (max (α*(1-α)*(1/2:ℝ)^(α-2)) (α*(1-α)*(2-α)*(1/2:ℝ)^(α-3)))

theorem cubicCurvatureMin_pos {α:ℝ}(hα:0<α)(hα₁:α<1):0<cubicCurvatureMin α:=by unfold cubicCurvatureMin;positivity

theorem cubicPhaseBound_ge_one (α:ℝ):1≤cubicPhaseBound α:=le_max_left _ _

theorem cubicPacketPhase_higher_bounds {α lam x:ℝ}(hα:0<α)(hα₁:α<1)(hlam:1≤lam)(hx:|x|≤1/2):
    cubicPacketPhaseDD α lam x≤ -cubicCurvatureMin α ∧
    |cubicPacketPhaseDD α lam x|≤cubicPhaseBound α ∧ |cubicPacketPhaseDDD α lam x|≤cubicPhaseBound α:=by
  obtain ⟨hL,hU⟩:=cubicPacketSmall_base hlam hx
  have hX:0<1+x/lam:=(by norm_num : 0<(1/2:ℝ)).trans_le hL
  have hlam₀:0<lam:=zero_lt_one.trans_le hlam
  have hA:0≤α*(1-α):=by positivity
  have hB:0≤α*(1-α)*(2-α):=mul_nonneg hA (by linarith)
  have H₂:=Real.rpow_le_rpow_of_nonpos hX hU (show α-2≤0 by linarith)
  have H₂':=Real.rpow_le_rpow_of_nonpos (show 0<(1/2:ℝ) by norm_num) hL (show α-2≤0 by linarith)
  have H₃:=Real.rpow_le_rpow_of_nonpos (show 0<(1/2:ℝ) by norm_num) hL (show α-3≤0 by linarith)
  have hD₂:cubicPacketPhaseDD α lam x= -(α*(1-α)*(1+x/lam)^(α-2)):=by unfold cubicPacketPhaseDD;ring
  have hD₃:cubicPacketPhaseDDD α lam x=α*(1-α)*(2-α)*(1+x/lam)^(α-3)/lam:=by unfold cubicPacketPhaseDDD;ring
  rw [hD₂,hD₃,abs_neg,abs_of_nonneg (by positivity),abs_of_nonneg (by positivity)]
  unfold cubicCurvatureMin
  refine ⟨by linarith [mul_le_mul_of_nonneg_left H₂ hA],?_,?_⟩
  · exact (mul_le_mul_of_nonneg_left H₂' hA).trans ((le_max_left _ _).trans (le_max_right _ _))
  · have hZ:α*(1-α)*(2-α)*(1+x/lam)^(α-3)/lam≤α*(1-α)*(2-α)*(1/2:ℝ)^(α-3):=
      (div_le_self (by positivity) hlam).trans (mul_le_mul_of_nonneg_left H₃ hB)
    exact hZ.trans ((le_max_right _ _).trans (le_max_right _ _))

theorem cubicPacketPhase_value_bounds {α lam x:ℝ}(hα:0<α)(hα₁:α<1)(hlam:1≤lam)(hx:|x|≤1/2):
    |cubicPacketPhaseD α lam x|≤cubicPhaseBound α*|x| ∧
    |cubicPacketPhase α lam x|≤cubicPhaseBound α*|x| ^2:=by
  let S:=Set.Icc (-(1/2:ℝ)) (1/2)
  have hS:Convex ℝ S:=convex_Icc _ _
  have h0:(0:ℝ)∈S:=by unfold S;norm_num
  have hxS:x∈S:=by unfold S;exact abs_le.mp hx
  have hlam₀:0<lam:=zero_lt_one.trans_le hlam
  have hDx:∀z∈S,HasDerivAt (cubicPacketPhaseD α lam) (cubicPacketPhaseDD α lam z) z:=by
    intro z hz
    exact cubicPacketPhaseD_deriv hlam₀ ((by norm_num : 0<(1/2:ℝ)).trans_le (cubicPacketSmall_base hlam (abs_le.mpr (show - (1/2:ℝ)≤z ∧ z≤1/2 from hz))).1)
  have hP0:cubicPacketPhaseD α lam 0=0:=by unfold cubicPacketPhaseD;simp
  have hBound:∀z∈S,|cubicPacketPhaseD α lam z|≤cubicPhaseBound α*|z|:=by
    intro z hz
    have H:=hS.norm_image_sub_le_of_norm_deriv_le (f:=cubicPacketPhaseD α lam)
      (fun x hx=>(hDx x hx).differentiableAt) (fun z hz=>by rw [(hDx z hz).deriv,Real.norm_eq_abs];exact (cubicPacketPhase_higher_bounds hα hα₁ hlam (abs_le.mpr (show - (1/2:ℝ)≤z ∧ z≤1/2 from hz))).2.1) hz h0
    simpa only [hP0,zero_sub,abs_neg,Real.norm_eq_abs] using H
  refine ⟨hBound x hxS,?_⟩
  have hP0':cubicPacketPhase α lam 0=0:=by unfold cubicPacketPhase;simp
  let J:=Set.Icc (-|x|) |x|
  have hJ:Convex ℝ J:=convex_Icc _ _
  have hJ0:(0:ℝ)∈J:=by unfold J;exact ⟨by linarith [abs_nonneg x],abs_nonneg x⟩
  have hxJ:x∈J:=⟨neg_abs_le _,le_abs_self _⟩
  have hJs:J⊆S:=Set.Icc_subset_Icc (by linarith) hx
  have H:=hJ.norm_image_sub_le_of_norm_deriv_le (f:=cubicPacketPhase α lam)
    (fun z hz=>(cubicPacketPhase_deriv hlam₀ ((by norm_num : 0<(1/2:ℝ)).trans_le (cubicPacketSmall_base hlam (abs_le.mpr (show -(1/2:ℝ)≤z ∧ z≤1/2 from hJs hz))).1)).differentiableAt)
    (C:=cubicPhaseBound α*|x|)
    (fun z hz=>by
      rw [(cubicPacketPhase_deriv hlam₀ ((by norm_num : 0<(1/2:ℝ)).trans_le (cubicPacketSmall_base hlam (abs_le.mpr (show -(1/2:ℝ)≤z ∧ z≤1/2 from hJs hz))).1)).deriv,Real.norm_eq_abs]
      exact (hBound z (hJs hz)).trans (mul_le_mul_of_nonneg_left (abs_le.mpr (show -|x| ≤ z ∧ z ≤ |x| from hz)) (zero_le_one.trans (cubicPhaseBound_ge_one α))))
    hxJ hJ0
  simpa only [hP0',zero_sub,Real.norm_eq_abs,abs_neg,pow_two,mul_assoc] using H

end
end R532
