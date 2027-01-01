module

public import Gap.Geometry.CommonMovingTimeSquare

/-! # The actual common boundary term is continuously differentiable at every positive log time -/

@[expose] public noncomputable section

open Filter MeasureTheory Set InnerProductSpace YauGap.Moving YauGap.Endpoint
open scoped ContDiff Topology TensorProduct InnerProductSpace

namespace YauGap.Geometry

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n} {s : ℝ}
  {hn : 0 < n} {p : RoundDensityBounds ρ} {pair : SmoothPair ρ A} {ι : Type*}

theorem actual_common_time_boundary_continuous_derivative (S : CommonPhysicalSources hn p pair s ι)
    (hs : 0 < s) {x : Amb n} (hx : ‖x‖ = Real.sqrt n) (e : Amb n ⊗[ℝ] Amb n)
    {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) {a b : ℝ} (hab : a ≤ b) (hb : 2*Real.exp b ≤ S.U) :
    let L := (lineComplement e).comp (sphereBivectorCLM n x)
    let v r := S.scale (Real.exp r) x
    let V r := scalePrimitive S.scale (Real.exp r) x
    let M r := L (scalePrimitiveGradient S.scale (Real.exp r) x)
    let P r := f (V r/s)*‖M r‖^2/v r
    (∀ r ∈ Icc a b, DifferentiableAt ℝ P r) ∧ ContinuousOn (deriv P) (Icc a b) := by
  intro L v V M P
  let v' r := 96*(v r-saturatedScale s S.U heatCutoff S.density (Real.exp r) x)
  let M' r := L (gradS (S.scale (Real.exp r)) x)
  let G r := ((deriv f (V r/s)*(v r/s)*‖M r‖^2+f (V r/s)*(2*⟪M r,M' r⟫_ℝ))*v r-
      f (V r/s)*‖M r‖^2*v' r)/(v r)^2
  have hrU (r : ℝ) (hr : r ∈ Icc a b) : 2*Real.exp r ≤ S.U :=
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hr.2) (by norm_num : (0:ℝ) ≤ 2)).trans hb
  have hp (r : ℝ) (hr : r ∈ Icc a b) : 0 < v r :=
    (S.temporal hs hx (Real.exp_pos r) (hrU r hr)).1
  have hD (r : ℝ) (hr : r ∈ Icc a b) : HasDerivAt v (v' r) r ∧
      HasDerivAt V (v r) r ∧ HasDerivAt M (M' r) r := by
    have h := actual_common_primitive_log_derivatives S hs (Real.exp_pos r) (hrU r hr) hx e
    simpa only [Real.log_exp,L,v,v',V,M,M'] using h
  have hP (r : ℝ) (hr : r ∈ Icc a b) : HasDerivAt P (G r) r := by
    obtain ⟨hv,hV,hM⟩ := hD r hr
    have hfV := (hf.differentiable (by simp) (V r/s)).hasDerivAt.comp r (hV.div_const s)
    exact ((hfV.mul hM.norm_sq).div hv (hp r hr).ne')
  refine ⟨fun r hr => (hP r hr).differentiableAt,?_⟩
  have hv : ContinuousOn v (Icc a b) := fun r hr => (hD r hr).1.continuousAt.continuousWithinAt
  have hV : ContinuousOn V (Icc a b) := fun r hr => (hD r hr).2.1.continuousAt.continuousWithinAt
  have hM : ContinuousOn M (Icc a b) := fun r hr => (hD r hr).2.2.continuousAt.continuousWithinAt
  have hM' : ContinuousOn M' (Icc a b) := by
    intro r hr
    have hU' : Real.exp r < S.U := by linarith only [Real.exp_pos r,hrU r hr]
    exact (L.continuous.continuousAt.comp ((actual_common_scale_gradient_continuousAt S hs
      (Real.exp_pos r) hU' x).comp Real.continuous_exp.continuousAt)).continuousWithinAt
  have hm : ContinuousOn (fun r => saturatedScale s S.U heatCutoff S.density (Real.exp r) x) (Icc a b) := by
    intro r hr
    have hU' : Real.exp r < S.U := by linarith only [Real.exp_pos r,hrU r hr]
    have hd : ContinuousAt (fun l => S.density l x) (Real.exp r) := by
      apply (S.density_derivative hs.le hx ⟨Real.exp_pos r,hU'.le⟩).1.continuousAt.congr
      filter_upwards [lt_mem_nhds (Real.exp_pos r),gt_mem_nhds hU'] with l hl hU
      exact (ite_eq_left (show l ∈ Ioc 0 S.U from ⟨hl,hU.le⟩)).symm
    exact ((common_saturatedScale_continuousAt hs (Real.exp_pos r) hU' hd).comp
      Real.continuous_exp.continuousAt).continuousWithinAt
  have hv' : ContinuousOn v' (Icc a b) := (hv.sub hm).const_mul _
  have hfV : ContinuousOn (fun r => f (V r/s)) (Icc a b) := hf.continuous.comp_continuousOn (hV.div_const _)
  have hfV' : ContinuousOn (fun r => deriv f (V r/s)) (Icc a b) :=
    (hf.continuous_deriv (by simp)).comp_continuousOn (hV.div_const _)
  have hG : ContinuousOn G (Icc a b) :=
    (((((hfV'.mul (hv.div_const s)).mul (hM.norm.pow 2)).add
      (hfV.mul ((hM.inner hM').const_mul 2))).mul hv).sub
      ((hfV.mul (hM.norm.pow 2)).mul hv')).div (hv.pow 2) (fun r hr => pow_ne_zero _ (hp r hr).ne')
  exact hG.congr (fun r hr => (hP r hr).deriv)

end YauGap.Geometry
