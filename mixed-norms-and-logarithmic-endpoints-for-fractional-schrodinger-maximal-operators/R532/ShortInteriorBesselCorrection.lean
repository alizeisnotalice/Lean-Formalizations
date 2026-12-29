module
public import R532.ShortInteriorParametric

@[expose] public section
namespace R532
open MeasureTheory Set Filter
open scoped Classical ENNReal Topology ContDiff
noncomputable section
set_option maxHeartbeats 4000000

def shortInteriorBesselCorrection (s s₀ A u:ℝ):ℝ:=
    (1+(u⁻¹)^2)^(s₀/2)*(1+(A⁻¹*u⁻¹)^2)^(-s/2)

def shortInteriorBesselFamily (s s₀:ℝ)(z:ℝ×ℝ):ℝ:=
    (1+z.2^2)^(s₀/2)*(1+(z.1*z.2)^2)^(-s/2)

theorem shortInteriorBesselFamily_smooth (s s₀:ℝ):ContDiff ℝ ∞ (shortInteriorBesselFamily s s₀):=by
  unfold shortInteriorBesselFamily
  apply ContDiff.mul
  · exact (contDiff_const.add (contDiff_snd.pow 2)).rpow_const_of_ne (fun _=>by positivity)
  · exact (contDiff_const.add ((contDiff_fst.mul contDiff_snd).pow 2)).rpow_const_of_ne (fun _=>by positivity)

theorem shortInteriorBesselCorrection_eq (s s₀ A u:ℝ):
    shortInteriorBesselCorrection s s₀ A u=shortInteriorBesselFamily s s₀ (A⁻¹,u⁻¹):=rfl

theorem shortInteriorBesselCorrection_smooth (s s₀ A:ℝ):
    ContDiffOn ℝ ∞ (shortInteriorBesselCorrection s s₀ A) (Ioi 0):=by
  have hB:ContDiffOn ℝ ∞ (fun u:ℝ=>(A⁻¹,u⁻¹)) (Ioi 0):=
    contDiffOn_const.prodMk (contDiffOn_id.inv (fun u hu=>(show 0<u from hu).ne'))
  exact (shortInteriorBesselFamily_smooth s s₀).comp_contDiffOn hB

theorem shortInteriorBesselCorrection_deriv (s s₀ A:ℝ){u:ℝ}(hu:0<u):
    deriv (shortInteriorBesselCorrection s s₀ A) u=
      deriv (fun v=>shortInteriorBesselFamily s s₀ (A⁻¹,v)) u⁻¹*(-u⁻¹^2):=by
  let f:=fun v=>shortInteriorBesselFamily s s₀ (A⁻¹,v)
  have hf:Differentiable ℝ f:=((shortInteriorBesselFamily_smooth s s₀).comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)
  have H:=((hf u⁻¹).hasDerivAt.comp u (hasDerivAt_inv hu.ne')).deriv
  rw [show shortInteriorBesselCorrection s s₀ A=fun y=>shortInteriorBesselFamily s s₀ (A⁻¹,y⁻¹) by rfl]
  simpa [f,Function.comp_def,inv_pow] using H

theorem shortInteriorBesselCorrection_deriv2 (s s₀ A:ℝ){u:ℝ}(hu:0<u):
    deriv (deriv (shortInteriorBesselCorrection s s₀ A)) u=
      deriv (deriv (fun v=>shortInteriorBesselFamily s s₀ (A⁻¹,v))) u⁻¹*u⁻¹^4+
      2*deriv (fun v=>shortInteriorBesselFamily s s₀ (A⁻¹,v)) u⁻¹*u⁻¹^3:=by
  let f:=fun v=>shortInteriorBesselFamily s s₀ (A⁻¹,v)
  have hf:ContDiff ℝ ∞ f:=(shortInteriorBesselFamily_smooth s s₀).comp (contDiff_const.prodMk contDiff_id)
  have Hd:deriv (shortInteriorBesselCorrection s s₀ A)=ᶠ[𝓝 u] (fun y=>deriv f y⁻¹*(-y⁻¹^2)):=
    (eventually_gt_nhds hu).mono (fun y hy=>shortInteriorBesselCorrection_deriv s s₀ A hy)
  rw [Hd.deriv_eq]
  have hFD:ContDiff ℝ ∞ (deriv f):=hf.deriv'
  have hI:=hasDerivAt_inv hu.ne'
  have H:=(((hFD.differentiable (by simp) u⁻¹).hasDerivAt.comp u hI).mul ((hI.pow 2).neg)).deriv
  change deriv (fun y=>deriv f y⁻¹*(-y⁻¹^2)) u=_ at H
  rw [H]
  dsimp only [Function.comp_apply]
  simp only [Nat.cast_ofNat,pow_one,Pi.neg_apply,Pi.pow_apply,inv_pow]
  simp only [←inv_pow,show (2:ℕ)-1=1 by decide,pow_one]
  change _=deriv (deriv f) u⁻¹*u⁻¹^4+2*deriv f u⁻¹*u⁻¹^3
  ring

theorem shortInteriorBesselCorrection_bounds (s s₀:ℝ):
    ∃C>0,∀A≥1,∀u≥1,
      |shortInteriorBesselCorrection s s₀ A u|≤C ∧
      |deriv (shortInteriorBesselCorrection s s₀ A) u|≤C*u⁻¹^2 ∧
      |deriv (deriv (shortInteriorBesselCorrection s s₀ A)) u|≤3*C*u⁻¹^3:=by
  obtain ⟨C,hC,hB⟩:=shortInteriorParametric_bounds (shortInteriorBesselFamily s s₀)
    (shortInteriorBesselFamily_smooth s s₀) 0 1 0 1
  refine ⟨C,hC,?_⟩
  intro A hA u hu
  have hA0:0<A:=by linarith
  have hu0:0<u:=by linarith
  have H:=hB A⁻¹ ⟨by positivity,(inv_le_one₀ hA0).2 hA⟩ u⁻¹ ⟨by positivity,(inv_le_one₀ hu0).2 hu⟩
  simp only [Real.norm_eq_abs] at H
  rw [shortInteriorBesselCorrection_eq,shortInteriorBesselCorrection_deriv _ _ _ hu0,shortInteriorBesselCorrection_deriv2 _ _ _ hu0]
  refine ⟨H.1,?_,?_⟩
  · rw [abs_mul,abs_neg,abs_of_nonneg (by positivity:u⁻¹^2≥0)]
    exact mul_le_mul_of_nonneg_right H.2.1 (by positivity)
  · refine (abs_add_le _ _).trans ?_
    simp only [abs_mul,abs_of_nonneg (by positivity:u⁻¹^4≥0),abs_of_nonneg (by positivity:u⁻¹^3≥0),abs_of_nonneg (by norm_num:0≤(2:ℝ))]
    have hU:u⁻¹^4≤u⁻¹^3:=by
      rw [show (u⁻¹)^4=(u⁻¹)^3*u⁻¹ by ring]
      exact mul_le_of_le_one_right (by positivity) ((inv_le_one₀ hu0).2 hu)
    calc
      _≤C*u⁻¹^3+2*C*u⁻¹^3:=by
        gcongr
        · exact H.2.2
        · exact H.2.1
      _=_:=by ring

end
end R532
