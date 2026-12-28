module
public import R543.ActualGroupedMeasure
public import Mathlib.Analysis.Real.Pi.Bounds
public import R545.ActualGraphCoordinates
public import R545.ActualGaussianWeightedFresnel
public import R545.ActualTubeCover

@[expose] public section
namespace R545.Actual
open MeasureTheory Set Metric R543.Actual R543.GroupedConvolution
open scoped ENNReal NNReal Classical BigOperators Pointwise Topology RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 8000000

theorem actual_global_gradient_lipschitz {d:ℕ}(g:EVec d → ℝ)(hg:ContDiff ℝ 2 g)
    {B:ℝ}(hB:0 ≤ B)(hDer:∀x,‖iteratedFDeriv ℝ 2 g x‖≤B)(x y:EVec d):
    ‖fderiv ℝ g y-fderiv ℝ g x‖≤B*dist y x:=by
  have hD:Differentiable ℝ (fderiv ℝ g):=(hg.fderiv_right (m:=1) (by norm_num)).differentiable (by norm_num)
  apply (convex_univ :Convex ℝ (univ:Set (EVec d))).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun v _=>(hD v).hasFDerivAt.hasFDerivWithinAt) (fun v _=>?_) (mem_univ x) (mem_univ y)
  have hEq : ‖fderiv ℝ (fderiv ℝ g) v‖=‖iteratedFDeriv ℝ 2 g v‖:=by
    rw[iteratedFDeriv_succ_eq_comp_right,Function.comp_apply,LinearIsometryEquiv.norm_map,norm_iteratedFDeriv_one]
  rw[hEq];exact hDer v

theorem actual_global_gradient_taylor_unit {d:ℕ}(g:EVec d → ℝ)(hg:ContDiff ℝ 2 g)
    {B:ℝ}(hB:0 ≤ B)(hDer:∀x,‖iteratedFDeriv ℝ 2 g x‖≤B)
    (x y:EVec d)(hy:dist y x ≤ 1):
    |g y-g x-fderiv ℝ g x (y-x)|≤B:=by
  let F:=fun v:EVec d=>g v-fderiv ℝ g x v
  let L:=fun v:EVec d=>fderiv ℝ g v-fderiv ℝ g x
  have hF(v:EVec d):HasFDerivAt F (L v) v:=
    ((hg.differentiable (by norm_num) v).hasFDerivAt.sub (fderiv ℝ g x).hasFDerivAt)
  have hNorm(v:EVec d)(hv:v∈closedBall x 1):‖L v‖≤B:=
    (actual_global_gradient_lipschitz g hg hB hDer x v).trans
      (by simpa using mul_le_mul_of_nonneg_left hv hB)
  have h:= (convex_closedBall x 1).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun v _=>(hF v).hasFDerivWithinAt) hNorm (mem_closedBall_self (by norm_num)) hy
  have h':|g y-g x-fderiv ℝ g x (y-x)|≤B*dist y x:=by
    rw[dist_eq_norm]
    convert h using 1
    simp only[Real.norm_eq_abs,F,map_sub]
    congr 1
    ring
  exact h'.trans (by simpa using mul_le_mul_of_nonneg_left hy hB)

/-- Actual positive pair estimate on the large-gradient slice. The
Gaussian far-pair tail is retained, rather than silently discarded. -/
theorem actual_large_gradient_gaussian {d:ℕ}(μ:Measure (EVec d))[IsProbabilityMeasure μ]
    {ell:NNReal}{ρ C r₀:ℝ}(hρ:0<ρ)(hC:1 ≤ C)(hr₀:0 < r₀)
    (hpert:∀(e:EVec d),‖e‖=1 → ∀(b:ℝ)(E:EVec d → ℝ),LipschitzWith ell E → 
      ∀(z:EVec d)(r t:ℝ),0 < r → r ≤ r₀ → 0 < t → t < 1 → 
      μ (perturbTube (affinePerturbed e b E) z r (t*r))≤ENNReal.ofReal (C*t^ρ)*μ (ball z (2*r)))
    (g:EVec d → ℝ)(hg:ContDiff ℝ 2 g){B:ℝ}(hB:0 ≤ B)(hDer:∀x,‖iteratedFDeriv ℝ 2 g x‖≤B)
    (ν:Measure (EVec d))(hν:ν≤μ){L R:ℝ}(hL:0 < L)(hR:1 ≤ R)
    (hLarge:∀ᵐx∂ν,L≤‖fderiv ℝ g x‖):
    (∫ξ,‖fourierMeasure (ν.map (graphMap g)) ξ‖^2∂frequencyGaussian (d+1) R)≤
      C*((1+B)/(L*min r₀ 1))^ρ*(9:ℝ)^d+Real.exp (-R^2):=by
  letI:IsFiniteMeasure ν:=⟨(hν univ).trans_lt (by rw[measure_univ];exact ENNReal.one_lt_top)⟩
  let F:=graphMap g
  have hF:Measurable F:=(graphMap_contDiff g hg).continuous.measurable
  let σ:=ν.map F
  let G: EVec d×EVec d → ℝ:=fun p=>Real.exp (-(R^2*(2*Real.pi)^2*‖F p.1-F p.2‖^2)/2)
  let D:=C*((1+B)/(L*min r₀ 1))^ρ*(9:ℝ)^d
  have hD:0 ≤ D:=by dsimp[D];positivity
  have hFcont:Continuous F:=(graphMap_contDiff g hg).continuous
  have hGcont:Continuous G:=by unfold G;fun_prop
  have hG0(p:EVec d×EVec d):0 ≤ G p:=Real.exp_nonneg _
  have hG1(p:EVec d×EVec d):G p ≤ 1:=by
    dsimp[G]
    exact Real.exp_le_one_iff.mpr (by nlinarith [mul_nonneg (sq_nonneg R) (mul_nonneg (sq_nonneg (2*Real.pi)) (sq_nonneg ‖F p.1-F p.2‖))])
  have hGI:Integrable G (ν.prod ν):=(integrable_const (1:ℝ)).mono hGcont.aestronglyMeasurable
    (Filter.Eventually.of_forall fun p=>by rw[Real.norm_of_nonneg (hG0 p),norm_one];exact hG1 p)
  have hνmass:ν.real univ ≤ 1:=finite_measure_mass_real_le_one ν ((hν univ).trans_eq measure_univ)
  let A(x:EVec d):Set (EVec d):=closedBall x 1∩{y| |fderiv ℝ g x y-fderiv ℝ g x x|≤1+B}
  have hA(x:EVec d):MeasurableSet (A x):=measurableSet_closedBall.inter (measurableSet_le (by fun_prop) measurable_const)
  have hAμ(x:EVec d)(hx:L≤‖fderiv ℝ g x‖):μ (A x)≤ENNReal.ofReal D:=by
    have hh:=actual_gradient_tube μ hρ hC hpert (closedBall x 1) (isCompact_closedBall _ _).totallyBounded
      (fun y=>fderiv ℝ g x y) (fun _=>fderiv ℝ g x)
      (r:=min r₀ 1) (v:=1+B) (G:=L) (lt_min hr₀ zero_lt_one) (min_le_left _ _) (by positivity) hL
      (fun _ _=>hx) (fun _ _ _ _=>(fderiv ℝ g x).hasFDerivAt)
      (fun _ _ _ _=>by rw[sub_self,norm_zero];positivity) (fderiv ℝ g x x)
    unfold A D
    rw[ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_pow (by norm_num:0≤(9:ℝ))]
    simpa using hh
  have hPoint(x y:EVec d):G (x,y)≤(A x).indicator (fun _=>1) y+Real.exp (-R^2):=by
    by_cases hy:y∈A x
    · rw[indicator_of_mem hy];exact (hG1 _).trans (le_add_of_nonneg_right (Real.exp_nonneg _))
    · rw[indicator_of_notMem hy,zero_add]
      have hFar:1≤‖F x-F y‖:=by
        by_contra! h
        dsimp only[F] at h
        rw[graphMap_difference] at h
        have hb:=graphAppend_base_norm_le (x-y) (g x-g y)
        have hh:=graphAppend_height_le (x-y) (g x-g y)
        have hdist:dist y x ≤ 1:=by rw[dist_comm,dist_eq_norm];exact (hb.trans h.le)
        have hHeight:|g y-g x|≤1:=by rw[abs_sub_comm];exact hh.trans h.le
        have hT:=actual_global_gradient_taylor_unit g hg hB hDer x y hdist
        rw[map_sub] at hT
        have htri:=abs_add_le (g y-g x) (-(g y-g x-(fderiv ℝ g x y-fderiv ℝ g x x)))
        rw[show g y-g x+-(g y-g x-(fderiv ℝ g x y-fderiv ℝ g x x))=
          fderiv ℝ g x y-fderiv ℝ g x x by ring,abs_neg] at htri
        exact hy ⟨hdist,htri.trans (add_le_add hHeight hT)⟩
      unfold G
      apply Real.exp_le_exp.mpr
      have hπ:1 < Real.pi:=(by linarith [Real.pi_gt_three])
      have hcoef:2≤(2*Real.pi)^2*‖F x-F y‖^2:=by
        nlinarith [mul_nonneg (sub_nonneg.mpr (show 1≤‖F x-F y‖^2 by nlinarith)) (sq_nonneg (2*Real.pi))]
      nlinarith [mul_nonneg (sub_nonneg.mpr hcoef) (sq_nonneg R)]
  have hRow:∀ᵐx∂ν,(∫y,G (x,y)∂ν)≤D+Real.exp (-R^2):=by
    filter_upwards[ hLarge] with x hx
    have hI:Integrable (fun y=>G (x,y)) ν:=(integrable_const (1:ℝ)).mono
      (hGcont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun y=>by rw[Real.norm_of_nonneg (hG0 _),norm_one];exact hG1 _)
    have hInd:Integrable ((A x).indicator (fun _ : EVec d => (1:ℝ))) ν:=(integrable_const _).indicator (hA x)
    calc
      _≤∫y,(A x).indicator (fun _=>1) y+Real.exp (-R^2)∂ν:=
        integral_mono hI (hInd.add (integrable_const _)) (hPoint x)
      _=ν.real (A x)+Real.exp (-R^2)*ν.real univ:=by
        rw[integral_add hInd (integrable_const _),integral_indicator (hA x),integral_const,integral_const,
          smul_eq_mul,smul_eq_mul,mul_one,mul_comm (ν.real univ)]
        simp[Measure.real,Measure.restrict_apply MeasurableSet.univ]
      _≤_:=add_le_add (ENNReal.toReal_le_of_le_ofReal hD ((hν _).trans (hAμ x hx)))
        (by simpa using mul_le_mul_of_nonneg_left hνmass (Real.exp_nonneg _))
  have hEnergy:weightedFourierEnergy (frequencyGaussian (d+1) R) (fun _=>1) σ=
      ∫p,G p∂(ν.prod ν):=by
    rw[weighted_fourier_energy_eq_integral_kernel _ _ (integrable_const _) σ]
    simp_rw[frequencyGaussian_inverseKernel]
    dsimp only[σ]
    rw[Measure.map_prod_map ν ν hF hF,integral_map (by fun_prop) (by fun_prop)]
    rfl
  have hE:(∫ξ,‖fourierMeasure σ ξ‖^2∂frequencyGaussian (d+1) R)=∫p,G p∂(ν.prod ν):=by
    simpa[weightedFourierEnergy] using hEnergy
  rw[hE,integral_prod _ hGI]
  exact (integral_mono_ae hGI.integral_prod_left (integrable_const _) hRow).trans
    (by rw[integral_const,smul_eq_mul];exact (mul_le_mul_of_nonneg_right hνmass (by positivity)).trans_eq (one_mul _))

end
end R545.Actual
