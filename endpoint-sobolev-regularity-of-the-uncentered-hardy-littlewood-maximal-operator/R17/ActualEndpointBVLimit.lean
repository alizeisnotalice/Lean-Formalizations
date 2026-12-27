module

public import R136.SmoothAnnularCutoff
public import R17.ActualSmoothVariation
public import R136.BVStrongApproximation
public import R136.BVPolarLimit
public import R17.MarkovGradient
public import R17.ActualGridMeshReverse
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import R17.BallBandGradient
public import R136.BVFiniteApproxReconstruct
public import R17.GridPacketWitness
public import R136.BVLipschitzPolar

/-! ## R17.BVCompactSmoothApprox -/

@[expose] public section
namespace R17
open MeasureTheory Set Metric Real Filter ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical Convolution Gradient
noncomputable section
set_option maxHeartbeats 1800000
variable {d:ℕ} [Nonempty (Fin d)]

/-- A true nonnegative global BV datum's standard Euclidean mollification
is globally integrable, stays nonnegative, and has total first-order
smooth energy no larger than the actual input variation. -/
theorem actual_mollification_energy_and_integrable {u:X d→ℝ}
    (hu:Integrable u volume)(hN:∀x,0≤ u x)(G:R136.PolarGradient univ u)(n:ℕ):
    let f:=R136.mollification u n
    ContDiff ℝ 1 f ∧ Integrable f volume ∧ (∀x,0≤ f x) ∧
      Integrable (fun x=>‖fderiv ℝ f x‖) volume ∧
      (∫ x,‖fderiv ℝ f x‖ ∂volume)≤(G.mass univ).toReal:=by
  let f:=R136.mollification u n
  let φ:=R136.shrinkingBump d n
  let k:=φ.normed (volume:Measure (X d))
  have hkc:Continuous k:=φ.continuous_normed
  have hkI:Integrable k volume:=hkc.integrable_of_hasCompactSupport φ.hasCompactSupport_normed
  have hfi:Integrable f volume:=hu.integrable_convolution (lsmul ℝ ℝ) hkI
  have hfs:ContDiff ℝ 1 f:=
    φ.hasCompactSupport_normed.contDiff_convolution_right (lsmul ℝ ℝ) hu.locallyIntegrable φ.contDiff_normed
  have hfN:∀ x,0≤ f x:=by
    intro x
    change 0≤(u ⋆[lsmul ℝ ℝ,volume] k) x
    rw [convolution_def]
    apply integral_nonneg
    intro y
    exact mul_nonneg (hN y) (φ.nonneg_normed (μ:=volume) _)
  have hE:=R136.mollification_total_energy hu.locallyIntegrable G n
  have hDf:Integrable (fun x=>‖fderiv ℝ f x‖) volume:=by
    refine ⟨(hfs.continuous_fderiv (by norm_num)).norm.aestronglyMeasurable,?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun x=>norm_nonneg (fderiv ℝ f x))]
    exact hE.trans_lt G.finite
  refine ⟨hfs,hfi,hfN,hDf,?_⟩
  have H:=ofReal_integral_eq_lintegral_ofReal hDf (Eventually.of_forall fun x=>norm_nonneg (fderiv ℝ f x))
  have h:=ENNReal.toReal_mono G.finite.ne (H.trans_le hE)
  rwa [ENNReal.toReal_ofReal (integral_nonneg fun _=>norm_nonneg _)] at h

/-- There is arbitrarily accurate L¹ mollification, using the proved
actual BV translation budget, not a smooth-density assumption. -/
theorem actual_mollification_approx {u:X d→ℝ}
    (hu:Integrable u volume)(hN:∀x,0≤ u x)(G:R136.PolarGradient univ u)
    {ε:ℝ}(hε:0<ε):
    ∃ n:ℕ,(∫x,|R136.mollification u n x-u x| ∂volume)<ε:=by
  have HT:Tendsto (fun n=> (R136.shrinkingBump d n).rOut*(G.mass univ).toReal)
      atTop (𝓝 0):=by simpa using (R136.shrinkingBump_radius_tends d).mul_const ((G.mass univ).toReal)
  obtain ⟨n,hn⟩:∃n:ℕ,(R136.shrinkingBump d n).rOut*(G.mass univ).toReal<ε:=
    (HT.eventually (Iio_mem_nhds hε)).exists
  have hF:Integrable (R136.mollification u n) volume:=(actual_mollification_energy_and_integrable hu hN G n).2.1
  have hI:Integrable (fun x=>|R136.mollification u n x-u x|) volume:=(hF.sub hu).abs
  have H:=R136.bv_mollification_L1_error hu.locallyIntegrable G n
  rw [←ofReal_integral_eq_lintegral_ofReal hI (Eventually.of_forall fun _=>abs_nonneg _),
    ←ENNReal.ofReal_toReal G.finite.ne,←ENNReal.ofReal_mul (R136.shrinkingBump d n).rOut_pos.le] at H
  exact ⟨n,((ENNReal.ofReal_le_ofReal_iff (mul_nonneg (R136.shrinkingBump d n).rOut_pos.le ENNReal.toReal_nonneg)).mp H).trans_lt hn⟩

/-- True compact smooth cutoffs of a fixed smooth integrable function
converge in L¹, and their derivative error is an explicit inverse-radius
quantity. -/
theorem actual_cutoff_approx {f:X d→ℝ}(hf:Integrable f volume)(hfs:ContDiff ℝ 1 f)
    (hDf:Integrable (fun x=>‖fderiv ℝ f x‖) volume)
    {ε:ℝ}(hε:0<ε):
    ∃ h:X d→ℝ,ContDiff ℝ 1 h ∧ HasCompactSupport h ∧
      (∀x,0≤ f x→0≤ h x) ∧ (∫x,|h x-f x| ∂volume)<ε ∧
      (∫x,‖fderiv ℝ h x‖ ∂volume)≤(∫x,‖fderiv ℝ f x‖ ∂volume)+ε:=by
  let r:=fun n:ℕ=>(n:ℝ)+1
  have hr(n:ℕ):0< r n:=by unfold r;positivity
  let φ:=fun n=>R136.annularCutoff (0:X d) (r n) (r n)
  let p:=fun n x=>|(φ n x)*f x-f x|
  have hφS(n:ℕ):ContDiff ℝ 1 (φ n):=(R136.annularCutoff_smooth _ _ _).of_le (by norm_num)
  have hφK(n:ℕ):HasCompactSupport (φ n):=R136.annularCutoff_compact _ (hr n) (hr n)
  have hφ(n:ℕ)(x:X d):0≤φ n x∧φ n x≤1:=R136.annularCutoff_range _ _ _ _
  have hp(n:ℕ)(x:X d):‖p n x‖≤|f x|:=by
    change ‖|(φ n x)*f x-f x|‖≤|f x|
    rw [Real.norm_eq_abs,abs_abs,←sub_one_mul,abs_mul]
    have H:|φ n x-1|≤1:=abs_le.mpr ⟨by linarith [(hφ n x).1],by linarith [(hφ n x).2]⟩
    exact (mul_le_mul_of_nonneg_right H (abs_nonneg _)).trans_eq (one_mul _)
  have hMeas(n:ℕ):AEStronglyMeasurable (p n) volume:=
    ((hφS n).continuous.mul hfs.continuous |>.sub hfs.continuous).abs.aestronglyMeasurable
  have hPT:∀ᵐ x ∂(volume:Measure (X d)),Tendsto (fun n=>p n x) atTop (𝓝 0):=by
    apply Eventually.of_forall
    intro x
    apply tendsto_const_nhds.congr'
    obtain ⟨N,hN⟩:=exists_nat_gt ‖x‖
    filter_upwards [eventually_ge_atTop N] with n hn
    have hx:x∈closedBall (0:X d) (r n):=by
      rw [mem_closedBall,dist_zero_right]
      unfold r
      exact hN.le.trans (by exact_mod_cast (show N≤ n+1 by omega))
    simp only [p,φ,R136.annularCutoff_one _ (hr n) (hr n) hx,one_mul,sub_self,abs_zero]
  have hT:Tendsto (fun n=>∫x,p n x ∂volume) atTop (𝓝 0):=by
    simpa only [integral_zero] using tendsto_integral_of_dominated_convergence _ hMeas hf.abs
      (fun n=>Eventually.of_forall (hp n)) hPT
  have hCostT:Tendsto (fun n=>R136.annularCutoffC/r n*(∫x,|f x| ∂volume)) atTop (𝓝 0):=by
    have H:Tendsto (fun n:ℕ=>1/r n) atTop (𝓝 0):=tendsto_one_div_add_atTop_nhds_zero_nat
    have H':Tendsto (fun n=>R136.annularCutoffC*(1/r n)*(∫x,|f x| ∂volume)) atTop (𝓝 0):=by
      simpa using (H.const_mul R136.annularCutoffC).mul_const (∫x,|f x| ∂volume)
    apply H'.congr
    intro n
    ring
  obtain ⟨n,hn1,hn2⟩:=((hT.eventually (Iio_mem_nhds hε)).and
    (hCostT.eventually (Iio_mem_nhds hε))).exists
  let h:=fun x=>φ n x*f x
  have hS:ContDiff ℝ 1 h:=(hφS n).mul hfs
  have hK:HasCompactSupport h:=(hφK n).mul_right
  refine ⟨h,hS,hK,fun x hfx=>mul_nonneg (hφ n x).1 hfx,hn1,?_⟩
  have hDf':Integrable (fun x=>‖fderiv ℝ h x‖) volume:=
    lipschitz_compact_derivative_norm_integrable
      (Classical.choose_spec (ContDiff.lipschitzWith_of_hasCompactSupport hK hS (by norm_num))) hK
  have hBound(x:X d):‖fderiv ℝ h x‖≤‖fderiv ℝ f x‖+(R136.annularCutoffC/r n)*|f x|:=by
    have hP:‖fderiv ℝ (φ n) x‖≤ R136.annularCutoffC/r n:=by
      apply ContinuousLinearMap.opNorm_le_bound _ (div_nonneg R136.annularCutoffC_pos.le (hr n).le)
      intro v
      rw [Real.norm_eq_abs,mul_comm]
      simpa only [φ,mul_comm] using R136.annularCutoff_deriv_bound (0:X d) (hr n) (hr n) x v
    unfold h
    rw [fderiv_fun_mul ((hφS n).differentiable (by norm_num) x) (hfs.differentiable (by norm_num) x)]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (hφ n x).1]
    have H:=mul_le_mul_of_nonneg_right (hφ n x).2 (norm_nonneg (fderiv ℝ f x))
    have H':=mul_le_mul_of_nonneg_left hP (abs_nonneg (f x))
    nlinarith
  calc
    _≤∫x,‖fderiv ℝ f x‖+(R136.annularCutoffC/r n)*|f x| ∂volume:=
      integral_mono hDf' (hDf.add (hf.abs.const_mul _)) hBound
    _=(∫x,‖fderiv ℝ f x‖ ∂volume)+(R136.annularCutoffC/r n)*(∫x,|f x| ∂volume):=by
      rw [integral_add hDf (hf.abs.const_mul _),integral_const_mul]
    _≤_:=add_le_add_right hn2.le _

/-- Actual smooth compact nonnegative approximants with arbitrarily
small L¹ error and variation energy slack. Exact unit leading factor from
the mollification mass identity. -/
theorem actual_BV_smooth_compact_approx {u:X d→ℝ}
    (hu:Integrable u volume)(hN:∀x,0≤ u x)(G:R136.PolarGradient univ u)
    {ε:ℝ}(hε:0<ε):
    ∃ f:X d→ℝ,ContDiff ℝ 1 f ∧ HasCompactSupport f ∧ (∀x,0≤ f x) ∧
      (∫x,|f x-u x| ∂volume)<ε ∧
      (∫x,‖gradient f x‖ ∂volume)≤(G.mass univ).toReal+ε:=by
  obtain ⟨n,hn⟩:=actual_mollification_approx hu hN G (show 0<ε/2 by positivity)
  let m:=R136.mollification u n
  obtain ⟨hms,hmi,hmN,hmD,hmE⟩:=actual_mollification_energy_and_integrable hu hN G n
  obtain ⟨f,hfs,hfK,hfN,hfE,hfD⟩:=actual_cutoff_approx hmi hms hmD (show 0<ε/2 by positivity)
  have hfi:Integrable f volume:=hfs.continuous.integrable_of_hasCompactSupport hfK
  refine ⟨f,hfs,hfK,fun x=>hfN x (hmN x),?_,?_⟩
  · refine (integral_mono ((hfi.sub hu).abs) (((hfi.sub hmi).abs).add ((hmi.sub hu).abs)) ?_).trans_lt ?_
    · intro x
      have H:=abs_add_le (f x-m x) (m x-u x)
      simpa only [sub_add_sub_cancel,Pi.sub_apply,Pi.add_apply] using H
    · have H:=integral_add ((hfi.sub hmi).abs) ((hmi.sub hu).abs)
      change (∫ x,|f x-m x|+|m x-u x| ∂volume)=(∫x,|f x-m x| ∂volume)+(∫x,|m x-u x| ∂volume) at H
      change (∫ x,|f x-m x|+|m x-u x| ∂volume)<ε
      rw [H]
      linarith
  · simp_rw [gradient_norm_eq]
    linarith

end
end R17

end
/-! ## R17.BVActualSobolevMax -/

@[expose] public section
namespace R17
open MeasureTheory Set Metric Real Filter
open scoped ENNReal NNReal Topology Classical Gradient
noncomputable section
set_option maxHeartbeats 1800000
variable {d:ℕ} [Nonempty (Fin d)]

lemma bvSobolevExponent_gt_one (hd:2≤ d):1< R136.bvSobolevExponent d:=by
  rw [R136.bvSobolevExponent_eq hd]
  have H:1<(d:ℝ):=by exact_mod_cast (show 1< d by omega)
  apply (lt_div_iff₀ (sub_pos.mpr H)).mpr
  linarith

/-- The actual nonnegative global BV datum has finite genuine Sobolev
moment in d≥2. This uses compact smooth BV approximation and the smooth
Gagliardo estimate, not an assumed BV embedding. -/
theorem actual_BV_sobolev_moment_finite (hd:2≤ d) {u:X d→ℝ}
    (hu:Integrable u volume)(hN:∀x,0≤ u x)(G:R136.PolarGradient univ u):
    (∫⁻x,ENNReal.ofReal (u x ^ R136.bvSobolevExponent d) ∂volume)<⊤:=by
  let p:=R136.bvSobolevExponent d
  have hp:0< p:=(zero_lt_one.trans (bvSobolevExponent_gt_one hd))
  let ε:=fun j:ℕ=>1/((j:ℝ)+1)
  have hε(j:ℕ):0<ε j:=by unfold ε;positivity
  have hε1(j:ℕ):ε j≤1:=by
    unfold ε
    simpa only [div_one] using one_div_le_one_div_of_le (by norm_num:0<(1:ℝ)) (show (1:ℝ)≤(j:ℝ)+1 by linarith [Nat.cast_nonneg (α:=ℝ) j])
  choose f hfs hfK hfN hfE hfD using (fun j=>actual_BV_smooth_compact_approx hu hN G (hε j))
  have hfi(j:ℕ):Integrable (f j) volume:=(hfs j).continuous.integrable_of_hasCompactSupport (hfK j)
  have hSN:Tendsto (fun j=>eLpNorm (f j-u) 1 volume) atTop (𝓝 0):=by
    have HT:Tendsto (fun j=>ENNReal.ofReal (ε j)) atTop (𝓝 0):=by
      simpa only [ENNReal.ofReal_zero, Function.comp_def] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        (show Tendsto ε atTop (𝓝 (0:ℝ)) from tendsto_one_div_add_atTop_nhds_zero_nat)
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds HT (fun _=>zero_le)
    intro j
    have hI:Integrable (fun x=>|f j x-u x|) volume:=((hfi j).sub hu).abs
    change eLpNorm (f j-u) 1 volume≤ ENNReal.ofReal (ε j)
    rw [eLpNorm_one_eq_lintegral_eNorm ((hfi j).sub hu).aestronglyMeasurable]
    simp_rw [←ofReal_norm,Real.norm_eq_abs,Pi.sub_apply]
    rw [←ofReal_integral_eq_lintegral_ofReal hI (Eventually.of_forall fun _=>abs_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (hfE j).le
  have hMeasure:=tendstoInMeasure_of_tendsto_eLpNorm (p:=1) (one_ne_zero: (1:ℝ≥0∞)≠0)
    hSN
  obtain ⟨ns,hns,hAe⟩:=hMeasure.exists_seq_tendsto_ae
  have hpC:Real.HolderConjugate (Module.finrank ℝ (X d)) p:=by
    rw [finrank_euclideanSpace_fin]
    exact .conjExponent (by exact_mod_cast (show 1< d by omega))
  let F:=fun j x=>ENNReal.ofReal (f (ns j) x)^p
  let K:=R136.bvSobolevConstant d*(ENNReal.ofReal ((G.mass univ).toReal+1))^p
  have hK:K<⊤:=ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr (R136.bvSobolevConstant_finite d))
    (ENNReal.rpow_lt_top_of_nonneg hp.le ENNReal.ofReal_ne_top)
  have hMeas(j:ℕ):Measurable (F j):=(hfs (ns j)).continuous.measurable.ennreal_ofReal.pow_const p
  have hF(j:ℕ):(∫⁻x,F j x ∂volume)≤ K:=by
    have H:=lintegral_pow_le_pow_lintegral_fderiv (volume:Measure (X d)) (hfs (ns j)) (hfK (ns j)) hpC
    simp_rw [←ofReal_norm,Real.norm_eq_abs,abs_of_nonneg (hfN (ns j) _)] at H
    have hDi:Integrable (fun x=>‖fderiv ℝ (f (ns j)) x‖) volume:=
      lipschitz_compact_derivative_norm_integrable
        (Classical.choose_spec (ContDiff.lipschitzWith_of_hasCompactSupport (hfK (ns j)) (hfs (ns j)) (by norm_num))) (hfK (ns j))
    have hD: (∫⁻x,ENNReal.ofReal ‖fderiv ℝ (f (ns j)) x‖ ∂volume)≤
        ENNReal.ofReal ((G.mass univ).toReal+1):=by
      rw [←ofReal_integral_eq_lintegral_ofReal hDi (Eventually.of_forall fun _=>norm_nonneg _)]
      apply ENNReal.ofReal_le_ofReal
      have HH:=hfD (ns j)
      simp_rw [gradient_norm_eq] at HH
      linarith [hε1 (ns j)]
    change (∫⁻x,F j x)≤ K
    refine H.trans ?_
    exact mul_le_mul (le_max_right _ _) (ENNReal.rpow_le_rpow hD hp.le) (zero_le) (zero_le)
  have hLim:∀ᵐ x ∂volume,liminf (fun j=>F j x) atTop=ENNReal.ofReal (u x ^ p):=by
    filter_upwards [hAe] with x hx
    have H:=((ENNReal.continuous_rpow_const (y:=p)).continuousAt.tendsto.comp
      (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hx))
    exact H.liminf_eq.trans (ENNReal.ofReal_rpow_of_nonneg (hN x) hp.le)
  calc
    (∫⁻x,ENNReal.ofReal (u x ^ R136.bvSobolevExponent d))=∫⁻x,liminf (fun j=>F j x) atTop:=
      lintegral_congr_ae (hLim.mono fun _ hx=>hx.symm)
    _≤ liminf (fun j=>∫⁻x,F j x) atTop:=lintegral_liminf_le hMeas
    _≤ K:=liminf_le_of_le (h:=fun b hb=>by obtain ⟨j,hj⟩:=hb.exists;exact hj.trans (hF j))
    _<⊤:=hK

/-- Positive-aperture true maximal function of actual nonnegative BV
is locally integrable, independently of the endpoint BV estimate:
strong p Hardy–Littlewood plus the actual Sobolev moment above. -/
theorem actual_BV_max_locallyIntegrable (hd:2≤ d) {u:X d→ℝ} (hm:Measurable u)
    (hu:Integrable u volume)(hN:∀x,0≤ u x)(G:R136.PolarGradient univ u)
    {α:ℝ}(hα:0≤α):LocallyIntegrable (maxReal α u) volume:=by
  let p:=R136.bvSobolevExponent d
  have hp:1< p:=bvSobolevExponent_gt_one hd
  let U:=maxReal α u
  have hUm:Measurable U:=(R136.posMax_measurable hα _).ennreal_toReal
  have hUN(x:X d):0≤ U x:=ENNReal.toReal_nonneg
  have hMom:(∫⁻x,ENNReal.ofReal ((U x)^p) ∂volume)<⊤:=
    (actual_maximal_strong_rpow hm hu hN hα hp).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (actual_BV_sobolev_moment_finite hd hu hN G))
  rw [locallyIntegrable_iff]
  intro K hK
  let μ:Measure (X d):=volume.restrict K
  letI:IsFiniteMeasure μ:=⟨by rw [Measure.restrict_apply_univ];exact hK.measure_lt_top⟩
  refine ⟨hUm.aestronglyMeasurable,?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall hUN)]
  have HM:(∫⁻x,ENNReal.ofReal ((U x)^p) ∂μ)<⊤:=
    (lintegral_mono' Measure.restrict_le_self (le_refl _)).trans_lt hMom
  calc
    _≤∫⁻x,(1:ℝ≥0∞)+ENNReal.ofReal ((U x)^p) ∂μ:=by
      apply lintegral_mono
      intro x
      by_cases h:U x≤1
      · exact (ENNReal.ofReal_le_ofReal h).trans (by rw [ENNReal.ofReal_one];exact le_self_add)
      · have h1:1≤ U x:=(lt_of_not_ge h).le
        have H:U x≤(U x)^p:=by
          conv_lhs=>rw [←Real.rpow_one (U x)]
          exact Real.rpow_le_rpow_of_exponent_le h1 hp.le
        exact (ENNReal.ofReal_le_ofReal H).trans (le_add_of_nonneg_left (zero_le))
    _=μ univ+(∫⁻x,ENNReal.ofReal ((U x)^p) ∂μ):=by
      rw [lintegral_add_left measurable_const,lintegral_const,one_mul]
    _<⊤:=ENNReal.add_lt_top.mpr ⟨by rw [Measure.restrict_apply_univ];exact hK.measure_lt_top,HM⟩

end
end R17

end

/-! ## R17.ActualBandLimitGeometry -/

@[expose] public section
namespace R17
open MeasureTheory Set Metric Real Filter
open scoped ENNReal NNReal Topology Classical Gradient
noncomputable section
set_option maxHeartbeats 1600000
variable {d:ℕ} [Nonempty (Fin d)]

def actualExhaustBand (N:ℕ):Set ℝ:=Icc ((2:ℝ)^N)⁻¹ ((2:ℝ)^(N+1))
lemma actualExhaust_lo_pos (N:ℕ):0<((2:ℝ)^N)⁻¹:=by positivity
lemma actualExhaust_lo_le_hi(N:ℕ):((2:ℝ)^N)⁻¹≤(2:ℝ)^(N+1):=by
  have h:(1:ℝ)≤(2:ℝ)^N:=one_le_pow₀ (by norm_num : 1≤(2:ℝ))
  exact (inv_le_one_of_one_le₀ h).trans (one_le_pow₀ (by norm_num : 1≤(2:ℝ)))
lemma actualExhaust_nonempty(N:ℕ):(actualExhaustBand N).Nonempty:=
  ⟨_,le_rfl,actualExhaust_lo_le_hi N⟩
lemma actualExhaust_mono:Monotone actualExhaustBand:=by
  intro n m hnm
  intro r hr
  exact ⟨((inv_le_inv₀ (by positivity : 0<(2:ℝ)^m) (by positivity : 0<(2:ℝ)^n)).mpr (pow_le_pow_right₀ (by norm_num:1≤(2:ℝ)) hnm)).trans hr.1,
    hr.2.trans (pow_le_pow_right₀ (by norm_num:1≤(2:ℝ)) (by omega))⟩
lemma actualExhaust_covers {r:ℝ}(hr:0< r):∃N:ℕ,r∈actualExhaustBand N:=by
  have H:Tendsto (fun n:ℕ=>((2:ℝ)^n)⁻¹) atTop (𝓝 0):=
    tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt (by norm_num:1<(2:ℝ)))
  have H':Tendsto (fun n:ℕ=>(2:ℝ)^(n+1)) atTop atTop:=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num:1<(2:ℝ))).comp (tendsto_add_atTop_nat 1)
  obtain ⟨n,hn,hn'⟩:=((H.eventually (Iio_mem_nhds hr)).and (H'.eventually_ge_atTop r)).exists
  exact ⟨n,hn.le,hn'⟩

def exhaustBallVol (d N:ℕ):ℝ:=(volume (ball (0:X d) (((2:ℝ)^N)⁻¹))).toReal
lemma exhaustBallVol_pos (d N:ℕ):0< exhaustBallVol d N:=
  ENNReal.toReal_pos (measure_ball_pos volume _ (actualExhaust_lo_pos N)).ne' measure_ball_lt_top.ne

/-- Uniform true fixed-positive-radius L¹ receiver, with no continuity
assumption on either input. -/
theorem actual_bandValue_L1_bound {f g:X d→ℝ} (hf:Integrable f volume)(hg:Integrable g volume)
    {r₀:ℝ}(hr₀:0< r₀) {J:Set ℝ}(hJ:∀r∈J,r₀≤ r) (α:ℝ)(x:X d)
    {z:ℝ×X d}(hz:z∈bandParam J α):
    |bandValue f x z-bandValue g x z|≤
      (∫y,|f y-g y| ∂volume)/(volume (ball (0:X d) r₀)).toReal:=by
  have hr:=hr₀.trans_le (hJ z.1 hz.1)
  unfold bandValue
  rw [unitAvg_eq_ballAvg _ _ hr,unitAvg_eq_ballAvg _ _ hr]
  let c:=x-z.1 • z.2
  have H:=R136.ballAvg_sub_abs_le (z:=c) (s:=z.1) hf.integrableOn hg.integrableOn
  refine H.trans ?_
  have hI: (∫ y in ball c z.1,|f y-g y| ∂volume)≤∫ y,|f y-g y| ∂volume:=
    setIntegral_le_integral ((hf.sub hg).abs) (Eventually.of_forall fun _=>abs_nonneg _)
  have hV:(volume (ball (0:X d) r₀)).toReal≤(volume (ball c z.1)).toReal:=by
    have he:volume (ball c z.1)=volume (ball (0:X d) z.1):=by
      rw [R136.volume_ball_scale c hr,R136.volume_ball_scale (0:X d) hr]
    rw [he]
    exact ENNReal.toReal_mono measure_ball_lt_top.ne (measure_mono (ball_subset_ball (hJ z.1 hz.1)))
  have hV0:0<(volume (ball (0:X d) r₀)).toReal:=
    ENNReal.toReal_pos (measure_ball_pos volume _ hr₀).ne' measure_ball_lt_top.ne
  exact (div_le_div_of_nonneg_right hI ENNReal.toReal_nonneg).trans
    (div_le_div_of_nonneg_left (integral_nonneg fun _=>abs_nonneg _) hV0 hV)

lemma actual_band_bddAbove {g:X d→ℝ}(hg:Integrable g volume) {r₀:ℝ}(hr₀:0< r₀)
    {J:Set ℝ}(hJ:∀r∈J,r₀≤ r)(α:ℝ)(x:X d):
    BddAbove (bandValue g x '' bandParam J α):=by
  refine ⟨(∫y,|g y| ∂volume)/(volume (ball (0:X d) r₀)).toReal,?_⟩
  rintro _ ⟨z,hz,rfl⟩
  have H:=actual_bandValue_L1_bound hg (integrable_zero (X d) ℝ volume : Integrable (fun _:X d=>(0:ℝ)) volume) hr₀ hJ α x hz
  have h0:bandValue (0 : X d → ℝ) x z=0:=by
    unfold bandValue
    rw [unitAvg_eq_ballAvg _ _ (hr₀.trans_le (hJ z.1 hz.1))]
    simp [R136.ballAvg]
  rw [h0] at H
  exact (le_abs_self _).trans (by simpa using H)

/-- Every actual restricted band is uniformly stable under L¹
approximation, with the exact reciprocal smallest ball volume. -/
theorem actual_signedBand_L1_bound {f g:X d→ℝ} (hf:Integrable f volume)(hg:Integrable g volume)
    {r₀:ℝ}(hr₀:0< r₀) {J:Set ℝ}(hJ:∀r∈J,r₀≤ r)(hJn:J.Nonempty)
    {α:ℝ}(hα:0≤α)(x:X d):
    |signedBand J α f x-signedBand J α g x|≤
      (∫y,|f y-g y| ∂volume)/(volume (ball (0:X d) r₀)).toReal:=by
  let C:ℝ:=(∫y,|f y-g y| ∂volume)/(volume (ball (0:X d) r₀)).toReal
  have hb:=bandParam_nonempty (d:=d) hJn hα
  have hfB:=actual_band_bddAbove hf hr₀ hJ α x
  have hgB:=actual_band_bddAbove hg hr₀ hJ α x
  have hLeft:signedBand J α f x≤ signedBand J α g x+C:=by
    unfold signedBand
    apply csSup_le (hb.image _)
    rintro _ ⟨z,hz,rfl⟩
    have H:=actual_bandValue_L1_bound hf hg hr₀ hJ α x hz
    have h:=le_csSup hgB ⟨z,hz,rfl⟩
    linarith [le_abs_self (bandValue f x z-bandValue g x z)]
  have hRight:signedBand J α g x≤ signedBand J α f x+C:=by
    unfold signedBand
    apply csSup_le (hb.image _)
    rintro _ ⟨z,hz,rfl⟩
    have H:=actual_bandValue_L1_bound hf hg hr₀ hJ α x hz
    have h:=le_csSup hfB ⟨z,hz,rfl⟩
    linarith [neg_abs_le (bandValue f x z-bandValue g x z)]
  exact abs_le.mpr ⟨by linarith,by linarith⟩

lemma actual_bandValue_nonneg {g:X d→ℝ} (hN:∀y,0≤ g y)(x:X d)(z:ℝ×X d)(hr:0< z.1):
    0≤ bandValue g x z:=by
  unfold bandValue
  rw [unitAvg_eq_ballAvg _ _ hr]
  exact div_nonneg (integral_nonneg hN) ENNReal.toReal_nonneg

lemma actual_exhaustBand_nonneg {g:X d→ℝ} (hg:Integrable g volume)(hN:∀y,0≤ g y)
    {α:ℝ}(hα:0≤α)(N:ℕ)(x:X d):0≤ signedBand (actualExhaustBand N) α g x:=by
  obtain ⟨z,hz⟩:=bandParam_nonempty (d:=d) (actualExhaust_nonempty N) hα
  exact (actual_bandValue_nonneg hN x z ((actualExhaust_lo_pos N).trans_le hz.1.1)).trans
    (le_csSup (actual_band_bddAbove hg (actualExhaust_lo_pos N) (fun _ (h : _ ∈ actualExhaustBand N)=>h.1) α x) ⟨z,hz,rfl⟩)

lemma actual_exhaustBand_mono {g:X d→ℝ} (hg:Integrable g volume)
    {α:ℝ}(hα:0≤α)(x:X d):Monotone (fun N=>signedBand (actualExhaustBand N) α g x):=by
  intro n m hnm
  unfold signedBand
  apply csSup_le ((bandParam_nonempty (d:=d) (actualExhaust_nonempty n) hα).image _)
  rintro _ ⟨z,hz,rfl⟩
  exact le_csSup (actual_band_bddAbove hg (actualExhaust_lo_pos m) (fun _ (h : _ ∈ actualExhaustBand m)=>h.1) α x)
    ⟨z,⟨actualExhaust_mono hnm hz.1,hz.2⟩,rfl⟩

lemma actual_ballAvg_ofReal {g:X d→ℝ}(hg:Integrable g volume)(hN:∀y,0≤ g y)(y:X d)
    {r:ℝ}(hr:0< r):ENNReal.ofReal (R136.ballAvg g y r)=R136.posBallAvg (fun x=>ENNReal.ofReal (g x)) y r:=by
  rw [R136.posBallAvg_real_local hg.locallyIntegrable hN y hr]
  unfold R136.ballAvg R136.realBallMean
  rw [div_eq_mul_inv,mul_comm]

/-- True all-radii maximal supremum is exactly the monotone supremum
of the actual symmetric compact dyadic radius bands, including infinite
values; no continuity or selection assumption on the input. -/
theorem actual_exhaustBand_sup {g:X d→ℝ}(hg:Integrable g volume)(hN:∀y,0≤ g y)
    {α:ℝ}(hα:0≤α)(x:X d):
    (⨆N:ℕ,ENNReal.ofReal (signedBand (actualExhaustBand N) α g x))=
      R136.posMax α (fun y=>ENNReal.ofReal (g y)) x:=by
  let M:=R136.posMax α (fun y=>ENNReal.ofReal (g y)) x
  apply le_antisymm
  · apply iSup_le
    intro N
    by_cases hMt:M=⊤
    · exact le_top.trans_eq hMt.symm
    · have H:signedBand (actualExhaustBand N) α g x≤ M.toReal:=by
        unfold signedBand
        apply csSup_le ((bandParam_nonempty (d:=d) (actualExhaust_nonempty N) hα).image _)
        rintro _ ⟨z,hz,rfl⟩
        have hr:0< z.1:=(actualExhaust_lo_pos N).trans_le hz.1.1
        have hn:‖z.2‖≤α:=by simpa [mem_closedBall,dist_zero_right] using hz.2
        have hxy:dist (x-z.1 • z.2) x≤α*z.1:=by
          rw [dist_eq_norm,show x-z.1 • z.2-x=-(z.1 • z.2) by abel,norm_neg,norm_smul,Real.norm_of_nonneg hr.le,mul_comm]
          exact mul_le_mul_of_nonneg_right hn hr.le
        have H:=R136.posAvg_le_max (g:=fun y=>ENNReal.ofReal (g y)) hr hxy
        unfold bandValue
        rw [unitAvg_eq_ballAvg _ _ hr]
        have H':ENNReal.ofReal (R136.ballAvg g (x-z.1 • z.2) z.1)≤ ENNReal.ofReal M.toReal:=by
          rw [actual_ballAvg_ofReal hg hN _ hr,ENNReal.ofReal_toReal hMt]
          exact H
        exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp H'
      exact (ENNReal.ofReal_le_ofReal H).trans_eq (ENNReal.ofReal_toReal hMt)
  · apply le_of_not_gt
    intro hbad
    obtain ⟨r,hr,y,hxy,havg⟩:=R136.posMax_witness hbad
    obtain ⟨N,hN'⟩:=actualExhaust_covers hr
    let z:ℝ×X d:=(r,r⁻¹ • (x-y))
    have hNorm:‖z.2‖≤α:=by
      change ‖r⁻¹ • (x-y)‖≤α
      rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hr.le)]
      have H:‖x-y‖≤α*r:=by simpa [dist_eq_norm,norm_sub_rev] using hxy
      rw [mul_comm,←div_eq_mul_inv]
      exact (div_le_iff₀ hr).mpr H
    have hz:z∈bandParam (actualExhaustBand N) α:=⟨hN',by simpa using hNorm⟩
    have he:x-z.1 • z.2=y:=by
      change x-r • (r⁻¹ • (x-y))=y
      rw [smul_smul,mul_inv_cancel₀ hr.ne',one_smul,sub_sub_cancel]
    have H:=le_csSup (actual_band_bddAbove hg (actualExhaust_lo_pos N) (fun _ (h : _ ∈ actualExhaustBand N)=>h.1) α x) ⟨z,hz,rfl⟩
    unfold bandValue at H
    rw [he,unitAvg_eq_ballAvg _ _ hr] at H
    have HH: R136.posBallAvg (fun y=>ENNReal.ofReal (g y)) y r≤ ENNReal.ofReal (signedBand (actualExhaustBand N) α g x):=by
      rw [←actual_ballAvg_ofReal hg hN _ hr]
      exact ENNReal.ofReal_le_ofReal H
    exact (not_lt_of_ge (HH.trans (le_iSup (fun N:ℕ=>ENNReal.ofReal (signedBand (actualExhaustBand N) α g x)) N))) havg

/-- At each point of finite actual maximal value the real compact-band
values converge to the actual real maximal value monotonically. -/
theorem actual_exhaustBand_tendsto {g:X d→ℝ}(hg:Integrable g volume)(hN:∀y,0≤ g y)
    {α:ℝ}(hα:0≤α)(x:X d)(hM:R136.posMax α (fun y=>ENNReal.ofReal (g y)) x≠⊤):
    Tendsto (fun N=>signedBand (actualExhaustBand N) α g x) atTop (𝓝 (maxReal α g x)):=by
  have H:=tendsto_atTop_iSup (f:=fun N:ℕ=>ENNReal.ofReal (signedBand (actualExhaustBand N) α g x))
    (fun n m h=>ENNReal.ofReal_le_ofReal (actual_exhaustBand_mono hg hα x h))
  rw [actual_exhaustBand_sup hg hN hα x] at H
  have H':= (ENNReal.continuousAt_toReal hM).tendsto.comp H
  exact H'.congr (fun n=>ENNReal.toReal_ofReal (actual_exhaustBand_nonneg hg hN hα n x))

lemma actual_exhaustBand_le_max {g:X d→ℝ}(hg:Integrable g volume)(hN:∀y,0≤ g y)
    {α:ℝ}(hα:0≤α)(x:X d)(hM:R136.posMax α (fun y=>ENNReal.ofReal (g y)) x≠⊤)(N:ℕ):
    signedBand (actualExhaustBand N) α g x ≤ maxReal α g x:=by
  have H:=le_iSup (fun N:ℕ=>ENNReal.ofReal (signedBand (actualExhaustBand N) α g x)) N
  rw [actual_exhaustBand_sup hg hN hα x] at H
  have HH:=ENNReal.toReal_mono hM H
  rw [ENNReal.toReal_ofReal (actual_exhaustBand_nonneg hg hN hα N x)] at HH
  exact HH

end
end R17

end

/-! ## R17.ActualEndpointBVLimit -/

@[expose] public section
namespace R17
open MeasureTheory Set Metric Real Filter
open scoped ENNReal NNReal Topology Classical Gradient
noncomputable section
set_option maxHeartbeats 2200000
variable {d:ℕ} [Nonempty (Fin d)]

/-- Actual compact Lipschitz distributional test is bounded by its true
total pointwise gradient integral, even at nonsmooth maxima. -/
theorem compact_lipschitz_test_gradient_bound {f:X d→ℝ}{K:ℝ≥0}
    (hf:LipschitzWith K f)(hF:HasCompactSupport f)
    (φ:X d→ℝ)(hφ:ContDiff ℝ 1 φ)(hK:HasCompactSupport φ)
    {B:ℝ}(hB:0≤ B)(hb:∀x,|φ x|≤ B)(v:X d):
    ‖∫x,f x*fderiv ℝ φ x v ∂volume‖≤ B*‖v‖*(∫x,‖gradient f x‖ ∂volume):=by
  obtain ⟨L,hL⟩:=ContDiff.lipschitzWith_of_hasCompactSupport hK hφ (by norm_num)
  obtain ⟨M,hM⟩:=hF.exists_bound_of_continuous hf.continuous
  let M':ℝ≥0:=⟨max M 0,le_max_right _ _⟩
  let B':ℝ≥0:=⟨B,hB⟩
  have hM':∀x,‖f x‖≤ M':=fun x=>(hM x).trans (le_max_left _ _)
  have hB':∀x,‖φ x‖≤ B':=fun x=>by change ‖φ x‖≤B; rw [Real.norm_eq_abs]; exact hb x
  rw [lipschitz_product_IBP hf hL hM' hB' hK v,norm_neg,←integral_const_mul]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hI:Integrable (fun x=>φ x*fderiv ℝ f x v) volume:=
    (lipschitz_compact_direction_integrable hf hF v).bdd_mul (c:=B) hφ.continuous.aestronglyMeasurable
      (Filter.Eventually.of_forall (fun x=>by simpa [Real.norm_eq_abs] using hb x))
  apply integral_mono hI.norm ((lipschitz_compact_gradient_norm_integrable hf hF).const_mul (B*‖v‖))
  intro x
  change ‖φ x*fderiv ℝ f x v‖≤ B*‖v‖*‖gradient f x‖
  rw [norm_mul,Real.norm_eq_abs (φ x),gradient_norm_eq]
  have H:‖fderiv ℝ f x v‖≤‖fderiv ℝ f x‖*‖v‖:=(fderiv ℝ f x).le_opNorm v
  exact (mul_le_mul (hb x) H (norm_nonneg _) hB).trans_eq (by ring)

/-- The literal smooth compact dyadic-band premise of the source's
finite multiscale theorem. This is not a BV conclusion or axiom:
the separately verified smooth proof supplies this proposition. -/
def SmoothDyadicBandVariation (d:ℕ) (α C:ℝ):Prop:=
  ∀g:X d→ℝ,ContDiff ℝ 1 g→HasCompactSupport g→∀N:ℕ,
    (∫x,‖gradient (signedBand (actualExhaustBand N) α g) x‖ ∂volume)
      ≤ C*(∫x,‖gradient g x‖ ∂volume)

/-- Actual continuum all-radius maximal output for measurable
nonnegative BV data, derived from literal smooth multiscale bound.
The only loss 3d comes from the already-proved scalar Riesz–Markov
receiver converting bounded coordinate actions into a polar gradient. -/
theorem actual_endpoint_from_smooth_measurable (hd:2≤ d) {α C:ℝ}(hα:0≤α)(hC:0< C)
    (hSmooth:SmoothDyadicBandVariation d α C)
    {g:X d→ℝ}(hm:Measurable g)(hg:Integrable g volume)(hN:∀x,0≤ g x)
    (G:R136.PolarGradient univ g):
    LocallyIntegrable (maxReal α g) volume ∧
    ∃ K:R136.PolarGradient univ (maxReal α g),
      K.mass univ≤ ENNReal.ofReal (3*(d:ℝ)*C)*G.mass univ:=by
  let U:=maxReal α g
  have hUloc:LocallyIntegrable U volume:=actual_BV_max_locallyIntegrable hd hm hg hN G hα
  let δ:=fun n:ℕ=>1/((n:ℝ)+1)
  have hδ(n:ℕ):0<δ n:=by unfold δ;positivity
  have hδ1(n:ℕ):δ n≤1:=by
    unfold δ
    simpa only [div_one] using one_div_le_one_div_of_le (by norm_num:0<(1:ℝ))
      (show (1:ℝ)≤(n:ℝ)+1 by linarith [Nat.cast_nonneg (α:=ℝ) n])
  have hδT:Tendsto δ atTop (𝓝 0):=tendsto_one_div_add_atTop_nhds_zero_nat
  let ε:=fun n=>min (δ n) (exhaustBallVol d n*δ n)
  have hε(n:ℕ):0<ε n:=lt_min_iff.mpr ⟨hδ n,mul_pos (exhaustBallVol_pos d n) (hδ n)⟩
  have hεT:Tendsto ε atTop (𝓝 0):=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hδT (fun n=>(hε n).le) (fun _=>min_le_left _ _)
  choose f hfs hfK hfN hfE hfD using (fun n=>actual_BV_smooth_compact_approx hg hN G (hε n))
  have hfi(n:ℕ):Integrable (f n) volume:=(hfs n).continuous.integrable_of_hasCompactSupport (hfK n)
  let B:=fun n=>signedBand (actualExhaustBand n) α (f n)
  let V:=fun n=>signedBand (actualExhaustBand n) α g
  have hBL(n:ℕ):∃ K:ℝ≥0,LipschitzWith K (B n):=by
    obtain ⟨K,hK⟩:=ContDiff.lipschitzWith_of_hasCompactSupport (hfK n) (hfs n) (by norm_num)
    exact ⟨K,signedBand_lipschitz hK isCompact_Icc (actualExhaust_nonempty n) hα⟩
  choose KB hKB using hBL
  have hBC(n:ℕ):HasCompactSupport (B n):=by
    apply signedBand_compactSupport (hfs n).continuous (hfK n) (actualExhaust_nonempty n) hα
      (show 0≤(2:ℝ)^(n+1) by positivity)
    intro r hr
    exact ⟨(actualExhaust_lo_pos n).le.trans hr.1,hr.2⟩
  have hBE(n:ℕ):(∫x,‖gradient (B n) x‖ ∂volume)≤ C*((G.mass univ).toReal+ε n):=
    (hSmooth (f n) (hfs n) (hfK n) n).trans (mul_le_mul_of_nonneg_left (hfD n) hC.le)
  have hBV(n:ℕ)(x:X d):|B n x-V n x|≤δ n:=by
    have H:=actual_signedBand_L1_bound (hfi n) hg (actualExhaust_lo_pos n)
      (J:=actualExhaustBand n) (fun _ h=>h.1) (actualExhaust_nonempty n) hα x
    change |B n x-V n x|≤(∫y,|f n y-g y| ∂volume)/exhaustBallVol d n at H
    refine H.trans ?_
    apply (div_le_iff₀ (exhaustBallVol_pos d n)).mpr
    exact (hfE n).le.trans ((min_le_right _ _).trans_eq (mul_comm _ _))
  have hFinite:∀ᵐ x ∂volume,R136.posMax α (fun y=>ENNReal.ofReal (g y)) x≠⊤:=
    R136.apertureMax_ae_finite (by omega) hα _ (by
      rw [←ofReal_integral_eq_lintegral_ofReal hg (Eventually.of_forall hN)]
      exact ENNReal.ofReal_ne_top)
  have hAe:∀ᵐ x ∂volume,Tendsto (fun n=>B n x) atTop (𝓝 (U x)):=by
    filter_upwards [hFinite] with x hx
    have hDiff:Tendsto (fun n=>B n x-V n x) atTop (𝓝 0):=by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      simp only [sub_zero,Real.norm_eq_abs]
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hδT (fun _=>abs_nonneg _) (fun n=>hBV n x)
    have H:=hDiff.add (actual_exhaustBand_tendsto hg hN hα x hx)
    rw [zero_add] at H
    exact H.congr (fun n=>sub_add_cancel _ _)
  have hDom(n:ℕ):∀ᵐ x ∂volume,0≤ B n x∧B n x≤ U x+1:=by
    filter_upwards [hFinite] with x hx
    have H:=actual_exhaustBand_le_max hg hN hα x hx n
    exact ⟨actual_exhaustBand_nonneg (hfi n) (hfN n) hα n x,by linarith [le_abs_self (B n x-V n x),hBV n x,hδ1 n]⟩
  have hTestConv(φ:X d→ℝ)(hφ:ContDiff ℝ 1 φ)(hK:HasCompactSupport φ)(v:X d):
      Tendsto (fun n=>∫x,B n x*fderiv ℝ φ x v ∂volume) atTop
      (𝓝 (∫x,U x*fderiv ℝ φ x v ∂volume)):=by
    have hDomI:Integrable (fun x=>‖(U x+1)*fderiv ℝ φ x v‖) volume:=
      (R136.local_test_product_integrable (hUloc.add (locallyIntegrable_const 1)) φ hφ hK v).norm
    have hMeas(n:ℕ):AEStronglyMeasurable (fun x=>B n x*fderiv ℝ φ x v) volume:=
      ((hKB n).continuous.mul ((hφ.continuous_fderiv (by norm_num)).clm_apply continuous_const)).aestronglyMeasurable
    have hD(n:ℕ):∀ᵐ x ∂volume,‖B n x*fderiv ℝ φ x v‖≤‖(U x+1)*fderiv ℝ φ x v‖:=by
      filter_upwards [hDom n] with x hx
      have hUx:0≤ U x:=ENNReal.toReal_nonneg
      simp only [norm_mul,Real.norm_of_nonneg hx.1,Real.norm_of_nonneg (add_nonneg hUx (by norm_num:0≤(1:ℝ)))]
      exact mul_le_mul_of_nonneg_right hx.2 (norm_nonneg _)
    have hLim:∀ᵐ x ∂volume,Tendsto (fun n=>B n x*fderiv ℝ φ x v) atTop (𝓝 (U x*fderiv ℝ φ x v)):=by
      filter_upwards [hAe] with x hx
      exact hx.mul_const _
    exact tendsto_integral_of_dominated_convergence _ hMeas hDomI hD hLim
  let C₀:=C*(G.mass univ).toReal
  obtain ⟨K,hK⟩:=R136.actualGradient_of_sup_actions U hUloc (fun _=>C₀)
    (fun _=>mul_nonneg hC.le ENNReal.toReal_nonneg) (by
      intro i φ L hL hbound
      let v:=EuclideanSpace.single i (1:ℝ)
      have hv:‖v‖=1:=by simp [v]
      change ‖-(∫x,U x*fderiv ℝ φ.1 x v)‖≤ C₀*L
      rw [norm_neg]
      have hT: Tendsto (fun n=>‖∫x,B n x*fderiv ℝ φ.1 x v‖) atTop (𝓝 ‖∫x,U x*fderiv ℝ φ.1 x v‖):=
        (hTestConv φ.1 (φ.2.1.of_le (by norm_num)) φ.2.2 v).norm
      have hT':Tendsto (fun n=>L*C*((G.mass univ).toReal+ε n)) atTop (𝓝 (C₀*L)):=by
        have H:=((tendsto_const_nhds (x:=(G.mass univ).toReal)).add hεT).const_mul (L*C)
        simpa only [add_zero,C₀,mul_assoc,mul_left_comm,mul_comm] using H
      apply le_of_tendsto_of_tendsto' hT hT'
      intro n
      have H:=compact_lipschitz_test_gradient_bound (hKB n) (hBC n) φ.1 (φ.2.1.of_le (by norm_num)) φ.2.2 hL hbound v
      rw [hv,mul_one] at H
      exact H.trans ((mul_le_mul_of_nonneg_left (hBE n) hL).trans_eq (by ring)))
  refine ⟨hUloc,K,hK.trans_eq ?_⟩
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [show (d:ℝ≥0∞)=ENNReal.ofReal (d:ℝ) by simp,←ENNReal.ofReal_mul (by positivity)]
  unfold C₀
  rw [show (d:ℝ)*(3*(C*(G.mass univ).toReal))=3*(d:ℝ)*C*(G.mass univ).toReal by ring,
    ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_toReal G.finite.ne]

/-- Removes the measurable-representative restriction. All actual
integrable nonnegative BV data and true all-radius suprema are kept. -/
theorem actual_endpoint_from_smooth (hd:2≤ d) {α C:ℝ}(hα:0≤α)(hC:0< C)
    (hSmooth:SmoothDyadicBandVariation d α C)
    (g:X d→ℝ)(hg:Integrable g volume)(G:R136.PolarGradient univ g)(hN:∀x,0≤ g x):
    LocallyIntegrable (maxReal α g) volume ∧
    ∃ K:R136.PolarGradient univ (maxReal α g),
      K.mass univ≤ ENNReal.ofReal (3*(d:ℝ)*C)*G.mass univ:=by
  let g':=fun y=>|hg.1.mk g y|
  have hm':Measurable g':=hg.1.stronglyMeasurable_mk.measurable.abs
  have he:g=ᵐ[(volume:Measure (X d))]g':=by
    filter_upwards [hg.1.ae_eq_mk] with y hy
    unfold g'
    rw [←hy,abs_of_nonneg (hN y)]
  have hi':Integrable g' volume:=hg.congr he
  have h:=R136.posMax_ae_congr_all (he.fun_comp ENNReal.ofReal) α
  have hU:maxReal α g=maxReal α g':=by
    funext x
    exact congrArg ENNReal.toReal (congrFun h x)
  have H:=actual_endpoint_from_smooth_measurable hd hα hC hSmooth hm' hi' (fun _=>abs_nonneg _)
    (R136.polarGradient_ae_congr G he)
  rw [hU]
  exact H

/-- Uniform quantified actual positive-aperture result once the actual
smooth theorem has supplied a constant uniform over [a,A]. -/
theorem actual_positive_aperture_BV_after_smooth (hd:2≤ d)(a A:ℝ)(ha:0< a)(hA:a≤ A)
    (hSmooth:∃ C:ℝ,0< C ∧ ∀α:ℝ,a≤α→α≤ A→SmoothDyadicBandVariation d α C):
    ∃ C:ℝ,0< C ∧ ∀α:ℝ,a≤α→α≤ A→∀u:X d→ℝ,Integrable u volume→
      ∀Gu:R136.PolarGradient univ u,(∀x,0≤ u x)→
      let U:=fun x=>(R136.posMax α (fun y=>ENNReal.ofReal (u y)) x).toReal
      LocallyIntegrable U volume ∧ ∃ GU:R136.PolarGradient univ U,
        GU.mass univ≤ ENNReal.ofReal C*Gu.mass univ:=by
  obtain ⟨C,hC,hB⟩:=hSmooth
  refine ⟨3*(d:ℝ)*C,by positivity,?_⟩
  intro α haa hAA u hu Gu hN
  exact actual_endpoint_from_smooth hd (ha.le.trans haa) hC (hB α haa hAA) u hu Gu hN

end
end R17

end

