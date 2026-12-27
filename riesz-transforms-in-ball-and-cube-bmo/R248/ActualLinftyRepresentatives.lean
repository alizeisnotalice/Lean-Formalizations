module

public import R248.ActualSphereBoundedKernel
public import R248.ActualSphereGreenRegular
public import R248.ActualShellInput
public import R248.ActualSphereInverseMoment
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.Complex.ExponentialBounds
public import R248.ActualFullNorm
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Integrals.Log
public import R248.ActualShellResponse

/-! ## R248.ActualBallUpperSlice -/

@[expose] public section

/-! Actual measurable spherical source slices for the exterior real
Riesz vector. No measurability of a choice of L² representatives is
needed: all two-parameter integrands below are genuine scalar functions. -/
namespace R248.Actual
open Real MeasureTheory Filter Set Metric Finset
open R248.SphereBetaAlgebra
open scoped ENNReal Topology Classical RealInnerProductSpace InnerProductSpace
noncomputable section
set_option maxHeartbeats 2300000
set_option maxRecDepth 10000

def ballVolume (d:ℕ):ℝ:=volume.real (closedBall (0:Space d) 1)

theorem ballVolume_pos {d:ℕ} (hd:0< d):0< ballVolume d:=by
  exact ENNReal.toReal_pos (measure_ball_pos volume (0:Space d) zero_lt_one |>.trans_le (measure_mono ball_subset_closedBall) |>.ne')
    (isCompact_closedBall (0:Space d) 1).measure_lt_top.ne

theorem sphereArea_eq_ballVolume {d:ℕ} (hd:0< d):sphereArea d=(d:ℝ)*ballVolume d:=by
  letI:Nontrivial (Space d):=by
    haveI:Nonempty (Fin d):=Fin.pos_iff_nonempty.mp hd
    infer_instance
  rw [sphereArea_eq,ballVolume,Measure.real,Measure.real,Measure.addHaar_closedBall_eq_addHaar_ball]

def ballVectorKernel {d:ℕ} (x:Space d):Space d:=
  (rieszConstant d / ‖x‖^(d+1)) • x

theorem ballVectorKernel_measurable (d:ℕ):Measurable (@ballVectorKernel d):=
  (measurable_const.div (continuous_norm.measurable.pow_const _)).smul measurable_id

theorem ballVectorKernel_coord {d:ℕ} (x:Space d) (i:Fin d):
    (ballVectorKernel x) i=(classicalKernel i x).re:=by
  unfold ballVectorKernel classicalKernel rieszConstant
  rw [PiLp.smul_apply,smul_eq_mul,Complex.ofReal_re]
  ring

theorem ballVectorKernel_norm_bound {d:ℕ} {δ:ℝ} (hδ:0<δ) (x:Space d) (hx:δ≤‖x‖):
    ‖ballVectorKernel x‖≤ rieszConstant d/δ^d:=by
  have hx0:0<‖x‖:=hδ.trans_le hx
  unfold ballVectorKernel
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (div_nonneg (rieszConstant_pos d).le (by positivity)),pow_succ]
  have H:rieszConstant d/(‖x‖^d*‖x‖)*‖x‖=rieszConstant d/‖x‖^d:=by field_simp [hx0.ne'] <;> ring
  rw [H]
  exact div_le_div_of_nonneg_left (rieszConstant_pos d).le (pow_pos hδ _) (pow_le_pow_left₀ hδ.le hx _)

def ballPhysical {d:ℕ} (Q:Space d→Space d) (x:Space d):ℝ:=
  ∫ y,⟪Q y,ballVectorKernel (x-y)⟫_ℝ

theorem ballPhysical_measurable {d:ℕ} {Q:Space d→Space d} (hQ:Measurable Q):Measurable (ballPhysical Q):=by
  unfold ballPhysical
  exact ((hQ.comp measurable_snd).inner ((ballVectorKernel_measurable d).comp (measurable_fst.sub measurable_snd))).stronglyMeasurable.integral_prod_right'.measurable

theorem ballPhysical_integrand {d:ℕ} {Q:Space d→Space d} (hQ:Measurable Q) (hI:Integrable Q)
    {δ:ℝ} (hδ:0<δ) (x:Space d) (hsep:∀ y,Q y≠0→δ≤‖x-y‖):
    Integrable (fun y=>⟪Q y,ballVectorKernel (x-y)⟫_ℝ):=by
  apply (hI.norm.mul_const (rieszConstant d/δ^d)).mono'
    (hQ.inner ((ballVectorKernel_measurable d).comp (measurable_const.sub measurable_id))).aestronglyMeasurable
  exact Eventually.of_forall fun y=>by
    by_cases hy:Q y=0
    · simp [hy]
    · rw [Real.norm_eq_abs]
      exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (ballVectorKernel_norm_bound hδ _ (hsep y hy)) (norm_nonneg _))

def ballAngular {d:ℕ} (Q:Space d→Space d) (s ρ:ℝ) (u:UnitSphere d):ℝ:=
  ∫ v:UnitSphere d,⟪Q (s • v.1),sphereDBoundedMap d ρ (u,v)-sphereDBoundedMap d 0 (u,v)⟫_ℝ ∂sphereProb d

theorem ballAngular_measurable {d:ℕ} (hd:0< d) {Q:Space d→Space d} (hQ:Measurable Q):
    Measurable (fun p:(ℝ×ℝ)×UnitSphere d=>ballAngular Q p.1.1 p.1.2 p.2):=by
  letI:IsProbabilityMeasure (sphereProb d):=sphereProb_probability hd
  letI:IsFiniteMeasure (sphereProb d):=⟨(sphereProb_univ hd).trans_lt ENNReal.one_lt_top⟩
  letI:SFinite (sphereProb d):=inferInstance
  let f:=fun p:((ℝ×ℝ)×UnitSphere d)×UnitSphere d=>Q (p.1.1.1 • p.2.1)
  let K:=fun p:((ℝ×ℝ)×UnitSphere d)×UnitSphere d=>
    sphereDBoundedMap d p.1.1.2 (p.1.2,p.2)-sphereDBoundedMap d 0 (p.1.2,p.2)
  have hF:Measurable f:=hQ.comp ((measurable_fst.comp (measurable_fst.comp measurable_fst)).smul (measurable_subtype_coe.comp measurable_snd))
  have hK:Continuous K:=by
    unfold K
    have hA:Continuous (fun p:((ℝ×ℝ)×UnitSphere d)×UnitSphere d=>p.1.1.2):=continuous_snd.comp (continuous_fst.comp continuous_fst)
    have hB:Continuous (fun p:((ℝ×ℝ)×UnitSphere d)×UnitSphere d=>(p.1.2,p.2)):=(continuous_snd.comp continuous_fst).prodMk continuous_snd
    exact (continuous_eval.comp (((sphereDBoundedMap_cont d).comp hA).prodMk hB)).sub (continuous_eval.comp (continuous_const.prodMk hB))
  exact ((hF.inner hK.measurable).stronglyMeasurable.integral_prod_right' (ν:=sphereProb d)).measurable

def ballAngularAbs {d:ℕ} (Q:Space d→Space d) (s ρ:ℝ):ℝ≥0∞:=
  ∫⁻ u:UnitSphere d,ENNReal.ofReal |ballAngular Q s ρ u| ∂sphereProb d

theorem ballAngularAbs_measurable {d:ℕ} (hd:0< d) {Q:Space d→Space d} (hQ:Measurable Q):
    Measurable (fun p:ℝ×ℝ=>ballAngularAbs Q p.1 p.2):=by
  letI:IsProbabilityMeasure (sphereProb d):=sphereProb_probability hd
  letI:IsFiniteMeasure (sphereProb d):=⟨(sphereProb_univ hd).trans_lt ENNReal.one_lt_top⟩
  letI:SFinite (sphereProb d):=inferInstance
  exact ((ballAngular_measurable hd hQ).abs.ennreal_ofReal).lintegral_prod_right' (ν:=sphereProb d)

theorem sphereLp_norm_sq {d:ℕ} (q:SphereVectorL2 d):‖q‖^2=∫ v,‖q v‖^2 ∂sphereProb d:=by
  rw [←real_inner_self_eq_norm_sq,L2.inner_def]
  apply integral_congr_ae
  exact Eventually.of_forall fun v=>real_inner_self_eq_norm_sq (q v)

theorem sphereScalarLp_norm_sq {d:ℕ} (q:SphereL2 d):‖q‖^2=∫ v,‖q v‖^2 ∂sphereProb d:=by
  rw [←real_inner_self_eq_norm_sq,L2.inner_def]
  apply integral_congr_ae
  exact Eventually.of_forall fun v=>real_inner_self_eq_norm_sq (q v)

theorem sphereScalarLp_L1 {d:ℕ} (hd:0< d) (q:SphereL2 d):
    (∫⁻ v,ENNReal.ofReal ‖q v‖ ∂sphereProb d)≤ ENNReal.ofReal ‖q‖:=by
  letI:IsProbabilityMeasure (sphereProb d):=sphereProb_probability hd
  letI:IsFiniteMeasure (sphereProb d):=⟨(sphereProb_univ hd).trans_lt ENNReal.one_lt_top⟩
  letI:SFinite (sphereProb d):=inferInstance
  have hI:Integrable (fun v=>q v) (sphereProb d):=(Lp.memLp q).integrable (by norm_num)
  have H:=integral_mul_norm_le_Lp_mul_Lq (μ:=sphereProb d) Real.HolderConjugate.two_two (show MemLp (fun v=>q v) (ENNReal.ofReal 2) (sphereProb d) by simpa only [ENNReal.ofReal_ofNat] using Lp.memLp q)
      (show MemLp (fun _:UnitSphere d=>(1:ℝ)) (ENNReal.ofReal 2) (sphereProb d) from memLp_const _)
  simp only [norm_one,mul_one,Real.one_rpow,integral_const,probReal_univ,smul_eq_mul,one_mul] at H
  simp only [Real.rpow_two,norm_one,one_pow,mul_one,Real.one_rpow] at H
  rw [←sphereScalarLp_norm_sq,←Real.sqrt_eq_rpow,Real.sqrt_sq (norm_nonneg _)] at H
  simp_rw [ofReal_norm]
  rw [←ofReal_integral_norm_eq_lintegral_eNorm hI]
  simpa only [ofReal_norm] using ENNReal.ofReal_le_ofReal H

theorem ballAngularAbs_L2 {d:ℕ} [Fact (0< d)] {Q:Space d→Space d} {s:ℝ}
    (q:SphereVectorL2 d) (hq:∀ᵐ v∂sphereProb d,q v=Q (s • v.1)) (ρ:ℝ):
    ballAngularAbs Q s ρ≤ ENNReal.ofReal ‖sphereKernelLp (sphereDBoundedMap d ρ) q-sphereKernelLp (sphereDBoundedMap d 0) q‖:=by
  letI:IsProbabilityMeasure (sphereProb d):=sphereProb_probability Fact.out
  let A:=sphereKernelLp (sphereDBoundedMap d ρ) q
  let B:=sphereKernelLp (sphereDBoundedMap d 0) q
  have hEq:∀ u:UnitSphere d,ballAngular Q s ρ u=sphereKernelOutput (sphereDBoundedMap d ρ) q u-sphereKernelOutput (sphereDBoundedMap d 0) q u:=by
    intro u
    unfold ballAngular
    rw [sphereKernelOutput_eq,sphereKernelOutput_eq]
    have h1:Integrable (fun v:UnitSphere d=>⟪q v,sphereDBoundedMap d ρ (u,v)⟫_ℝ) (sphereProb d):=by
      have h:=L2.integrable_inner (𝕜:=ℝ) q (sphereKernelMap (sphereDBoundedMap d ρ) u)
      apply h.congr
      filter_upwards [ContinuousMap.coeFn_toLp (p:=2) (𝕜:=ℝ) (sphereProb d) ((sphereDBoundedMap d ρ).curry u)] with v hv
      change (sphereKernelMap (sphereDBoundedMap d ρ) u) v=(sphereDBoundedMap d ρ) (u,v) at hv
      rw [hv]
    have h0:Integrable (fun v:UnitSphere d=>⟪q v,sphereDBoundedMap d 0 (u,v)⟫_ℝ) (sphereProb d):=by
      have h:=L2.integrable_inner (𝕜:=ℝ) q (sphereKernelMap (sphereDBoundedMap d 0) u)
      apply h.congr
      filter_upwards [ContinuousMap.coeFn_toLp (p:=2) (𝕜:=ℝ) (sphereProb d) ((sphereDBoundedMap d 0).curry u)] with v hv
      change (sphereKernelMap (sphereDBoundedMap d 0) u) v=(sphereDBoundedMap d 0) (u,v) at hv
      rw [hv]
    rw [←integral_sub h1 h0]
    apply integral_congr_ae
    filter_upwards [hq] with v hv
    rw [←hv,inner_sub_right]
  have hAE:∀ᵐ u∂sphereProb d,ballAngular Q s ρ u=(A-B) u:=by
    filter_upwards [Lp.coeFn_sub A B,ContinuousMap.coeFn_toLp (p:=2) (𝕜:=ℝ) (sphereProb d) (sphereKernelOutput (sphereDBoundedMap d ρ) q),
      ContinuousMap.coeFn_toLp (p:=2) (𝕜:=ℝ) (sphereProb d) (sphereKernelOutput (sphereDBoundedMap d 0) q)] with u hu hA hB
    change A u=sphereKernelOutput (sphereDBoundedMap d ρ) q u at hA
    change B u=sphereKernelOutput (sphereDBoundedMap d 0) q u at hB
    rw [hEq,hu,Pi.sub_apply,hA,hB]
  unfold ballAngularAbs
  calc
    _=∫⁻ u:UnitSphere d,ENNReal.ofReal ‖(A-B) u‖ ∂sphereProb d:=lintegral_congr_ae (hAE.mono fun u hu=>by dsimp only;rw [hu,Real.norm_eq_abs])
    _≤_:=sphereScalarLp_L1 Fact.out _

end
end R248.Actual

end

/-! ## R248.ActualBallAffineExterior -/

@[expose] public section
namespace R248.Actual
open MeasureTheory Set Filter Real Finset Complex Metric
open scoped ENNReal Topology Classical RealInnerProductSpace InnerProductSpace
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000

def physicalBallExterior (d:ℕ):Set (Space d):=(closedBall (0:Space d) (1+1/(d:ℝ)))ᶜ
lemma physicalBallExterior_measurable (d:ℕ):MeasurableSet (physicalBallExterior d):=measurableSet_closedBall.compl

lemma affine_ball_exterior_membership {d:ℕ} (c:Space d) {r:ℝ} (hr:0< r) (x:Space d):
    c+r • x∉geometricRegion .ball c (r*(1+1/(d:ℝ))) ↔ x∈physicalBallExterior d:=by
  change ¬dist (c+r • x) c≤ r*(1+1/(d:ℝ)) ↔ ¬dist x (0:Space d)≤1+1/(d:ℝ)
  rw [dist_eq_norm,dist_zero_right,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos hr,mul_le_mul_iff_of_pos_left hr]

theorem normalized_ball_affine_exterior_lintegral {d:ℕ}
    (f:Fin d→Space d→ℂ) (hf:∀ i,Measurable (f i)) (c:Space d) {r:ℝ} (hr:0< r):
    ∫⁻ x in (geometricRegion .ball c (r*(1+1/(d:ℝ))))ᶜ,ENNReal.ofReal
        ‖∑ i,convolution (classicalKernel i) (f i) x‖=
      ∫⁻ x in physicalBallExterior d,ENNReal.ofReal
        ‖∑ i,convolution (classicalKernel i) (affineScaled (f i) c r) x‖:=by
  let T:=geometricRegion .ball c (r*(1+1/(d:ℝ)))
  let H:=fun x:Space d=>ENNReal.ofReal ‖∑ i:Fin d,convolution (classicalKernel i) (f i) x‖
  have hm:Measurable H:=(Finset.measurable_sum _ (fun i _=>convolution_measurable_actual (classicalKernel_measurable i) (hf i))).norm.ennreal_ofReal
  have hT:MeasurableSet T:=(geometricRegion_closed .ball c _).measurableSet
  have Hm:Measurable (Tᶜ.indicator H):=hm.indicator hT.compl
  have hAff:=affine_lintegral (Tᶜ.indicator H) Hm c hr
  have hEq:∀ x:Space d,
       (physicalBallExterior d).indicator
        (fun y=>ENNReal.ofReal ‖∑ i:Fin d,convolution (classicalKernel i) (affineScaled (f i) c r) y‖) x=
      ENNReal.ofReal (r^d)*((Tᶜ.indicator H) (c+r • x)):=by
    intro x
    have Ht:=affine_ball_exterior_membership c hr x
    by_cases hx:x∈physicalBallExterior d
    · have hx':c+r • x∈Tᶜ:=Ht.mpr hx
      simp only [indicator_of_mem hx,indicator_of_mem hx']
      have he:∀ i:Fin d,convolution (classicalKernel i) (affineScaled (f i) c r) x=
          (r^d:ℝ) • convolution (classicalKernel i) (f i) (c+r • x):=fun i=>convolution_affine_scaled i (f i) c x hr
      simp_rw [he,←Finset.smul_sum,norm_smul,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg hr.le _),ENNReal.ofReal_mul (pow_nonneg hr.le _)]
      rfl
    · have hx':c+r • x∉Tᶜ:=fun h=>hx (Ht.mp h)
      simp [hx,hx']
  rw [←lintegral_indicator hT.compl,←lintegral_indicator (physicalBallExterior_measurable d)]
  change (∫⁻ x,Tᶜ.indicator H x)=_
  have Hcomp:Measurable (fun x:Space d=>(Tᶜ.indicator H) (c+r • x)):=Hm.comp ((measurable_id.const_smul r).const_add c)
  simp_rw [hEq]
  rw [lintegral_const_mul _ Hcomp,hAff,←mul_assoc]
  rw [←ENNReal.ofReal_mul (pow_nonneg hr.le _),mul_inv_cancel₀ (pow_ne_zero _ hr.ne'),ENNReal.ofReal_one,one_mul]

lemma ball_unit_separation {d:ℕ} (hd:0< d) {x:Space d} (hx:x∈physicalBallExterior d)
    {y:Space d} (hy:‖y‖≤1):1/(d:ℝ)≤‖x-y‖:=by
  have hx':1+1/(d:ℝ)<‖x‖:=by
    exact lt_of_not_ge (fun h=>hx (by simpa [physicalBallExterior,mem_closedBall,dist_eq_norm] using h))
  have h:=norm_sub_norm_le x y
  linarith

def ballRealComponent {d:ℕ} (Q:Space d→Space d) (i:Fin d) (y:Space d):ℂ:=(Q y i:ℂ)
lemma ballRealComponent_measurable {d:ℕ} {Q:Space d→Space d} (hQ:Measurable Q) (i:Fin d):
    Measurable (ballRealComponent Q i):=Complex.continuous_ofReal.measurable.comp ((EuclideanSpace.proj i).continuous.measurable.comp hQ)
lemma ballRealComponent_integrable {d:ℕ} {Q:Space d→Space d} (hQ:Measurable Q) (hi:Integrable Q) (i:Fin d):
    Integrable (ballRealComponent Q i):=by
  apply hi.norm.mono' (ballRealComponent_measurable hQ i).aestronglyMeasurable
  exact Eventually.of_forall (fun y=>by simpa [ballRealComponent,Complex.norm_real] using PiLp.norm_apply_le (Q y) i)

lemma ballRealComponent_separated {d:ℕ} (hd:0< d) {Q:Space d→Space d}
    (hSupp:∀ y,1<‖y‖→Q y=0) {x:Space d} (hx:x∈physicalBallExterior d) (i:Fin d):
    ∀ y,ballRealComponent Q i y≠0→1/(d:ℝ)≤‖x-y‖:=by
  intro y hy
  have hy1:‖y‖≤1:=le_of_not_gt (fun h=>hy (by unfold ballRealComponent;rw [hSupp y h];rfl))
  exact ball_unit_separation hd hx hy1

/-- The actual real physical vector convolution equals the sum of the
genuine scalar complex-kernel convolutions on the separated exterior. -/
lemma ballPhysical_eq_classical_sum {d:ℕ} (hd:0< d) {Q:Space d→Space d}
    (hQ:Measurable Q) (hI:Integrable Q) (hSupp:∀ y,1<‖y‖→Q y=0)
    (x:Space d) (hx:x∈physicalBallExterior d):
    (ballPhysical Q x:ℂ)=∑ i:Fin d,convolution (classicalKernel i) (ballRealComponent Q i) x:=by
  have hIntegrable (i:Fin d):Integrable (fun y=>classicalKernel i (x-y)*ballRealComponent Q i y):=
    classical_convolution_integrand (ballRealComponent_integrable hQ hI i)
      (ballRealComponent_measurable hQ i) i x (by positivity) (ballRealComponent_separated hd hSupp hx i)
  have hSum:∀ y:Space d,((⟪Q y,ballVectorKernel (x-y)⟫_ℝ:ℝ):ℂ)=
    ∑ i:Fin d,classicalKernel i (x-y)*ballRealComponent Q i y:=by
    intro y
    rw [PiLp.inner_apply]
    push_cast
    apply Finset.sum_congr rfl
    intro i hi
    rw [RCLike.inner_apply,ballVectorKernel_coord]
    have hReal:((classicalKernel i (x-y)).re:ℂ)=classicalKernel i (x-y):=by
      unfold classicalKernel
      exact Complex.ofReal_re _ ▸ rfl
    unfold ballRealComponent
    simp only [RCLike.conj_to_real,Complex.ofReal_mul]
    rw [hReal]
  unfold ballPhysical
  rw [←integral_complex_ofReal]
  simp_rw [hSum]
  rw [integral_finsetSum _ (fun i _=>hIntegrable i)]
  simp_rw [convolution_commute_source]

lemma ball_complex_sum_split {d:ℕ} (hd:0< d) {Qr Qi:Space d→Space d}
    (hQr:Measurable Qr) (hQi:Measurable Qi) (hIr:Integrable Qr) (hIi:Integrable Qi)
    (hSr:∀ y,1<‖y‖→Qr y=0) (hSi:∀ y,1<‖y‖→Qi y=0)
    {f:Fin d→Space d→ℂ} {V:ℝ} (hV:0< V)
    (hf:∀ i y,f i y=(V⁻¹:ℝ) • (ballRealComponent Qr i y+Complex.I*ballRealComponent Qi i y))
    (x:Space d) (hx:x∈physicalBallExterior d):
    ‖∑ i:Fin d,convolution (classicalKernel i) (f i) x‖≤ V⁻¹*(|ballPhysical Qr x|+|ballPhysical Qi x|):=by
  have hIR (i:Fin d):Integrable (fun y=>classicalKernel i (x-y)*ballRealComponent Qr i y):=
    classical_convolution_integrand (ballRealComponent_integrable hQr hIr i) (ballRealComponent_measurable hQr i)
      i x (by positivity) (ballRealComponent_separated hd hSr hx i)
  have hII (i:Fin d):Integrable (fun y=>classicalKernel i (x-y)*ballRealComponent Qi i y):=
    classical_convolution_integrand (ballRealComponent_integrable hQi hIi i) (ballRealComponent_measurable hQi i)
      i x (by positivity) (ballRealComponent_separated hd hSi hx i)
  have hEq:∀ i:Fin d,convolution (classicalKernel i) (f i) x=
      (V⁻¹:ℝ) • (convolution (classicalKernel i) (ballRealComponent Qr i) x+
        Complex.I*convolution (classicalKernel i) (ballRealComponent Qi i) x):=by
    intro i
    simp_rw [convolution_commute_source,hf]
    have hE:∀ y:Space d,classicalKernel i (x-y)*((V⁻¹:ℝ) • (ballRealComponent Qr i y+Complex.I*ballRealComponent Qi i y))=
        (V⁻¹:ℝ) • ((classicalKernel i (x-y)*ballRealComponent Qr i y)+Complex.I*(classicalKernel i (x-y)*ballRealComponent Qi i y)):=by
      intro y
      simp [Complex.real_smul]
      ring
    simp_rw [hE,integral_smul]
    rw [integral_add (hIR i) ((hII i).const_mul _),integral_const_mul]
  simp_rw [hEq,←Finset.smul_sum,Finset.sum_add_distrib,←Finset.mul_sum]
  rw [←ballPhysical_eq_classical_sum hd hQr hIr hSr x hx,←ballPhysical_eq_classical_sum hd hQi hIi hSi x hx,norm_smul,
    Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hV.le)]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hV.le)
  exact (norm_add_le _ _).trans_eq (by rw [norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs])

-- Auxiliary axiom audit in scripts/auxiliary.json
-- Auxiliary axiom audit in scripts/auxiliary.json
end
end R248.Actual

end

/-! ## R248.ActualBallAtomNormalize -/

@[expose] public section

/-! Genuine centered ball atoms and affine normalization, with
the actual complex data split into physical real vector fields. -/
namespace R248.Actual
open Real MeasureTheory Filter Set Metric Finset Complex
open scoped ENNReal Topology Classical RealInnerProductSpace InnerProductSpace
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 10000

theorem ballRegion_volume_real {d:ℕ} (hd:0< d) (c:Space d) {r:ℝ} (hr:0< r):
    regionVolume (geometricRegion .ball c r)=r^d*ballVolume d:=by
  change (volume (closedBall c r)).toReal=_
  rw [Measure.addHaar_closedBall volume c hr.le,finrank_euclideanSpace_fin,ENNReal.toReal_mul,ENNReal.toReal_ofReal (pow_nonneg hr.le _)]
  letI:Nontrivial (Space d):=by
    haveI:Nonempty (Fin d):=Fin.pos_iff_nonempty.mp hd
    infer_instance
  unfold ballVolume Measure.real
  rw [Measure.addHaar_closedBall_eq_addHaar_ball]

theorem affine_ball_membership {d:ℕ} (c:Space d) {r R:ℝ} (hr:0< r) (x:Space d):
    c+r • x∈geometricRegion .ball c (r*R) ↔ x∈closedBall (0:Space d) R:=by
  change c+r • x∈closedBall c (r*R) ↔ x∈closedBall 0 R
  rw [mem_closedBall,mem_closedBall,dist_eq_norm,dist_zero_right,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos hr,mul_le_mul_iff_of_pos_left hr]

def ballAtomComponent {d:ℕ} (c:Space d) (r:ℝ) (A:Fin d→L2Space d) (L:ℂ→L[ℝ]ℝ) (i:Fin d) (x:Space d):ℝ:=
  (ballVolume d*r^d)*L (atomRep (geometricRegion .ball c r) (A i) (c+r • x))

def ballAtomQ {d:ℕ} (c:Space d) (r:ℝ) (A:Fin d→L2Space d) (L:ℂ→L[ℝ]ℝ) (x:Space d):Space d:=
  (heatCoordEquiv d).symm (fun i=>ballAtomComponent c r A L i x)

theorem ballAtomQ_apply {d:ℕ} (c:Space d) (r:ℝ) (A:Fin d→L2Space d) (L:ℂ→L[ℝ]ℝ) (x:Space d) (i:Fin d):
    ballAtomQ c r A L x i=ballAtomComponent c r A L i x:=rfl

theorem ballAtomComponent_actual {d:ℕ} (hd:0< d) (c:Space d) {r:ℝ} (hr:0< r)
    {A:Fin d→L2Space d} (hA:IsBMOAtom (geometricRegion .ball c r) A)
    (L:ℂ→L[ℝ]ℝ) (hL:∀ z,|L z| ≤ ‖z‖):
    (∀ i,Measurable (ballAtomComponent c r A L i)) ∧
    (∀ i,Integrable (ballAtomComponent c r A L i)) ∧
    (∀ i,Integrable (fun x=>(ballAtomComponent c r A L i x)^2)) ∧
    (∀ i,∫ x,ballAtomComponent c r A L i x=0) ∧
    (∑ i,∫ x,(ballAtomComponent c r A L i x)^2)≤ ballVolume d:=by
  let S:=geometricRegion .ball c r
  let f:=fun i:Fin d=>fun x=>L (atomRep S (A i) x)
  let q:=ballAtomComponent c r A L
  let V:=ballVolume d
  let B:=V*r^d
  have hV:0< V:=ballVolume_pos hd
  have hB:0< B:=mul_pos hV (pow_pos hr _)
  have hS:MeasurableSet S:=(geometricRegion_closed .ball c r).measurableSet
  have hp:=region_volume_pos_finite .ball c r hr
  have hf:∀ i:Fin d,Measurable (f i):=fun i=>L.continuous.measurable.comp (atomRep_measurable hS (A i))
  have hI (i:Fin d):Integrable (f i):=L.integrable_comp (atomRep_integrable hS hp.2 hA i)
  have hA2 (i:Fin d):Integrable (fun x=>‖atomRep S (A i) x‖^2):=
    (l2_norm_sq_integrable (A i)).congr ((atomRep_ae hA i).symm.mono (fun x h=>congrArg (fun z:ℂ=>‖z‖^2) h))
  have hf2 (i:Fin d):Integrable (fun x=>(f i x)^2):=by
    apply (hA2 i).mono' ((hf i).pow_const (2:ℕ)).aestronglyMeasurable
    exact Eventually.of_forall fun x=>by
      rw [Real.norm_of_nonneg (sq_nonneg _),←sq_abs (f i x)]
      exact pow_le_pow_left₀ (abs_nonneg _) (hL _) 2
  have hZ:∀ i:Fin d,∫ x,f i x=0:=by
    intro i
    unfold f
    rw [L.integral_comp_comm (atomRep_integrable hS hp.2 hA i),atomRep_integral_zero hS hA i,map_zero]
  have hq:∀ i x,q i x=B*f i (c+r • x):=fun i x=>rfl
  refine ⟨fun i=>((hf i).comp ((measurable_id.const_smul r).const_add c)).const_mul B,
    fun i=>(affine_integrable (hI i) c hr).const_mul B,?_,?_,?_⟩
  · intro i
    apply ((affine_integrable (hf2 i) c hr).const_mul (B^2)).congr
    exact Eventually.of_forall fun x=>by
      change B^2*(f i (c+r • x))^2=(q i x)^2
      rw [hq];ring
  · intro i
    change (∫ x,q i x)=0
    simp_rw [hq,integral_const_mul,affine_integral (f i) c hr,hZ,smul_zero,mul_zero]
  · have hEn:∀ i:Fin d,(∫ x,(f i x)^2)≤‖A i‖^2:=by
      intro i
      rw [l2_norm_sq_integral]
      calc
        _≤∫ x,‖atomRep S (A i) x‖^2:=integral_mono (hf2 i) (hA2 i)
          (fun x=>by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hL (atomRep S (A i) x)) 2)
        _=_:=integral_congr_ae ((atomRep_ae hA i).mono (fun x h=>congrArg (fun z:ℂ=>‖z‖^2) h))
    have hE:∀ i:Fin d,(∫ x,(q i x)^2)=V*B*(∫ x,(f i x)^2):=by
      intro i
      simp_rw [hq,mul_pow,integral_const_mul,affine_integral (fun x=>(f i x)^2) c hr,smul_eq_mul]
      unfold B
      field_simp [hr.ne'] <;> ring
    change (∑ i,∫ x,(q i x)^2)≤ V
    simp_rw [hE,←Finset.mul_sum]
    have hSum:=hA.2.2
    rw [ballRegion_volume_real hd c hr,show r^d*ballVolume d=B by unfold B V;ring] at hSum
    calc
      _≤ V*B*∑ i,‖A i‖^2:=mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _=>hEn i) (by positivity)
      _≤ V*B*B⁻¹:=mul_le_mul_of_nonneg_left hSum (by positivity)
      _=V:=by rw [mul_assoc,mul_inv_cancel₀ hB.ne',mul_one]

theorem ballAtomQ_actual {d:ℕ} (hd:0< d) (c:Space d) {r:ℝ} (hr:0< r)
    {A:Fin d→L2Space d} (hA:IsBMOAtom (geometricRegion .ball c r) A)
    (L:ℂ→L[ℝ]ℝ) (hL:∀ z,|L z| ≤ ‖z‖):
    let Q:=ballAtomQ c r A L
    Measurable Q ∧ Integrable Q ∧ Integrable (fun x=>‖Q x‖^2) ∧
      (∫ x,‖Q x‖^2)≤ ballVolume d ∧
      (∀ x,1<‖x‖→Q x=0) ∧ (∀ w:Space d,∫ y,⟪Q y,w⟫_ℝ=0):=by
  let Q:=ballAtomQ c r A L
  let q:=ballAtomComponent c r A L
  obtain ⟨hqm,hqi,hq2,hqz,hqE⟩:=ballAtomComponent_actual hd c hr hA L hL
  have hM:Measurable Q:= (heatCoordEquiv d).symm.measurable.comp (measurable_pi_iff.mpr hqm)
  have hS:∀ x,1<‖x‖→Q x=0:=by
    intro x hx
    have hOut:c+r • x∉geometricRegion .ball c r:=by
      intro h
      have H: c+r • x∈geometricRegion .ball c (r*1):=by simpa only [mul_one] using h
      have HH: x∈closedBall (0:Space d) 1:=(affine_ball_membership c hr x).mp H
      exact (not_le_of_gt hx) (by simpa [mem_closedBall,dist_eq_norm] using HH)
    apply PiLp.ext
    intro i
    change ballAtomQ c r A L x i=0
    rw [ballAtomQ_apply,ballAtomComponent,atomRep,indicator_of_notMem hOut,map_zero,mul_zero]
  have hE:∀ x:Space d,‖Q x‖^2=∑ i,(q i x)^2:=by
    intro x
    simpa only [Q,q,ballAtomQ_apply,Real.norm_eq_abs,sq_abs] using PiLp.norm_sq_eq_of_L2 (fun _:Fin d=>ℝ) (Q x)
  have hSq:Integrable (fun x=>‖Q x‖^2):=(integrable_finsetSum _ (fun i _=>hq2 i)).congr
    (Eventually.of_forall fun x=>(hE x).symm)
  have hB:(∫ x,‖Q x‖^2)≤ ballVolume d:=by
    simp_rw [hE]
    change (∫ x,∑ i:Fin d,(ballAtomComponent c r A L i x)^2)≤_
    rw [integral_finsetSum _ (fun i _=>hq2 i)]
    exact hqE
  have hLp:MemLp Q 2 volume:=(memLp_two_iff_integrable_sq_norm hM.aestronglyMeasurable).mpr hSq
  let S:=closedBall (0:Space d) 1
  letI:IsFiniteMeasure (volume.restrict S:Measure (Space d)):=⟨by rw [Measure.restrict_apply_univ];exact (isCompact_closedBall _ _).measure_lt_top⟩
  have hQI:IntegrableOn Q S:=(hLp.restrict S).integrable (by norm_num)
  have hQI':Integrable (S.indicator Q):=(integrable_indicator_iff measurableSet_closedBall).mpr hQI
  have hI:Integrable Q:=hQI'.congr (Eventually.of_forall fun x=>by
    by_cases h:x∈S
    · rw [indicator_of_mem h]
    · rw [indicator_of_notMem h,hS x (lt_of_not_ge (fun H=>h (by simpa [S,mem_closedBall,dist_eq_norm] using H)))])
  have hZ:∀ w:Space d,∫ y,⟪Q y,w⟫_ℝ=0:=by
    intro w
    have he:∀ y:Space d,⟪Q y,w⟫_ℝ=∑ i:Fin d,q i y*w i:=by
      intro y;rw [PiLp.inner_apply]
      apply Finset.sum_congr rfl
      intro i hi
      change ⟪ballAtomQ c r A L y i,w i⟫_ℝ=ballAtomComponent c r A L i y*w i
      rw [ballAtomQ_apply,RCLike.inner_apply]
      simp [mul_comm]
    simp_rw [he]
    change (∫ y,∑ i:Fin d,ballAtomComponent c r A L i y*w i)=0
    rw [integral_finsetSum _ (fun i _=>(hqi i).mul_const _)]
    simp_rw [integral_mul_const,hqz,zero_mul]
    simp
  exact ⟨hM,hI,hSq,hB,hS,hZ⟩

end
end R248.Actual

end

/-! ## R248.ActualSphereTauUpper -/

@[expose] public section
namespace R248.Actual
open Set Filter MeasureTheory
open R248.ActualSphereScalar
open scoped ENNReal Topology
noncomputable section
set_option maxHeartbeats 1000000

lemma sphereGeom_degree {r:ℝ} (hr:0< r) (hr1:r<1) (l:ℕ):
    (l:ℝ)*r^(l-1)≤(1-r)⁻¹:=by
  induction l with
  | zero=>simp;exact hr1.le
  | succ k ih=>
    by_cases hk:k=0
    · simp [hk];exact (le_inv_comm₀ (by norm_num) (sub_pos.mpr hr1)).mpr (by norm_num;linarith)
    have hpow:r^k=r^(k-1)*r:=by rw [←pow_succ,show k-1+1=k by omega]
    have h1:r^k≤1:=pow_le_one₀ hr.le hr1.le
    rw [Nat.succ_sub_one,Nat.cast_succ]
    calc
      _= (k:ℝ)*r^(k-1)*r+r^k:=by rw [hpow];ring
      _≤(1-r)⁻¹*r+1:=add_le_add (mul_le_mul_of_nonneg_right ih hr.le) h1
      _=(1-r)⁻¹:=by field_simp [ne_of_gt (sub_pos.mpr hr1)] <;> ring

lemma sphereGeom_degree_small {r:ℝ} (hr:0< r) (hr1:r≤1/2) {l:ℕ} (hl:2≤ l):
    (l:ℝ)*r^(l-1)≤4*r:=by
  have H:∀ k:ℕ,((k:ℝ)+2)*r^k≤4:=by
    intro k
    induction k with
    | zero=>norm_num
    | succ k ih=>
      rw [Nat.cast_succ,pow_succ]
      have h:(k:ℝ)+1+2≤2*((k:ℝ)+2):=by linarith
      calc
        _≤(2*((k:ℝ)+2))*(r^k*r):=mul_le_mul_of_nonneg_right h (by positivity)
        _=(((k:ℝ)+2)*r^k)*(2*r):=by ring
        _≤4*1:=mul_le_mul ih (by linarith) (by positivity) (by norm_num)
        _=4:=by ring
  obtain ⟨k,hk⟩:=Nat.exists_eq_add_of_le hl
  subst l
  rw [show 2+k-1=k+1 by omega,Nat.cast_add,pow_succ]
  have h:=mul_le_mul_of_nonneg_right (H k) hr.le
  push_cast
  convert! h using 1 <;> ring

lemma sphereBetaDr_bound {r v:ℝ} (hr:0≤ r) (hr1:r<1) (hv:v∈Icc 0 1):
    0≤ sphereBetaWeightDr r v ∧ sphereBetaWeightDr r v≤(1-r)^(-(3/2:ℝ)):=by
  have hp:0<1-r:=sub_pos.mpr hr1
  have hh:1-r≤1-r^2*v:=by
    have H:=mul_le_mul_of_nonneg_left hv.2 (sq_nonneg r)
    nlinarith
  have hP:0<1-r^2*v:=hp.trans_le hh
  unfold sphereBetaWeightDr
  refine ⟨mul_nonneg (mul_nonneg hr hv.1) (Real.rpow_nonneg hP.le _),?_⟩
  have h:=Real.rpow_le_rpow_of_nonpos hp hh (by norm_num:-(3/2:ℝ)≤0)
  have hrv:r*v≤1:=(mul_le_mul_of_nonneg_left hv.2 hr).trans (by simpa using hr1.le)
  exact (mul_le_mul_of_nonneg_right hrv (Real.rpow_nonneg hP.le _) |>.trans_eq (one_mul _)).trans h

lemma sphereTauDr_integrable {d:ℕ} (hd:2≤ d) (l:ℕ) {r:ℝ} (hr:0≤ r) (hr1:r<1):
    Integrable (fun v=>((l:ℝ)*(r*v)^(l-1)*v*sphereBetaWeight r v+
      (r*v)^l*sphereBetaWeightDr r v)) (sphereBetaProb d):=by
  apply sphereBetaProb_integrable_contOn hd
  · exact (sphereTau_integrandDr_contOn l hr hr1).comp (continuous_const.prodMk continuous_id).continuousOn (fun v hv=>⟨⟨le_rfl,le_rfl⟩,hv⟩)
  · unfold sphereBetaWeight sphereBetaWeightDr
    fun_prop
lemma sphereTauIntegrand_integrable {d:ℕ} (hd:2≤ d) (l:ℕ) {r:ℝ} (hr:0≤ r) (hr1:r<1):
    Integrable (fun v=>sphereBetaWeight r v*(r*v)^l) (sphereBetaProb d):=
  sphereBetaProb_integrable_contOn hd ((sphereBetaWeight_contOn hr hr1).mul ((continuous_const.mul continuous_id).pow l).continuousOn)
    ((sphereBetaWeight_measurable r).mul ((measurable_const.mul measurable_id).pow_const l))

lemma sphereTauDr_large {d:ℕ} (hd:2≤ d) (l:ℕ) {r:ℝ} (hr:0< r) (hr1:r<1):
    0≤ sphereTauDr d l r ∧ sphereTauDr d l r≤2*(1-r)^(-(3/2:ℝ)):=by
  letI:=sphereBetaProb_probability hd
  have hi:=sphereTauDr_integrable hd l hr.le hr1
  unfold sphereTauDr
  have hnon:∀ v∈Icc (0:ℝ) 1,0≤(l:ℝ)*(r*v)^(l-1)*v*sphereBetaWeight r v+(r*v)^l*sphereBetaWeightDr r v:=by
    intro v hv
    have hW:=sphereBetaWeight_pos hr.le hr1 hv
    have hD:=(sphereBetaDr_bound hr.le hr1 hv).1
    exact add_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (mul_nonneg hr.le hv.1) _)) hv.1) hW.le)
      (mul_nonneg (pow_nonneg (mul_nonneg hr.le hv.1) _) hD)
  refine ⟨integral_nonneg_of_ae ((sphereBetaProb_ae_mem d).mono (fun v hv=>hnon v ⟨hv.1.le,hv.2.le⟩)),?_⟩
  calc
    _≤∫ v:ℝ,2*(1-r)^(-(3/2:ℝ)) ∂sphereBetaProb d:=by
      apply integral_mono_ae hi (integrable_const _)
      filter_upwards [sphereBetaProb_ae_mem d] with v hv
      have hv':v∈Icc (0:ℝ) 1:=⟨hv.1.le,hv.2.le⟩
      have hrv:r*v≤ r:=mul_le_of_le_one_right hr.le hv.2.le
      have hrv0:0≤ r*v:=mul_nonneg hr.le hv.1.le
      have hW:=sphereBetaWeight_le hr.le hr1 hv'
      have hW0:0≤ sphereBetaWeight r v:=(sphereBetaWeight_pos hr.le hr1 hv').le
      have hD:=sphereBetaDr_bound hr.le hr1 hv'
      have hG:=sphereGeom_degree hr hr1 l
      have hFirst:(l:ℝ)*(r*v)^(l-1)*v≤(1-r)⁻¹:=by
        calc
          _≤((l:ℝ)*r^(l-1))*1:=mul_le_mul
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hrv0 hrv _) (Nat.cast_nonneg _))
            hv.2.le hv.1.le (by positivity)
          _≤_:=by simpa using hG
      have hF:=mul_le_mul hFirst hW hW0 (inv_nonneg.mpr (sub_nonneg.mpr hr1.le))
      have hS:=mul_le_mul (pow_le_one₀ (n:=l) hrv0 (hrv.trans hr1.le)) hD.2 hD.1 (by norm_num: (0:ℝ)≤1)
      have hE:(1-r)⁻¹*(1-r)^(-(1/2:ℝ))=(1-r)^(-(3/2:ℝ)):=by
        rw [←Real.rpow_neg_one,←Real.rpow_add (sub_pos.mpr hr1)];norm_num
      rw [hE] at hF
      linarith
    _=_:=by simp

lemma sphereBetaWeight_small {r v:ℝ} (hr:0≤ r) (hr1:r≤1/2) (hv:v∈Icc 0 1):
    1≤ sphereBetaWeight r v ∧ sphereBetaWeight r v≤2 ∧
      |sphereBetaWeight r v-1|≤2*r^2 ∧ 0≤ sphereBetaWeightDr r v ∧ sphereBetaWeightDr r v≤8*r :=by
  have hrv:r^2*v≤ r^2:=mul_le_of_le_one_right (sq_nonneg _) hv.2
  have hX:3/4≤1-r^2*v:=by nlinarith
  have hX0:0<1-r^2*v:=by linarith
  let x:=Real.sqrt (1-r^2*v)
  have hx:0< x:=Real.sqrt_pos.mpr hX0
  have hx2:x^2=1-r^2*v:=Real.sq_sqrt hX0.le
  have hx1:1/2≤ x:=by nlinarith
  have hxU:x≤1:=by nlinarith [mul_nonneg (sq_nonneg r) hv.1]
  have hW:sphereBetaWeight r v=x⁻¹:=by
    unfold sphereBetaWeight x
    rw [Real.rpow_neg hX0.le,Real.sqrt_eq_rpow]
  have hDr:sphereBetaWeightDr r v=r*v*x⁻¹^3:=by
    unfold sphereBetaWeightDr x
    rw [Real.rpow_neg hX0.le,inv_pow,Real.sqrt_eq_rpow,←Real.rpow_mul_natCast hX0.le]
    norm_num
  rw [hW,hDr]
  have hi0:0≤ x⁻¹:=by positivity
  have hi: x⁻¹≤2:=(inv_le_comm₀ hx (by norm_num)).mpr (by norm_num;exact hx1)
  have hi1:1≤ x⁻¹:=(le_inv_comm₀ (by norm_num) hx).mpr (by simpa using hxU)
  have hdiff:0≤ x⁻¹-1:=by linarith
  have he:x⁻¹-1=r^2*v/(x*(1+x)):=by
    field_simp [hx.ne',show 1+x≠0 by positivity]
    nlinarith [hx2]
  refine ⟨hi1,hi,?_,mul_nonneg (mul_nonneg hr hv.1) (pow_nonneg hi0 3),?_⟩
  · rw [abs_of_nonneg hdiff,he]
    apply (div_le_iff₀ (mul_pos hx (by positivity))).mpr
    have hh:1/2≤ x*(1+x):=by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hh (sq_nonneg r)]
  · have hvp:r*v≤ r:=mul_le_of_le_one_right hr hv.2
    have H:=pow_le_pow_left₀ hi0 hi 3
    nlinarith [mul_le_mul hvp H (pow_nonneg hi0 3) hr]

lemma sphereTau_linear_moment_integrable {d:ℕ} (hd:2≤ d):
    Integrable (fun v:ℝ=>v) (sphereBetaProb d):=
  sphereBetaProb_integrable_contOn hd continuous_id.continuousOn measurable_id

lemma sphereTauDr_small {d:ℕ} (hd:2≤ d) (l:ℕ) {r:ℝ} (hr:0< r) (hr1:r≤1/2):
    |sphereTauDr d l r-(if l=1 then 1-1/(d:ℝ) else 0)|≤16*r:=by
  letI:=sphereBetaProb_probability hd
  have hlt:r<1:=by linarith
  have hi:=sphereTauDr_integrable hd l hr.le hlt
  let G:=fun v=>((l:ℝ)*(r*v)^(l-1)*v*sphereBetaWeight r v+(r*v)^l*sphereBetaWeightDr r v)
  let M:=fun v:ℝ=>if l=1 then v else 0
  have hMi:Integrable M (sphereBetaProb d):=by unfold M;split_ifs;exact sphereTau_linear_moment_integrable hd;exact integrable_zero _ _ _
  have hM:(∫ v,M v ∂sphereBetaProb d)=(if l=1 then 1-1/(d:ℝ) else 0):=by
    unfold M;split_ifs;exact sphereBetaProb_first_moment hd;simp
  rw [sphereTauDr,←hM,←integral_sub hi hMi]
  have hBound:∀ v∈Icc (0:ℝ) 1,|G v-M v|≤16*r:=by
    intro v hv
    obtain ⟨hw1,hw2,hw3,hD0,hD⟩:=sphereBetaWeight_small hr.le hr1 hv
    have hrv0:0≤ r*v:=mul_nonneg hr.le hv.1
    have hrv:r*v≤ r:=mul_le_of_le_one_right hr.le hv.2
    have hrv1:r*v≤1:=hrv.trans (by linarith)
    by_cases hl:l=1
    · subst l
      unfold G M
      simp only [Nat.cast_one,Nat.sub_self,pow_zero,mul_one,one_mul,pow_one,if_true]
      have he:v*sphereBetaWeight r v+r*v*sphereBetaWeightDr r v-v=
          v*(sphereBetaWeight r v-1)+(r*v)*sphereBetaWeightDr r v:=by ring
      rw [he,abs_of_nonneg (add_nonneg (mul_nonneg hv.1 (by linarith)) (mul_nonneg hrv0 hD0))]
      have hw:sphereBetaWeight r v-1≤2*r^2:=le_trans (le_abs_self _) hw3
      have hFirst:=mul_le_mul hv.2 hw (by linarith : 0≤ sphereBetaWeight r v-1) (by norm_num: (0:ℝ)≤1)
      have hSecond:=mul_le_mul hrv hD hD0 hr.le
      nlinarith
    · have hnon:0≤ G v:=by
        unfold G
        exact add_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hrv0 _)) hv.1) (by linarith)) (mul_nonneg (pow_nonneg hrv0 _) hD0)
      have hG':G v≤16*r:=by
        by_cases hz:l=0
        · simp [G,hz];linarith
        · have h2:2≤ l:=by omega
          have H:=sphereGeom_degree_small hr hr1 h2
          have hFirst:(l:ℝ)*(r*v)^(l-1)*v*sphereBetaWeight r v≤(4*r)*2:=by
            apply mul_le_mul _ hw2 (by linarith) (by positivity)
            exact (mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hrv0 hrv _) (Nat.cast_nonneg _)) hv.2 hv.1 (by positivity)).trans (by simpa using H)
          have hSecond:=mul_le_mul (pow_le_one₀ (n:=l) hrv0 hrv1) hD hD0 (by norm_num:(0:ℝ)≤1)
          unfold G
          linarith
      simpa [M,hl,abs_of_nonneg hnon] using hG'
  have H:=norm_integral_le_of_norm_le (μ:=sphereBetaProb d) (integrable_const (16*r)) (f:=fun v=>G v-M v)
    ((sphereBetaProb_ae_mem d).mono (fun v hv=>by rw [Real.norm_eq_abs];exact hBound v ⟨hv.1.le,hv.2.le⟩))
  simpa [Real.norm_eq_abs] using H

lemma sphereTau_div_small {d:ℕ} (hd:2≤ d) (l:ℕ) {r:ℝ} (hr:0< r) (hr1:r≤1/2) (hl:1≤ l):
    Real.sqrt (tangentialLambda d l)*|sphereTau d l r/r-(if l=1 then 1-1/(d:ℝ) else 0)|≤
      8*Real.sqrt (d:ℝ)*r:=by
  letI:=sphereBetaProb_probability hd
  have hlt:r<1:=by linarith
  have hS:Real.sqrt (tangentialLambda d l)≤ Real.sqrt (d:ℝ)*(l:ℝ):=by
    have hdR:2≤(d:ℝ):=by exact_mod_cast hd
    have hlR:1≤(l:ℝ):=by exact_mod_cast hl
    unfold tangentialLambda
    apply Real.sqrt_le_iff.mpr
    constructor
    · positivity
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    have hm:0≤(l:ℝ)*(((d:ℝ)-1)*((l:ℝ)-1)+1):=mul_nonneg (by positivity) (by nlinarith [mul_nonneg (show 0≤(d:ℝ)-1 by linarith) (sub_nonneg.mpr hlR)])
    nlinarith
  by_cases h1:l=1
  · subst l
    rw [if_pos rfl,sphereTau_beta_prob hd]
    have hV:=sphereTauIntegrand_integrable hd 1 hr.le hlt
    let F:=fun v=>sphereBetaWeight r v*v
    have hF:Integrable F (sphereBetaProb d):=by
      apply (hV.div_const r).congr
      exact Eventually.of_forall (fun v=>by unfold F;simp;field_simp [hr.ne'] <;> ring)
    have he:(∫ v,sphereBetaWeight r v*(r*v)^1 ∂sphereBetaProb d)/r=(∫ v,F v ∂sphereBetaProb d):=by
      rw [←integral_div]
      apply integral_congr_ae
      exact Eventually.of_forall (fun v=>by unfold F;simp;field_simp [hr.ne'] <;> ring)
    rw [he,←sphereBetaProb_first_moment hd,←integral_sub hF (sphereTau_linear_moment_integrable hd)]
    have H:=norm_integral_le_of_norm_le (μ:=sphereBetaProb d) (integrable_const (2*r^2)) (f:=fun v=>F v-v)
      ((sphereBetaProb_ae_mem d).mono (fun v hv=>by
        obtain ⟨hw1,hw2,hw3,_,_⟩:=sphereBetaWeight_small hr.le hr1 ⟨hv.1.le,hv.2.le⟩
        change |F v-v|≤2*r^2
        unfold F
        rw [show sphereBetaWeight r v*v-v=(sphereBetaWeight r v-1)*v by ring,abs_mul,abs_of_nonneg hv.1.le]
        exact (mul_le_mul hw3 hv.2.le hv.1.le (by positivity)).trans_eq (by ring)))
    simp [Real.norm_eq_abs] at H
    have hin:=mul_le_mul hS H (abs_nonneg _) (by positivity:0≤ Real.sqrt (d:ℝ)*(1:ℕ))
    push_cast at hin
    nlinarith [mul_nonneg (Real.sqrt_nonneg (d:ℝ)) (show 0≤ r-r^2 by nlinarith)]
  · rw [if_neg h1,sub_zero,abs_of_nonneg (div_nonneg (sphereTau_nonneg_le hd l hr.le hlt).1 hr.le)]
    have ht:(sphereTau d l r/r)≤2*r^(l-1):=by
      have hi:=sphereTauIntegrand_integrable hd l hr.le hlt
      rw [sphereTau_beta_prob hd]
      apply (div_le_iff₀ hr).mpr
      rw [mul_assoc,←pow_succ,show l-1+1=l by omega]
      calc
        _≤∫ v:ℝ,2*r^l ∂sphereBetaProb d:=by
          apply integral_mono_ae hi (integrable_const _)
          filter_upwards [sphereBetaProb_ae_mem d] with v hv
          have H:=sphereBetaWeight_small hr.le hr1 ⟨hv.1.le,hv.2.le⟩
          have hrv: r*v≤ r:=mul_le_of_le_one_right hr.le hv.2.le
          exact mul_le_mul H.2.1 (pow_le_pow_left₀ (mul_nonneg hr.le hv.1.le) hrv _) (pow_nonneg (mul_nonneg hr.le hv.1.le) _) (by norm_num)
        _=_:=by simp
    have H:=sphereGeom_degree_small hr hr1 (l:=l) (by omega)
    calc
      _≤(Real.sqrt (d:ℝ)*(l:ℝ))*(2*r^(l-1)):=mul_le_mul hS ht
        (div_nonneg (sphereTau_nonneg_le hd l hr.le hlt).1 hr.le) (by positivity)
      _=2*Real.sqrt (d:ℝ)*((l:ℝ)*r^(l-1)):=by ring
      _≤_:=by nlinarith [mul_le_mul_of_nonneg_left H (Real.sqrt_nonneg (d:ℝ))]

-- Auxiliary axiom audit in scripts/auxiliary.json
-- Auxiliary axiom audit in scripts/auxiliary.json
-- Auxiliary axiom audit in scripts/auxiliary.json
end
end R248.Actual

end

/-! ## R248.ActualSphereSpectralBounds -/

@[expose] public section
namespace R248.Actual
open Set Filter MeasureTheory Finset
open R248.ActualSphereScalar
open scoped Topology RealInnerProductSpace InnerProductSpace ENNReal
noncomputable section
set_option maxHeartbeats 1500000

lemma sphereParseval {d:ℕ} [Fact (0< d)] (x:SphereL2 d):
    HasSum (fun k:SphereHarmonicIndex d=>⟪x,sphereHilbertBasis d k⟫_ℝ^2) (‖x‖^2):=by
  have h:=(sphereHilbertBasis d).hasSum_inner_mul_inner x x
  simpa only [real_inner_comm (sphereHilbertBasis d _) x,←pow_two,real_inner_self_eq_norm_sq] using h

lemma sphereParseval_pos {d:ℕ} [Fact (0< d)] (x:SphereL2 d)
    (h0:∀ k:SphereHarmonicIndex d,k.1=0→⟪x,sphereHilbertBasis d k⟫_ℝ=0):
    HasSum (fun j:SpherePosIndex d=>⟪x,sphereHilbertBasis d j.1⟫_ℝ^2) (‖x‖^2):=by
  let S:Set (SphereHarmonicIndex d):={k|0< k.1}
  have hs:=(sphereParseval x).summable
  have hsub:=hs.subtype (fun k=>k∈S)
  have hEq:=hs.tsum_subtype_add_tsum_subtype_compl S
  have hz:(∑' k:↑(Sᶜ),⟪x,sphereHilbertBasis d k.1⟫_ℝ^2)=0:=by
    have he:∀ k:↑(Sᶜ),⟪x,sphereHilbertBasis d k.1⟫_ℝ^2=0:=by
      intro k
      rw [h0 k.1 (by have H:k.1∉S:=k.2;change ¬0< k.1.1 at H;omega),zero_pow (by norm_num)]
    simp_rw [he]
    exact tsum_zero
  rw [hz,add_zero,(sphereParseval x).tsum_eq] at hEq
  exact hEq ▸ hsub.hasSum

lemma sphereRadial_receiver {d:ℕ} [Fact (0< d)] (x:SphereL2 d) (q:SphereVectorL2 d)
    {M:ℝ} (hM:0≤ M) (h:∀ k,|⟪x,sphereHilbertBasis d k⟫_ℝ|≤ M*|⟪q,sphereBasisRadial d k⟫_ℝ|):
    ‖x‖≤ M*‖q‖:=by
  have hg:=sphereBasisRadial_ortho d
  have hS:Summable (fun k=>⟪q,sphereBasisRadial d k⟫_ℝ^2):=by
    simpa only [real_inner_comm q,Real.norm_eq_abs,sq_abs] using hg.inner_products_summable q
  have hB:(∑' k,⟪q,sphereBasisRadial d k⟫_ℝ^2)≤‖q‖^2:=by
    simpa only [real_inner_comm q,Real.norm_eq_abs,sq_abs] using hg.tsum_inner_products_le q
  have hBnd:∀ k,⟪x,sphereHilbertBasis d k⟫_ℝ^2≤ M^2*⟪q,sphereBasisRadial d k⟫_ℝ^2:=by
    intro k
    have H:=pow_le_pow_left₀ (abs_nonneg _) (h k) 2
    simpa [mul_pow,sq_abs] using H
  have H:‖x‖^2≤ M^2*‖q‖^2:=by
    rw [←(sphereParseval x).tsum_eq]
    calc
      _≤∑' k,M^2*⟪q,sphereBasisRadial d k⟫_ℝ^2:=Summable.tsum_le_tsum hBnd (sphereParseval x).summable (hS.mul_left _)
      _≤_:=by rw [tsum_mul_left];exact mul_le_mul_of_nonneg_left hB (sq_nonneg _)
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hM (norm_nonneg _))).mp
  simpa [mul_pow] using H

lemma sphereTangent_receiver {d:ℕ} [Fact (0< d)] (hd:2≤ d) (x:SphereL2 d) (q:SphereVectorL2 d)
    {M:ℝ} (hM:0≤ M) (h0:∀ k:SphereHarmonicIndex d,k.1=0→⟪x,sphereHilbertBasis d k⟫_ℝ=0)
    (h:∀ j:SpherePosIndex d,|⟪x,sphereHilbertBasis d j.1⟫_ℝ|≤ M*|⟪q,sphereBasisGrad d j⟫_ℝ|):
    ‖x‖≤ M*‖q‖:=by
  have hg:=sphereBasisGrad_ortho hd
  have hS:Summable (fun k=>⟪q,sphereBasisGrad d k⟫_ℝ^2):=by
    simpa only [real_inner_comm q,Real.norm_eq_abs,sq_abs] using hg.inner_products_summable q
  have hB:(∑' k,⟪q,sphereBasisGrad d k⟫_ℝ^2)≤‖q‖^2:=by
    simpa only [real_inner_comm q,Real.norm_eq_abs,sq_abs] using hg.tsum_inner_products_le q
  have hBnd:∀ k:SpherePosIndex d,⟪x,sphereHilbertBasis d k.1⟫_ℝ^2≤ M^2*⟪q,sphereBasisGrad d k⟫_ℝ^2:=by
    intro k
    have H:=pow_le_pow_left₀ (abs_nonneg _) (h k) 2
    simpa [mul_pow,sq_abs] using H
  have H:‖x‖^2≤ M^2*‖q‖^2:=by
    rw [←(sphereParseval_pos x h0).tsum_eq]
    calc
      _≤∑' k,M^2*⟪q,sphereBasisGrad d k⟫_ℝ^2:=Summable.tsum_le_tsum hBnd (sphereParseval_pos x h0).summable (hS.mul_left _)
      _≤_:=by rw [tsum_mul_left];exact mul_le_mul_of_nonneg_left hB (sq_nonneg _)
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hM (norm_nonneg _))).mp
  simpa [mul_pow] using H

lemma sphereTangent_pos_smul {d:ℕ} [Fact (0< d)] (hd:2≤ d) (j:SpherePosIndex d):
    sphereBasisTangent d j.1=Real.sqrt (tangentialLambda d j.1.1) • sphereBasisGrad d j:=by
  unfold sphereBasisGrad
  rw [smul_smul,mul_inv_cancel₀ (Real.sqrt_pos.mpr (sphereLambda_pos hd j.2)).ne',one_smul]

lemma sphereBoundedRInner {d:ℕ} [Fact (0< d)] (hd:3≤ d) {r:ℝ} (hr:0< r) (hR:r≤ sphereRhoEnd d)
    (q:SphereVectorL2 d) (k:SphereHarmonicIndex d):
    ⟪sphereKernelLp (sphereRBoundedMap d r) q,sphereHilbertBasis d k⟫_ℝ =
      sphereTauDr d k.1 r*⟪q,sphereBasisRadial d k⟫_ℝ :=by
  have h:=sphereRhoClamp_eq hr.le hR
  unfold sphereRBoundedMap
  rw [sphereKernel_radial_inner hd _ (by rwa [h]),h]
lemma sphereBoundedTInner {d:ℕ} [Fact (0< d)] (hd:3≤ d) {r:ℝ} (hr:0< r) (hR:r≤ sphereRhoEnd d)
    (q:SphereVectorL2 d) (k:SphereHarmonicIndex d):
    ⟪sphereKernelLp (sphereTBoundedMap d r) q,sphereHilbertBasis d k⟫_ℝ =
      (sphereTau d k.1 r/r)*⟪q,sphereBasisTangent d k⟫_ℝ :=by
  have h:=sphereRhoClamp_eq hr.le hR
  unfold sphereTBoundedMap
  rw [sphereKernel_tangent_inner hd _ (by rwa [h]),h]
lemma sphereBoundedTInner_pos {d:ℕ} [Fact (0< d)] (hd:3≤ d) {r:ℝ} (hr:0< r) (hR:r≤ sphereRhoEnd d)
    (q:SphereVectorL2 d) (j:SpherePosIndex d):
    ⟪sphereKernelLp (sphereTBoundedMap d r) q,sphereHilbertBasis d j.1⟫_ℝ =
      (sphereTau d j.1.1 r/r)*Real.sqrt (tangentialLambda d j.1.1)*⟪q,sphereBasisGrad d j⟫_ℝ:=by
  rw [sphereBoundedTInner hd hr hR,sphereTangent_pos_smul (by omega) j,real_inner_smul_right]
  ring

lemma sphereRBounded_large {d:ℕ} [Fact (0< d)] (hd:3≤ d) {r:ℝ} (hr:0< r) (hR:r≤ sphereRhoEnd d)
    (q:SphereVectorL2 d):
    ‖sphereKernelLp (sphereRBoundedMap d r) q‖≤2*(1-r)^(-(3/2:ℝ))*‖q‖:=by
  have hr1:=hR.trans_lt (sphereRhoEnd_lt_one d)
  apply sphereRadial_receiver _ q (mul_nonneg (by norm_num) (Real.rpow_nonneg (sub_nonneg.mpr hr1.le) _))
  intro k
  rw [sphereBoundedRInner hd hr hR,abs_mul,abs_of_nonneg (sphereTauDr_large (by omega) k.1 hr hr1).1]
  exact mul_le_mul_of_nonneg_right (sphereTauDr_large (by omega) k.1 hr hr1).2 (abs_nonneg _)

lemma sphereRBounded_diff_small {d:ℕ} [Fact (0< d)] (hd:3≤ d) {r s:ℝ} (hr:0< r) (hrs:r≤1/2)
    (hs:0< s) (hss:s≤1/2) (hR:r≤ sphereRhoEnd d) (hS:s≤ sphereRhoEnd d)
    (q:SphereVectorL2 d):
    ‖sphereKernelLp (sphereRBoundedMap d r) q-sphereKernelLp (sphereRBoundedMap d s) q‖≤16*(r+s)*‖q‖:=by
  apply sphereRadial_receiver _ q (by positivity)
  intro k
  rw [inner_sub_left,sphereBoundedRInner hd hr hR,sphereBoundedRInner hd hs hS,←sub_mul,abs_mul]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  have h1:=sphereTauDr_small (d:=d) (by omega) k.1 hr hrs
  have h2:=sphereTauDr_small (d:=d) (by omega) k.1 hs hss
  let a:=if k.1=1 then 1-1/(d:ℝ) else 0
  calc
    _=|(sphereTauDr d k.1 r-a)-(sphereTauDr d k.1 s-a)|:=by congr 1;ring
    _≤|sphereTauDr d k.1 r-a|+|sphereTauDr d k.1 s-a|:=abs_sub _ _
    _≤16*(r+s):=by unfold a;linarith [h1,h2]

lemma sphereTBounded_diff_small {d:ℕ} [Fact (0< d)] (hd:3≤ d) {r s:ℝ} (hr:0< r) (hrs:r≤1/2)
    (hs:0< s) (hss:s≤1/2) (hR:r≤ sphereRhoEnd d) (hS:s≤ sphereRhoEnd d)
    (q:SphereVectorL2 d):
    ‖sphereKernelLp (sphereTBoundedMap d r) q-sphereKernelLp (sphereTBoundedMap d s) q‖≤8*Real.sqrt (d:ℝ)*(r+s)*‖q‖:=by
  apply sphereTangent_receiver (by omega) _ q (by positivity)
  · intro k hk
    rw [inner_sub_left,sphereBoundedTInner hd hr hR,sphereBoundedTInner hd hs hS,sphereTangent_zero k hk,inner_zero_right,mul_zero,mul_zero,sub_zero]
  · intro j
    rw [inner_sub_left,sphereBoundedTInner_pos hd hr hR,sphereBoundedTInner_pos hd hs hS,←sub_mul,←sub_mul,abs_mul,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    let a:=if j.1.1=1 then 1-1/(d:ℝ) else 0
    have h1:=sphereTau_div_small (d:=d) (by omega) j.1.1 hr hrs j.2
    have h2:=sphereTau_div_small (d:=d) (by omega) j.1.1 hs hss j.2
    have he:|sphereTau d j.1.1 r/r-sphereTau d j.1.1 s/s|≤
      |sphereTau d j.1.1 r/r-a|+|sphereTau d j.1.1 s/s-a|:=by
      rw [show sphereTau d j.1.1 r/r-sphereTau d j.1.1 s/s=
        (sphereTau d j.1.1 r/r-a)-(sphereTau d j.1.1 s/s-a) by ring]
      exact abs_sub _ _
    have H:=mul_le_mul_of_nonneg_right he (Real.sqrt_nonneg (tangentialLambda d j.1.1))
    rw [add_mul] at H
    have h1':|sphereTau d j.1.1 r/r-a| * Real.sqrt (tangentialLambda d j.1.1)≤8*Real.sqrt (d:ℝ)*r:=by unfold a;rw [mul_comm];exact h1
    have h2':|sphereTau d j.1.1 s/s-a| * Real.sqrt (tangentialLambda d j.1.1)≤8*Real.sqrt (d:ℝ)*s:=by unfold a;rw [mul_comm];exact h2
    linarith

lemma sphereKernel_decompose {d:ℕ} [Fact (0< d)] (r:ℝ) (q:SphereVectorL2 d):
    sphereKernelLp (sphereDBoundedMap d r) q=sphereKernelLp (sphereRBoundedMap d r) q+
      sphereKernelLp (sphereTBoundedMap d r) q:=by
  unfold sphereDBoundedMap sphereRBoundedMap sphereTBoundedMap sphereTangentMap
  rw [sphereKernelLp_sub]
  abel

lemma sphereRhoEnd_half {d:ℕ} (hd:1≤ d):1/2≤ sphereRhoEnd d:=by
  unfold sphereRhoEnd
  have h:(1:ℝ)≤ d:=by exact_mod_cast hd
  exact (le_div_iff₀ (by positivity)).mpr (by linarith)

lemma sphereDBounded_diff_zero {d:ℕ} [Fact (0< d)] (hd:3≤ d) {r:ℝ} (hr:0< r) (hr1:r≤1/2)
    (q:SphereVectorL2 d):
    ‖sphereKernelLp (sphereDBoundedMap d r) q-sphereKernelLp (sphereDBoundedMap d 0) q‖≤48*Real.sqrt (d:ℝ)*r*‖q‖:=by
  have hR:=sphereRhoEnd_half (d:=d) (by omega)
  have hD:1≤ Real.sqrt (d:ℝ):=by exact (Real.le_sqrt (by norm_num) (by positivity)).mpr (by exact_mod_cast (show 1≤ d by omega))
  let B:=48*Real.sqrt (d:ℝ)*r*‖q‖
  let F:=fun s:ℝ=>‖sphereKernelLp (sphereDBoundedMap d r) q-sphereKernelLp (sphereDBoundedMap d s) q‖
  have hFc:Continuous F:=(continuous_const.sub (sphereKernelLp_param_cont (sphereDBoundedMap_cont d) q)).norm
  have hF:∀ s∈Ioc (0:ℝ) r,F s≤ B:=by
    intro s hs
    have h1:=sphereRBounded_diff_small hd hr hr1 hs.1 (hs.2.trans hr1) (hr1.trans hR) (hs.2.trans (hr1.trans hR)) q
    have h2:=sphereTBounded_diff_small hd hr hr1 hs.1 (hs.2.trans hr1) (hr1.trans hR) (hs.2.trans (hr1.trans hR)) q
    unfold F
    rw [sphereKernel_decompose r q,sphereKernel_decompose s q,show ∀ a b c e:SphereL2 d,a+b-(c+e)=(a-c)+(b-e) from fun _ _ _ _=>by abel]
    refine (norm_add_le _ _).trans ?_
    unfold B
    have H:(16+8*Real.sqrt (d:ℝ))*(r+s)≤48*Real.sqrt (d:ℝ)*r:=by
      have H1:(16:ℝ)+8*Real.sqrt (d:ℝ)≤24*Real.sqrt (d:ℝ):=by linarith
      have H2:r+s≤2*r:=by linarith [hs.2]
      nlinarith [mul_le_mul H1 H2 (add_nonneg hr.le hs.1.le) (by positivity:0≤24*Real.sqrt (d:ℝ))]
    exact (add_le_add h1 h2).trans (by nlinarith [mul_le_mul_of_nonneg_right H (norm_nonneg q)])
  have hClosed:IsClosed {s|F s≤ B}:=isClosed_le hFc continuous_const
  have hIncl:closure (Ioc (0:ℝ) r)⊆{s|F s≤ B}:=closure_minimal hF hClosed
  exact hIncl (by rw [closure_Ioc hr.ne];exact ⟨le_rfl,hr.le⟩)

-- Auxiliary axiom audit in scripts/auxiliary.json
-- Auxiliary axiom audit in scripts/auxiliary.json
end
end R248.Actual

end

/-! ## R248.ActualSphereSpectralEnergy -/

@[expose] public section
namespace R248.Actual
open Set Filter MeasureTheory Finset intervalIntegral
open R248.ActualSphereScalar
open scoped Topology RealInnerProductSpace InnerProductSpace ENNReal
noncomputable section
set_option maxHeartbeats 1800000

abbrev SphereMiddle (d:ℕ):Set ℝ:=Icc (1/2:ℝ) (sphereRhoEnd d)
def sphereTangentWeight (d:ℕ) (q:SphereVectorL2 d) [Fact (0< d)] (r:ℝ):ℝ:=
  (1-r)/(d:ℝ)*‖sphereKernelLp (sphereTBoundedMap d r) q‖^2
def sphereTangentTerm {d:ℕ} [Fact (0< d)] (q:SphereVectorL2 d) (j:SpherePosIndex d) (r:ℝ):ℝ:=
  (1-r)/(d:ℝ)*⟪sphereKernelLp (sphereTBoundedMap d r) q,sphereHilbertBasis d j.1⟫_ℝ^2
lemma sphereTangentTerm_cont {d:ℕ} [Fact (0< d)] (q:SphereVectorL2 d) (j:SpherePosIndex d):
    Continuous (sphereTangentTerm q j):=by
  unfold sphereTangentTerm
  exact ((continuous_const.sub continuous_id).div_const _).mul
    (((sphereKernelLp_param_cont (sphereTBoundedMap_cont d) q).inner continuous_const).pow 2)

lemma sphereTau_tangent_energy_scalar {d l:ℕ} (hd:2≤ d) {r:ℝ} (hr:1/2≤ r) (hr1:r<1):
    (1-r)*(sphereTau d l r/r)^2≤4*r^(2*l):=by
  have hr0:0< r:=by linarith
  have hh:0<1-r:=sub_pos.mpr hr1
  have hτ:=sphereTau_nonneg_le hd l hr0.le hr1
  let W:ℝ:=(1-r)^(-(1/2:ℝ))*r^l
  have hW:0≤ W:=by unfold W;positivity
  have h:0≤ sphereTau d l r/r:=div_nonneg hτ.1 hr0.le
  have hDiv:sphereTau d l r/r≤2*W:=by
    apply (div_le_iff₀ hr0).mpr
    exact hτ.2.trans (show W≤2*W*r by nlinarith [mul_nonneg hW (show 0≤2*r-1 by linarith)])
  have hB:=mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h hDiv 2) hh.le
  have he:((1-r)^(-(1/2:ℝ)))^2=(1-r)⁻¹:=by
    rw [←Real.rpow_mul_natCast hh.le,←Real.rpow_neg_one]
    norm_num
  calc
    _≤(1-r)*(2*W)^2:=hB
    _=4*r^(2*l):=by
      unfold W
      rw [mul_pow,mul_pow,he,←pow_mul,Nat.mul_comm l 2]
      field_simp [hh.ne'] <;> ring

lemma sphereTangentTerm_bound {d:ℕ} [Fact (0< d)] (hd:3≤ d) (q:SphereVectorL2 d) (j:SpherePosIndex d)
    {r:ℝ} (hr:r∈SphereMiddle d):
    sphereTangentTerm q j r≤4*⟪q,sphereBasisGrad d j⟫_ℝ^2*(tangentialLambda d j.1.1/(d:ℝ))*r^(2*j.1.1):=by
  have hr0:0< r:=by linarith [hr.1]
  have hr1:r<1:=hr.2.trans_lt (sphereRhoEnd_lt_one d)
  have hl:=sphereLambda_pos (d:=d) (by omega) j.2
  have hD:0<(d:ℝ):=by positivity
  unfold sphereTangentTerm
  rw [sphereBoundedTInner_pos hd hr0 hr.2,mul_pow,mul_pow,Real.sq_sqrt hl.le]
  have h:=sphereTau_tangent_energy_scalar (d:=d) (l:=j.1.1) (by omega) hr.1 hr1
  have h':0≤ tangentialLambda d j.1.1/(d:ℝ)*⟪q,sphereBasisGrad d j⟫_ℝ^2:=by positivity
  convert! mul_le_mul_of_nonneg_right h h' using 1 <;> ring

lemma sphereTangentTerm_integral {d:ℕ} [Fact (0< d)] (hd:3≤ d) (q:SphereVectorL2 d) (j:SpherePosIndex d):
    ∫ r in SphereMiddle d,sphereTangentTerm q j r≤4*⟪q,sphereBasisGrad d j⟫_ℝ^2:=by
  let Λ:=tangentialLambda d j.1.1
  have hΛ:0≤Λ/(d:ℝ):=div_nonneg (sphereLambda_pos (d:=d) (by omega) j.2).le (Nat.cast_nonneg d)
  have hA:1/2≤ sphereRhoEnd d:=sphereRhoEnd_half (by omega)
  have hi:IntegrableOn (sphereTangentTerm q j) (SphereMiddle d):=(sphereTangentTerm_cont q j).continuousOn.integrableOn_compact isCompact_Icc
  have hB:=setIntegral_mono_on hi ((continuous_const.fun_mul (continuous_id.pow (2*j.1.1))).continuousOn.integrableOn_compact isCompact_Icc)
    (show MeasurableSet (SphereMiddle d) from measurableSet_Icc) (fun r hr=>sphereTangentTerm_bound hd q j hr)
  rw [MeasureTheory.integral_const_mul] at hB
  have H:=tangential_coeff_bound (d:=d) (l:=j.1.1) (by omega) j.2
  change (Λ/(d:ℝ))*(∫ r in (1/2:ℝ)..sphereRhoEnd d,r^(2*j.1.1))≤1 at H
  rw [intervalIntegral.integral_of_le hA,←integral_Icc_eq_integral_Ioc] at H
  change (Λ/(d:ℝ))*(∫ r in SphereMiddle d,r^(2*j.1.1))≤1 at H
  refine hB.trans ?_
  change 4*⟪q,sphereBasisGrad d j⟫_ℝ^2*(Λ/(d:ℝ))*(∫ r in SphereMiddle d,r^(2*j.1.1))≤_
  calc
    _=(4*⟪q,sphereBasisGrad d j⟫_ℝ^2)*((Λ/(d:ℝ))*(∫ r in SphereMiddle d,r^(2*j.1.1))):=by ring
    _≤(4*⟪q,sphereBasisGrad d j⟫_ℝ^2)*1:=mul_le_mul_of_nonneg_left H (by positivity)
    _=_:=by ring

/-- Spectral square integration of the actual tangent kernel. -/
theorem sphereTangent_energy {d:ℕ} [Fact (0< d)] (hd:3≤ d) (q:SphereVectorL2 d):
    ∫ r in SphereMiddle d,sphereTangentWeight d q r≤4*‖q‖^2:=by
  have h1:∀ j:SpherePosIndex d,IntegrableOn (sphereTangentTerm q j) (SphereMiddle d):=
    fun j=>(sphereTangentTerm_cont q j).continuousOn.integrableOn_compact isCompact_Icc
  have hnon:∀ j:SpherePosIndex d, ∀ᵐ r∂volume.restrict (SphereMiddle d),0≤ sphereTangentTerm q j r:=by
    intro j
    filter_upwards [ae_restrict_mem (show MeasurableSet (SphereMiddle d) from measurableSet_Icc)] with r hr
    unfold sphereTangentTerm
    exact mul_nonneg (div_nonneg (sub_nonneg.mpr (hr.2.trans (sphereRhoEnd_lt_one d).le)) (Nat.cast_nonneg d)) (sq_nonneg _)
  have hs:Summable (fun j=>4*⟪q,sphereBasisGrad d j⟫_ℝ^2):=by
    have H:=(sphereBasisGrad_ortho (d:=d) (by omega)).inner_products_summable q
    simpa only [real_inner_comm q,Real.norm_eq_abs,sq_abs] using H.mul_left 4
  have hNormEq:∀ j:SpherePosIndex d,(∫ r in SphereMiddle d,‖sphereTangentTerm q j r‖)=
    ∫ r in SphereMiddle d,sphereTangentTerm q j r:=by
    intro j
    exact integral_congr_ae ((hnon j).mono (fun _ hr=>Real.norm_of_nonneg hr))
  have hsI:Summable (fun j:SpherePosIndex d=>∫ r in SphereMiddle d,‖sphereTangentTerm q j r‖):=by
    simp_rw [hNormEq]
    exact Summable.of_nonneg_of_le (fun j=>integral_nonneg_of_ae (hnon j)) (sphereTangentTerm_integral hd q) hs
  have he :∀ r∈SphereMiddle d, sphereTangentWeight d q r=∑' j:SpherePosIndex d,sphereTangentTerm q j r:=by
    intro r hr
    let x:=sphereKernelLp (sphereTBoundedMap d r) q
    have hr0:0< r:=by linarith [hr.1]
    have h0:∀ k:SphereHarmonicIndex d,k.1=0→⟪x,sphereHilbertBasis d k⟫_ℝ=0:=by
      intro k hk
      unfold x
      rw [sphereBoundedTInner hd hr0 hr.2,sphereTangent_zero k hk,inner_zero_right,mul_zero]
    have H:=(sphereParseval_pos x h0).tsum_eq
    unfold sphereTangentWeight sphereTangentTerm
    rw [tsum_mul_left]
    change _*((‖x‖)^2)=_*(∑' j:SpherePosIndex d,⟪x,sphereHilbertBasis d j.1⟫_ℝ^2)
    rw [H]
  have hTS:=integral_tsum_of_summable_integral_norm h1 hsI
  rw [setIntegral_congr_fun measurableSet_Icc he,←hTS]
  simp_rw [hNormEq] at hsI
  have H:=Summable.tsum_le_tsum (sphereTangentTerm_integral hd q) hsI hs
  refine H.trans ?_
  rw [tsum_mul_left]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  simpa only [real_inner_comm q,Real.norm_eq_abs,sq_abs] using (sphereBasisGrad_ortho (d:=d) (by omega)).tsum_inner_products_le q

-- Auxiliary axiom audit in scripts/auxiliary.json
end
end R248.Actual

end

/-! ## R248.ActualSphereSpectralIntegral -/

@[expose] public section
namespace R248.Actual
open Set Filter MeasureTheory Finset
open R248.ActualSphereScalar
open scoped Topology RealInnerProductSpace InnerProductSpace ENNReal
noncomputable section
set_option maxHeartbeats 2000000

lemma sphereD0_norm {d:ℕ} [Fact (0< d)] (hd:3≤ d) (q:SphereVectorL2 d):
    ‖sphereKernelLp (sphereDBoundedMap d 0) q‖≤14*Real.sqrt (d:ℝ)*‖q‖ :=by
  have hD:0<(d:ℝ):=by positivity
  have hdR:(3:ℝ)≤ d:=by exact_mod_cast hd
  have hS:1≤ Real.sqrt (d:ℝ):=(Real.le_sqrt (by norm_num) hD.le).mpr (by linarith)
  have hR:=sphereRhoEnd_half (d:=d) (by omega)
  have hM:∀ l:ℕ,|(if l=1 then 1-1/(d:ℝ) else 0)|≤1:=by
    intro l
    by_cases hl:l=1
    · rw [if_pos hl,abs_of_nonneg (sub_nonneg.mpr ((div_le_iff₀ hD).mpr (by linarith)))]
      exact sub_le_self _ (by positivity)
    · simp [hl]
  let F:=fun r:ℝ=>‖sphereKernelLp (sphereDBoundedMap d r) q‖
  have hFc:Continuous F:=(sphereKernelLp_param_cont (sphereDBoundedMap_cont d) q).norm
  let B:=14*Real.sqrt (d:ℝ)*‖q‖
  have hFB:∀ r∈Ioc (0:ℝ) (1/2),F r≤ B:=by
    intro r hr
    have hRad:‖sphereKernelLp (sphereRBoundedMap d r) q‖≤9*‖q‖:=by
      apply sphereRadial_receiver _ q (by norm_num)
      intro k
      rw [sphereBoundedRInner hd hr.1 (hr.2.trans hR),abs_mul]
      apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
      let A:=if k.1=1 then 1-1/(d:ℝ) else 0
      have H:=sphereTauDr_small (d:=d) (by omega) k.1 hr.1 hr.2
      have H2:=hM k.1
      calc
        _=|sphereTauDr d k.1 r-A+A|:=by congr 1;ring
        _≤|sphereTauDr d k.1 r-A|+|A|:=abs_add_le _ _
        _≤9:=by unfold A;linarith [hr.2]
    have hTan:‖sphereKernelLp (sphereTBoundedMap d r) q‖≤5*Real.sqrt (d:ℝ)*‖q‖:=by
      apply sphereTangent_receiver (by omega) _ q (by positivity)
      · intro k hk
        rw [sphereBoundedTInner hd hr.1 (hr.2.trans hR),sphereTangent_zero k hk,inner_zero_right,mul_zero]
      · intro j
        rw [sphereBoundedTInner_pos hd hr.1 (hr.2.trans hR),abs_mul,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
        apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
        let A:=if j.1.1=1 then 1-1/(d:ℝ) else 0
        let Λ:=Real.sqrt (tangentialLambda d j.1.1)
        have H:=sphereTau_div_small (d:=d) (by omega) j.1.1 hr.1 hr.2 j.2
        have H2:|A| * Λ≤ Real.sqrt (d:ℝ):=by
          by_cases hj:j.1.1=1
          · have hΛ:Λ≤ Real.sqrt (d:ℝ):=by unfold Λ tangentialLambda;rw [hj];norm_num only [Nat.cast_one,one_mul];exact Real.sqrt_le_sqrt (by linarith)
            exact (mul_le_mul_of_nonneg_right (hM j.1.1) (Real.sqrt_nonneg _)).trans (by simpa [Λ] using hΛ)
          · simp [A,hj,Real.sqrt_nonneg]
        have H3:|sphereTau d j.1.1 r/r|≤|sphereTau d j.1.1 r/r-A|+|A|:=by
          calc
            _=|(sphereTau d j.1.1 r/r-A)+A|:=by congr 1;ring
            _≤_:=abs_add_le _ _
        have H4:=mul_le_mul_of_nonneg_right H3 (Real.sqrt_nonneg (tangentialLambda d j.1.1))
        rw [add_mul] at H4
        change _*Λ≤5*Real.sqrt (d:ℝ)
        have H5:|sphereTau d j.1.1 r/r-A| * Λ≤8*Real.sqrt (d:ℝ)*r:=by unfold Λ A;rw [mul_comm];exact H
        nlinarith [mul_le_mul_of_nonneg_left hr.2 (Real.sqrt_nonneg (d:ℝ))]
    unfold F B
    rw [sphereKernel_decompose r q]
    exact (norm_add_le _ _).trans ((add_le_add hRad hTan).trans (by nlinarith [mul_le_mul_of_nonneg_right hS (norm_nonneg q)]))
  have hClosed:IsClosed {r|F r≤ B}:=isClosed_le hFc continuous_const
  have hFB' : Set.Ioc (0:ℝ) (1/2) ⊆ {r|F r≤ B} := fun r hr=>hFB r hr
  have hIncl:=closure_minimal hFB' hClosed
  exact hIncl (by rw [closure_Ioc (by norm_num:(0:ℝ)≠1/2)];norm_num)

lemma sphereLog_sqrt_ge_one {d:ℕ} (hd:3≤ d):1≤ Real.sqrt (Real.log ((d:ℝ)+2)):=by
  have hdR:(3:ℝ)≤ d:=by exact_mod_cast hd
  have hE:Real.exp 1≤(d:ℝ)+2:=Real.exp_one_lt_d9.le.trans (by linarith)
  have hL:=Real.log_le_log (Real.exp_pos 1) hE
  rw [Real.log_exp] at hL
  exact (Real.le_sqrt (by norm_num) (by linarith)).mpr (by simpa using hL)

lemma sphereMiddle_cont_memLp (d:ℕ) {F:ℝ→ℝ} (hF:Continuous F):
    MemLp F 2 (volume.restrict (SphereMiddle d)):=by
  letI:IsFiniteMeasure (volume.restrict (SphereMiddle d):Measure ℝ):=
    ⟨by rw [Measure.restrict_apply_univ];exact isCompact_Icc.measure_lt_top⟩
  obtain ⟨M,hM⟩:=(show IsCompact (SphereMiddle d) from isCompact_Icc).exists_bound_of_continuousOn hF.continuousOn
  exact MemLp.of_bound hF.measurable.aestronglyMeasurable M
    ((ae_restrict_mem (show MeasurableSet (SphereMiddle d) from measurableSet_Icc)).mono hM)

lemma sphereTangent_middle_L1 {d:ℕ} [Fact (0< d)] (hd:3≤ d) (q:SphereVectorL2 d):
    ∫ r in SphereMiddle d,‖sphereKernelLp (sphereTBoundedMap d r) q‖ ≤
      2*Real.sqrt (d:ℝ)*Real.sqrt (Real.log ((d:ℝ)+2))*‖q‖:=by
  let H:=fun r:ℝ=>1-(sphereRhoClamp d r:ℝ)
  let T:=fun r:ℝ=>‖sphereKernelLp (sphereTBoundedMap d r) q‖
  let f:=fun r:ℝ=>Real.sqrt (H r/(d:ℝ))*T r
  let g:=fun r:ℝ=>(Real.sqrt (H r))⁻¹
  have hD:0<(d:ℝ):=by positivity
  have hH:∀ r,0< H r:=fun r=>sub_pos.mpr (sphereRhoClamp d r).2.2
  have hHc:Continuous H:=continuous_const.sub (continuous_subtype_val.comp (sphereRhoClamp_cont d))
  have hTc:Continuous T:=(sphereKernelLp_param_cont (sphereTBoundedMap_cont d) q).norm
  have hFc:Continuous f:=(hHc.div_const _).sqrt.mul hTc
  have hGc:Continuous g:=hHc.sqrt.inv₀ (fun r=>Real.sqrt_ne_zero'.mpr (hH r))
  have hf:sphereTangentWeight d q =ᵐ[volume.restrict (SphereMiddle d)] (fun r=>f r^2):=by
    filter_upwards [ae_restrict_mem (show MeasurableSet (SphereMiddle d) from measurableSet_Icc)] with r hr
    have h:=sphereRhoClamp_eq (by linarith [hr.1]) hr.2
    unfold sphereTangentWeight f H T
    rw [h,mul_pow,Real.sq_sqrt (div_nonneg (sub_nonneg.mpr (hr.2.trans (sphereRhoEnd_lt_one d).le)) hD.le)]
    -- h used under sqrt argument already
  have hHpoint:∀ r∈SphereMiddle d,H r=1-r:=by
    intro r hr;unfold H;rw [sphereRhoClamp_eq (by linarith [hr.1]) hr.2]
  have hgg:(∫ r in SphereMiddle d,g r^2)=Real.log (((d:ℝ)+1)/2):=by
    have he:∀ r∈SphereMiddle d,g r^2=(1-r)⁻¹:=by
      intro r hr
      unfold g
      rw [inv_pow,Real.sq_sqrt (hH r).le,hHpoint r hr]
    rw [setIntegral_congr_fun measurableSet_Icc he,integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le (sphereRhoEnd_half (d:=d) (by omega))]
    exact integral_one_sub_rho_inv (by omega)
  have hff:(∫ r in SphereMiddle d,f r^2)≤4*‖q‖^2:=by rw [←integral_congr_ae hf];exact sphereTangent_energy hd q
  have hfg:(∫ r in SphereMiddle d,f r*g r)=(∫ r in SphereMiddle d,T r)/Real.sqrt (d:ℝ):=by
    rw [←MeasureTheory.integral_div]
    apply setIntegral_congr_fun measurableSet_Icc
    intro r hr
    change Real.sqrt (H r/(d:ℝ))*T r*(Real.sqrt (H r))⁻¹=T r/Real.sqrt (d:ℝ)
    rw [Real.sqrt_div (hH r).le]
    field_simp [Real.sqrt_ne_zero'.mpr (hH r),Real.sqrt_ne_zero'.mpr hD] <;> ring
  have hc:=integral_mul_le_Lp_mul_Lq_of_nonneg (μ:=volume.restrict (SphereMiddle d))
    Real.HolderConjugate.two_two (Eventually.of_forall (fun r=>show 0≤ f r by unfold f T;positivity))
    (Eventually.of_forall (fun r=>show 0≤ g r by unfold g;positivity))
    (by simpa using sphereMiddle_cont_memLp d hFc) (by simpa using sphereMiddle_cont_memLp d hGc)
  simp only [Real.rpow_two,←Real.sqrt_eq_rpow] at hc
  change (∫ r in SphereMiddle d,f r*g r)≤ Real.sqrt (∫ r in SphereMiddle d,f r^2)*Real.sqrt (∫ r in SphereMiddle d,g r^2) at hc
  rw [hfg] at hc
  have hF:=Real.sqrt_le_sqrt hff
  have hG:Real.sqrt (∫ r in SphereMiddle d,g r^2)≤ Real.sqrt (Real.log ((d:ℝ)+2)):=by
    rw [hgg]
    exact Real.sqrt_le_sqrt (log_half_succ_le_log_add_two d)
  have hFF:Real.sqrt (4*‖q‖^2)=2*‖q‖:=by rw [Real.sqrt_mul (by norm_num),Real.sqrt_sq (norm_nonneg _)];norm_num
  rw [hFF] at hF
  have Hbound:=hc.trans (mul_le_mul hF hG (Real.sqrt_nonneg _) (by positivity:0≤2*‖q‖))
  apply (div_le_iff₀ (Real.sqrt_pos.mpr hD)).mp at Hbound
  unfold T at Hbound
  convert! Hbound using 1 <;> ring

lemma sphereMiddle_rpow_integral {d:ℕ} (hd:3≤ d):
    ∫ r in SphereMiddle d,(1-r)^(-(3/2:ℝ))≤4*Real.sqrt (d:ℝ):=by
  have hA:1/2≤ sphereRhoEnd d:=sphereRhoEnd_half (by omega)
  have hR:sphereRhoEnd d<1:=sphereRhoEnd_lt_one d
  have hPos:∀ r∈SphereMiddle d,0<1-r:=fun r hr=>sub_pos.mpr (hr.2.trans_lt hR)
  have hDeriv:∀ r∈SphereMiddle d,HasDerivAt (fun x:ℝ=>2*(1-x)^(-(1/2:ℝ))) ((1-r)^(-(3/2:ℝ))) r:=by
    intro r hr
    have h:=((hasDerivAt_const r (1:ℝ)).sub (hasDerivAt_id r)).rpow_const
      (p:=-(1/2:ℝ)) (Or.inl (hPos r hr).ne')
    have H:=h.const_mul 2
    convert! H using 1 <;> simp <;> ring
  have hc:ContinuousOn (fun r:ℝ=>(1-r)^(-(3/2:ℝ))) (SphereMiddle d):=
    (continuous_const.sub continuous_id).continuousOn.rpow_const (fun r hr=>Or.inl (hPos r hr).ne')
  have he:(∫ r in SphereMiddle d,(1-r)^(-(3/2:ℝ)))=
    2*(1-sphereRhoEnd d)^(-(1/2:ℝ))-2*(1-(1/2:ℝ))^(-(1/2:ℝ)):=by
    rw [integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le hA]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=fun x:ℝ=>2*(1-x)^(-(1/2:ℝ)))
      (by rw [uIcc_of_le hA];exact hDeriv) (by apply ContinuousOn.intervalIntegrable;rw [uIcc_of_le hA];exact hc)
  rw [he]
  have hD:0<(d:ℝ):=by positivity
  have hEq:1-sphereRhoEnd d=((d:ℝ)+1)⁻¹:=by unfold sphereRhoEnd;field_simp <;> ring
  rw [hEq,←Real.rpow_neg_one,←Real.rpow_mul (by positivity),show (-1:ℝ)*(-(1/2:ℝ))=1/2 by ring,←Real.sqrt_eq_rpow]
  have hS:Real.sqrt ((d:ℝ)+1)≤2*Real.sqrt (d:ℝ):=by
    apply Real.sqrt_le_iff.mpr
    constructor
    · positivity
    rw [mul_pow,Real.sq_sqrt hD.le]
    have hdR:3≤(d:ℝ):=by exact_mod_cast hd
    nlinarith
  have hp:0≤2*(1-(1/2:ℝ))^(-(1/2:ℝ)):=by positivity
  linarith

/-- Complete dimension-uniform integrated bound for the true spherical
kernel minus its zero-radius limit. -/
theorem sphereD_integral_bound {d:ℕ} [Fact (0< d)] (hd:3≤ d) (q:SphereVectorL2 d):
    IntegrableOn (fun r=>‖sphereKernelLp (sphereDBoundedMap d r) q-sphereKernelLp (sphereDBoundedMap d 0) q‖/r)
      (Ioc 0 (sphereRhoEnd d)) ∧
    (∫ r in Ioc 0 (sphereRhoEnd d),‖sphereKernelLp (sphereDBoundedMap d r) q-sphereKernelLp (sphereDBoundedMap d 0) q‖/r)
      ≤100*Real.sqrt (d:ℝ)*Real.sqrt (Real.log ((d:ℝ)+2))*‖q‖:=by
  let D:=fun r:ℝ=>sphereKernelLp (sphereDBoundedMap d r) q
  let R:=fun r:ℝ=>sphereKernelLp (sphereRBoundedMap d r) q
  let T:=fun r:ℝ=>sphereKernelLp (sphereTBoundedMap d r) q
  let F:=fun r:ℝ=>‖D r-D 0‖/r
  let B:=Real.sqrt (d:ℝ)*‖q‖
  let L:=Real.sqrt (Real.log ((d:ℝ)+2))
  let U:=Ioc (0:ℝ) (1/2)
  let V:=Ioc (1/2:ℝ) (sphereRhoEnd d)
  have hB:0≤ B:=by unfold B;positivity
  have hL:1≤ L:=sphereLog_sqrt_ge_one hd
  have hRho:=sphereRhoEnd_half (d:=d) (by omega)
  have hFc:ContinuousOn F (SphereMiddle d):=by
    unfold F D
    exact ((sphereKernelLp_param_cont (sphereDBoundedMap_cont d) q).sub continuous_const).norm.continuousOn.div
      continuous_id.continuousOn (fun r hr=>by linarith [hr.1])
  have hFm:Measurable F:=by
    unfold F D
    exact (((sphereKernelLp_param_cont (sphereDBoundedMap_cont d) q).sub continuous_const).norm.measurable).div measurable_id
  have hSmall:∀ r∈U,0≤ F r ∧ F r≤48*B:=by
    intro r hr
    refine ⟨div_nonneg (norm_nonneg _) hr.1.le,?_⟩
    apply (div_le_iff₀ hr.1).mpr
    have H:=sphereDBounded_diff_zero hd hr.1 hr.2 q
    unfold B D
    convert! H using 1 <;> ring
  have hUI:IntegrableOn F U:=by
    letI:IsFiniteMeasure (volume.restrict U:Measure ℝ):=⟨by rw [Measure.restrict_apply_univ];exact (measure_mono Set.Ioc_subset_Icc_self).trans_lt isCompact_Icc.measure_lt_top⟩
    apply (integrable_const (μ:=volume.restrict U) (48*B)).mono' hFm.aestronglyMeasurable
    filter_upwards [ae_restrict_mem (show MeasurableSet U from measurableSet_Ioc)] with r hr
    rw [Real.norm_of_nonneg (hSmall r hr).1]
    exact (hSmall r hr).2
  have hUB:(∫ r in U,F r)≤24*B:=by
    have H:=setIntegral_mono_on hUI (integrable_const (48*B)) measurableSet_Ioc (fun r hr=>(hSmall r hr).2)
    rw [MeasureTheory.integral_const,measureReal_restrict_apply_univ,Measure.real,Real.volume_Ioc] at H
    norm_num [smul_eq_mul] at H
    nlinarith
  have hVI':IntegrableOn F (SphereMiddle d):=hFc.integrableOn_compact isCompact_Icc
  have hVI:IntegrableOn F V:=hVI'.mono_set Set.Ioc_subset_Icc_self
  have hD0:=sphereD0_norm hd q
  have hP:∀ r∈SphereMiddle d,F r≤4*(1-r)^(-(3/2:ℝ))*‖q‖+2*‖T r‖+28*B:=by
    intro r hr
    have hr0:0< r:=by linarith [hr.1]
    have hr1:r<1:=hr.2.trans_lt (sphereRhoEnd_lt_one d)
    have hRad:=sphereRBounded_large hd hr0 hr.2 q
    have hEq:D r=R r+T r:=sphereKernel_decompose r q
    have hN:‖D r-D 0‖≤2*(1-r)^(-(3/2:ℝ))*‖q‖+‖T r‖+14*B:=by
      rw [hEq]
      exact (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add_left hRad _)) (by unfold B;convert hD0 using 1 <;> ring))
    have hM:0≤2*(1-r)^(-(3/2:ℝ))*‖q‖+‖T r‖+14*B:=by
      have h:=Real.rpow_nonneg (sub_nonneg.mpr hr1.le) (-(3/2:ℝ))
      positivity
    have H:=div_le_div_of_nonneg_right hN hr0.le
    have hInv:1/r≤2:=(div_le_iff₀ hr0).mpr (by linarith [hr.1])
    calc
      F r≤_:=H
      _=(2*(1-r)^(-(3/2:ℝ))*‖q‖+‖T r‖+14*B)*(1/r):=by ring
      _≤_:=by
        have M:=mul_le_mul_of_nonneg_left hInv hM
        nlinarith
  have hRP:ContinuousOn (fun r:ℝ=>(1-r)^(-(3/2:ℝ))) (SphereMiddle d):=
    (continuous_const.sub continuous_id).continuousOn.rpow_const
      (fun r hr=>Or.inl (sub_pos.mpr (hr.2.trans_lt (sphereRhoEnd_lt_one d))).ne')
  have hRC:ContinuousOn (fun r:ℝ=>4*(1-r)^(-(3/2:ℝ))*‖q‖) (SphereMiddle d):=
    (continuous_const.continuousOn.mul hRP).mul continuous_const.continuousOn
  have hRI:IntegrableOn (fun r:ℝ=>4*(1-r)^(-(3/2:ℝ))*‖q‖) (SphereMiddle d):=hRC.integrableOn_compact isCompact_Icc
  have hTi:IntegrableOn (fun r=>2*‖T r‖) (SphereMiddle d):=
    (continuous_const.mul (sphereKernelLp_param_cont (sphereTBoundedMap_cont d) q).norm).continuousOn.integrableOn_compact isCompact_Icc
  have hEi:IntegrableOn (fun r=>4*(1-r)^(-(3/2:ℝ))*‖q‖+2*‖T r‖+28*B) (SphereMiddle d):=
    (hRI.add hTi).add (integrable_const _)
  have hVBound:(∫ r in V,F r)≤16*B+4*B*L+28*B:=by
    rw [←integral_Icc_eq_integral_Ioc]
    change (∫ r in SphereMiddle d,F r)≤_
    have H:=setIntegral_mono_on hVI' hEi measurableSet_Icc hP
    have hAdd:=MeasureTheory.integral_add (hRI.add hTi) (integrable_const (μ:=volume.restrict (SphereMiddle d)) (28*B))
    change (∫ r in SphereMiddle d,4*(1-r)^(-(3/2:ℝ))*‖q‖+2*‖T r‖+28*B)=
      (∫ r in SphereMiddle d,4*(1-r)^(-(3/2:ℝ))*‖q‖+2*‖T r‖)+(∫ _r in SphereMiddle d,28*B) at hAdd
    have hAdd' := MeasureTheory.integral_add hRI hTi
    rw [hAdd,hAdd',MeasureTheory.integral_mul_const,MeasureTheory.integral_const_mul,MeasureTheory.integral_const_mul,
      MeasureTheory.integral_const,measureReal_restrict_apply_univ,Measure.real,Real.volume_Icc] at H
    have hRpow:=sphereMiddle_rpow_integral hd
    have hTan:=sphereTangent_middle_L1 hd q
    have hVol:((ENNReal.ofReal (sphereRhoEnd d-1/2)).toReal)≤1:=by
      rw [ENNReal.toReal_ofReal (sub_nonneg.mpr hRho)]
      linarith [sphereRhoEnd_lt_one d]
    refine H.trans ?_
    unfold B L
    rw [smul_eq_mul]
    have A:=mul_le_mul_of_nonneg_right hRpow (norm_nonneg q)
    have C:=mul_le_mul_of_nonneg_right hVol (show 0≤28*B from mul_nonneg (by norm_num) hB)
    change (∫ r in SphereMiddle d,‖T r‖)≤_ at hTan
    unfold B at C
    nlinarith
  have hUV:U∪V=Ioc 0 (sphereRhoEnd d):=Ioc_union_Ioc_eq_Ioc (by norm_num) hRho
  have hI:IntegrableOn F (Ioc 0 (sphereRhoEnd d)):=hUV ▸ hUI.union hVI
  refine ⟨hI,?_⟩
  change (∫ r in Ioc 0 (sphereRhoEnd d),F r)≤100*Real.sqrt (d:ℝ)*L*‖q‖
  rw [←hUV,setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc hUI hVI]
  have hL1:B≤ B*L:=le_mul_of_one_le_right hB hL
  change (∫ r in U,F r)+(∫ r in V,F r)≤100*Real.sqrt (d:ℝ)*L*‖q‖
  have hSum:=add_le_add hUB hVBound
  have hLast:24*B+(16*B+4*B*L+28*B)≤100*B*L:=by nlinarith
  have H:=hSum.trans hLast
  unfold B at H
  convert! H using 1 <;> ring

-- Auxiliary axiom audit in scripts/auxiliary.json
end
end R248.Actual

end

/-! ## R248.ActualBallAtomEndpointCore -/

@[expose] public section
namespace R248.Actual
open MeasureTheory Set Filter Real Finset Complex Metric
open scoped ENNReal Topology Classical RealInnerProductSpace InnerProductSpace
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 10000

/-- Exact receiver interface, instantiated by the independently proved
real exterior kernel theorem in the final assembly. -/
def BallActualRealBound (d:ℕ):Prop:=
  ∀ Q:Space d→Space d,Measurable Q→Integrable Q→Integrable (fun x=>‖Q x‖^2) →
    (∫ x,‖Q x‖^2)≤ ballVolume d→(∀ x,1<‖x‖→Q x=0) →
    (∀ w:Space d,∫ y,⟪Q y,w⟫_ℝ=0) →
    (∫⁻ x in physicalBallExterior d,ENNReal.ofReal |ballPhysical Q x|)≤
      ENNReal.ofReal (ballVolume d*(3*100*Real.sqrt (Real.log ((d:ℝ)+2))))

theorem complex_ball_normalized_atom_exterior_receiver {d:ℕ} (hd:3≤ d) (hReal:BallActualRealBound d) (c:Space d) {r:ℝ} (hr:0< r)
    {A:Fin d→L2Space d} (hA:IsBMOAtom (geometricRegion .ball c r) A):
    ∫⁻ x in physicalBallExterior d,ENNReal.ofReal
       ‖∑ i,convolution (classicalKernel i) (affineScaled (atomRep (geometricRegion .ball c r) (A i)) c r) x‖≤
      ENNReal.ofReal (600*Real.sqrt (Real.log ((d:ℝ)+2))):=by
  have hd0:0< d:=by omega
  letI:Fact (0< d):=⟨hd0⟩
  let S:=geometricRegion .ball c r
  let Qr:=ballAtomQ c r A Complex.reCLM
  let Qi:=ballAtomQ c r A Complex.imCLM
  let V:=ballVolume d
  have hV:0< V:=ballVolume_pos hd0
  let f:=fun i:Fin d=>affineScaled (atomRep S (A i)) c r
  obtain ⟨hrM,hrI,hrSq,hrB,hrS,hrZ⟩:=ballAtomQ_actual hd0 c hr hA Complex.reCLM Complex.abs_re_le_norm
  obtain ⟨hiM,hiI,hiSq,hiB,hiS,hiZ⟩:=ballAtomQ_actual hd0 c hr hA Complex.imCLM Complex.abs_im_le_norm
  have Hr:=hReal Qr hrM hrI hrSq hrB hrS hrZ
  have Hi:=hReal Qi hiM hiI hiSq hiB hiS hiZ
  change (∫⁻ x in physicalBallExterior d,ENNReal.ofReal |ballPhysical Qr x|)≤
    ENNReal.ofReal (V*(3*100*Real.sqrt (Real.log ((d:ℝ)+2)))) at Hr
  change (∫⁻ x in physicalBallExterior d,ENNReal.ofReal |ballPhysical Qi x|)≤
    ENNReal.ofReal (V*(3*100*Real.sqrt (Real.log ((d:ℝ)+2)))) at Hi
  have hEq:∀ i x,f i x=(V⁻¹:ℝ) • (ballRealComponent Qr i x+Complex.I*ballRealComponent Qi i x):=by
    intro i x
    unfold f affineScaled ballRealComponent Qr Qi
    rw [ballAtomQ_apply,ballAtomQ_apply]
    unfold ballAtomComponent V
    apply Complex.ext <;> simp [S,Complex.mul_re,Complex.mul_im,Complex.real_smul,Complex.reCLM_apply,Complex.imCLM_apply] <;> field_simp [show ballVolume d≠0 from hV.ne'] <;> ring
  have H:=ball_complex_sum_split hd0 hrM hiM hrI hiI hrS hiS hV hEq
  let gr:=fun x:Space d=>ENNReal.ofReal |ballPhysical Qr x|
  let gi:=fun x:Space d=>ENNReal.ofReal |ballPhysical Qi x|
  have hgr:Measurable gr:=(ballPhysical_measurable hrM).abs.ennreal_ofReal
  have hgi:Measurable gi:=(ballPhysical_measurable hiM).abs.ennreal_ofReal
  have hN:∀ x∈physicalBallExterior d,ENNReal.ofReal ‖∑ i:Fin d,convolution (classicalKernel i) (f i) x‖≤
      ENNReal.ofReal V⁻¹*(gr x+gi x):=by
    intro x hx
    have h:=ENNReal.ofReal_le_ofReal (H x hx)
    rw [ENNReal.ofReal_mul (inv_nonneg.mpr hV.le),ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)] at h
    exact h
  calc
    _≤∫⁻ x in physicalBallExterior d,ENNReal.ofReal V⁻¹*(gr x+gi x):=by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (physicalBallExterior_measurable d)] with x hx
      exact hN x hx
    _=ENNReal.ofReal V⁻¹*((∫⁻ x in physicalBallExterior d,gr x)+(∫⁻ x in physicalBallExterior d,gi x)):=by
      rw [lintegral_const_mul _ (hgr.fun_add hgi),lintegral_add_right _ hgi]
    _≤ ENNReal.ofReal V⁻¹*(ENNReal.ofReal (V*(3*100*Real.sqrt (Real.log ((d:ℝ)+2))))+
      ENNReal.ofReal (V*(3*100*Real.sqrt (Real.log ((d:ℝ)+2))))):=mul_le_mul_right (add_le_add Hr Hi) _
    _=_:=by
      rw [←ENNReal.ofReal_add (by positivity) (by positivity),←ENNReal.ofReal_mul (inv_nonneg.mpr hV.le)]
      congr 1
      field_simp [hV.ne'] <;> ring

theorem ballAtom_actual_exterior_receiver {d:ℕ} (hd:3≤ d) (hReal:BallActualRealBound d) (c:Space d) {r:ℝ} (hr:0< r)
    {A:Fin d→L2Space d} (hA:IsBMOAtom (geometricRegion .ball c r) A):
    ∫⁻ x in (geometricRegion .ball c (r*(1+1/(d:ℝ))))ᶜ,
      ENNReal.ofReal ‖rieszDivergence A x‖≤ ENNReal.ofReal (600*Real.sqrt (Real.log ((d:ℝ)+2))):=by
  let S:=geometricRegion .ball c r
  let T:=geometricRegion .ball c (r*(1+1/(d:ℝ)))
  let f:=fun i:Fin d=>atomRep S (A i)
  have hS:MeasurableSet S:=(geometricRegion_closed .ball c r).measurableSet
  have hT:MeasurableSet T:=(geometricRegion_closed .ball c _).measurableSet
  have hp:=region_volume_pos_finite .ball c r hr
  have hsep:∀ x∈Tᶜ,∀ i:Fin d,∀ y,f i y≠0 → r/(d:ℝ) ≤ ‖x-y‖:=by
    intro x hx i y hy
    have hyS:y∈S:=Classical.byContradiction (fun h=>hy (indicator_of_notMem h _))
    have hY:‖y-c‖≤ r:=by simpa [S,geometricRegion,mem_closedBall,dist_eq_norm] using hyS
    have hX:r*(1+1/(d:ℝ))<‖x-c‖:=lt_of_not_ge (fun h=>hx (by simpa [T,geometricRegion,mem_closedBall,dist_eq_norm] using h))
    have hN:=norm_sub_norm_le (x-c) (y-c)
    rw [show (x-c)-(y-c)=x-y by abel] at hN
    linarith [show r*(1+1/(d:ℝ))=r+r/(d:ℝ) by ring]
  have hEq (i:Fin d):∀ᵐ x ∂volume.restrict Tᶜ,riesz i (A i) x=convolution (classicalKernel i) (f i) x:=by
    have H:=riesz_ae_classical_off_support i (atomRep_integrable hS hp.2 hA i)
        (atomRep_measurable hS (A i)) (atomRep_memLp hA i)
    rw [atomRep_toLp hA i] at H
    filter_upwards [ae_restrict_of_ae (s:=Tᶜ) H,ae_restrict_mem hT.compl] with x hx hxt
    exact hx ⟨r/(d:ℝ),by positivity,hsep x hxt i⟩
  have hAll:=ae_all_iff.mpr hEq
  have hsum:=ae_restrict_of_ae (s:=Tᶜ) (finite_lp_sum_ae Finset.univ (fun i:Fin d=>riesz i (A i)))
  have hAE:∀ᵐ x ∂volume.restrict Tᶜ,ENNReal.ofReal ‖rieszDivergence A x‖=
    ENNReal.ofReal ‖∑ i:Fin d,convolution (classicalKernel i) (f i) x‖:=by
    filter_upwards [hAll,hsum] with x he hs
    unfold rieszDivergence
    rw [hs]
    congr 2
    exact Finset.sum_congr rfl fun i _=>he i
  rw [lintegral_congr_ae hAE,normalized_ball_affine_exterior_lintegral f (fun i=>atomRep_measurable hS (A i)) c hr]
  exact complex_ball_normalized_atom_exterior_receiver hd hReal c hr hA

theorem ballAtom_actual_L1_receiver {d:ℕ} (hd:3≤ d) (hReal:BallActualRealBound d) (c:Space d) {r:ℝ} (hr:0< r)
    {A:Fin d→L2Space d} (hA:IsBMOAtom (geometricRegion .ball c r) A):
    Integrable (rieszDivergence A:Space d→ℂ) ∧
      ∫ x,‖rieszDivergence A x‖≤602*Real.sqrt (Real.log ((d:ℝ)+2)):=by
  let S:=geometricRegion .ball c r
  let T:=geometricRegion .ball c (r*(1+1/(d:ℝ)))
  let v:=rieszDivergence A
  have hd0:0< d:=by omega
  have hR:0< r*(1+1/(d:ℝ)):=by positivity
  have hT:MeasurableSet T:=(geometricRegion_closed .ball c _).measurableSet
  have hp:=region_volume_pos_finite .ball c r hr
  have htp:=region_volume_pos_finite .ball c _ hR
  letI:IsFiniteMeasure (volume.restrict T:Measure (Space d)):=⟨by rw [Measure.restrict_apply_univ];exact htp.2⟩
  have hNear:IntegrableOn (v:Space d→ℂ) T:=((Lp.memLp v).restrict T).integrable (by norm_num)
  have hExt:=ballAtom_actual_exterior_receiver hd hReal c hr hA
  let B:=600*Real.sqrt (Real.log ((d:ℝ)+2))
  have hB:0≤ B:=by unfold B;positivity
  change (∫⁻ x in Tᶜ,ENNReal.ofReal ‖v x‖)≤ ENNReal.ofReal B at hExt
  have hFar:IntegrableOn (v:Space d→ℂ) Tᶜ:=by
    constructor
    · exact (Lp.aestronglyMeasurable v).restrict
    · unfold HasFiniteIntegral
      simp_rw [←ofReal_norm]
      exact hExt.trans_lt ENNReal.ofReal_lt_top
  have hI:Integrable (v:Space d→ℂ):=by
    simpa [IntegrableOn,Measure.restrict_univ] using hNear.union hFar
  have hFarB:∫ x in Tᶜ,‖v x‖≤ B:=by
    rw [←ofReal_integral_eq_lintegral_ofReal hFar.norm (Eventually.of_forall fun _=>norm_nonneg _)] at hExt
    exact (ENNReal.ofReal_le_ofReal_iff hB).mp hExt
  have hRatio:regionVolume T/regionVolume S=(1+1/(d:ℝ))^d:=by
    unfold T S
    rw [ballRegion_volume_real hd0 c hR,ballRegion_volume_real hd0 c hr,mul_pow]
    field_simp [pow_ne_zero _ hr.ne',(ballVolume_pos hd0).ne'] <;> ring
  have hNearB:∫ x in T,‖v x‖≤ Real.sqrt (Real.exp 1):=by
    have H:=atom_near_receiver hp.1 hp.2 htp.1 htp.2 hA
    exact H.trans (Real.sqrt_le_sqrt (hRatio.trans_le (cube_near_ratio_bound (d:=d) hd0)))
  refine ⟨hI,?_⟩
  rw [←integral_add_compl hT hI.norm]
  have hL:=sphereLog_sqrt_ge_one hd
  have hE:Real.sqrt (Real.exp 1)≤2:=by
    apply Real.sqrt_le_iff.mpr
    exact ⟨by norm_num,Real.exp_one_lt_d9.le.trans (by norm_num)⟩
  exact (add_le_add hNearB hFarB).trans (by unfold B;linarith)

theorem ball_truncated_vector_sharp_upper_receiver {d:ℕ} (hd:3≤ d) (hReal:BallActualRealBound d) (p:OscExponent):
    truncatedRieszVectorNorm d .ball p≤ ENNReal.ofReal (602*Real.sqrt (Real.log ((d:ℝ)+2))):=by
  apply truncated_vector_of_actual_atoms .ball p
  intro c r hr A hA
  exact ballAtom_actual_L1_receiver hd hReal c hr hA

theorem ball_full_vector_sharp_upper_receiver {d:ℕ} (hd:3≤ d) (hReal:BallActualRealBound d) (p:OscExponent):
    fullRieszVectorNorm (by omega:0< d) .ball p≤ ENNReal.ofReal (602*Real.sqrt (Real.log ((d:ℝ)+2))):=
  full_vector_of_truncated_two_bound (by omega) .ball p (by positivity) (ball_truncated_vector_sharp_upper_receiver hd hReal .two)

-- Auxiliary axiom audit in scripts/auxiliary.json
-- Auxiliary axiom audit in scripts/auxiliary.json
end
end R248.Actual

end

/-! ## R248.ActualBallUpperPointwise -/

@[expose] public section

/-! Exact physical polar receiver, subtraction of the zero-scale
kernel using the atom's actual integral zero. -/
namespace R248.Actual
open Real MeasureTheory Filter Set Metric
open R248.SphereBetaAlgebra
open scoped ENNReal Topology Classical RealInnerProductSpace InnerProductSpace
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 10000

theorem ballVectorKernel_polar {d:ℕ} (hd:2≤ d) {s r:ℝ} (hr:0< r) (hs:0≤ s) (hsr:s< r)
    (u v:UnitSphere d):
    ballVectorKernel (r • u.1-s • v.1)=
      (rieszConstant d/((d:ℝ)-1)/r^d) • sphereDerivativeKernel (s/r) u v:=by
  let ρ:=s/r
  let D:=D_rho ρ ⟪u.1,v.1⟫_ℝ
  have hρ:0≤ρ:=div_nonneg hs hr.le
  have hρ1:ρ<1:=(div_lt_one hr).mpr hsr
  have hP:0< D:=D_rho_pos hρ hρ1 (sphereInner_abs_le u v)
  have hN:‖r • u.1-s • v.1‖=r*Real.sqrt D:=by
    rw [show r • u.1-s • v.1=r • (u.1-ρ • v.1) by
      rw [smul_sub,smul_smul,show r*ρ=s by unfold ρ;field_simp [hr.ne']]]
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hr]
    congr 1
    rw [show D=‖u.1-ρ • v.1‖^2 from sphere_D_eq_norm ρ u v,Real.sqrt_sq (norm_nonneg _)]
  have hD:D^(-((d:ℝ)+1)/2)=((Real.sqrt D)^(d+1))⁻¹:=by
    rw [show -((d:ℝ)+1)/2= -(((d:ℝ)+1)/2) by ring,Real.rpow_neg hP.le,Real.sqrt_eq_rpow,←Real.rpow_natCast,←Real.rpow_mul hP.le]
    congr 1
    push_cast
    ring
  have hd':((d:ℝ)-1)≠0:=by
    have H:(2:ℝ)≤ d:=by exact_mod_cast hd
    linarith
  apply PiLp.ext
  intro i
  unfold ballVectorKernel sphereDerivativeKernel
  simp only [PiLp.smul_apply,PiLp.sub_apply,smul_eq_mul]
  change rieszConstant d/‖r • u.1-s • v.1‖^(d+1)*(r*u.1 i-s*v.1 i)=
     rieszConstant d/((d:ℝ)-1)/r^d*(((d:ℝ)-1)*D^(-((d:ℝ)+1)/2)*(u.1 i-ρ*v.1 i))
  rw [hN,hD,mul_pow,pow_succ r d]
  unfold ρ
  field_simp [hr.ne',hd',(Real.sqrt_pos.2 hP).ne'] <;> ring

theorem ballExterior_ratio {d:ℕ} (hd:0< d) {r s:ℝ} (hr:1+1/(d:ℝ)< r) (hs:s∈Ioc (0:ℝ) 1):
    0< r ∧ 0≤ s/r ∧ s/r≤ sphereRhoEnd d ∧ s< r:=by
  have hd':0<(d:ℝ):=by positivity
  have hR:0< r:=by linarith [show 0≤1/(d:ℝ) by positivity]
  have hs0:0< s:=hs.1
  have hs1:s≤1:=hs.2
  refine ⟨hR,div_nonneg hs0.le hR.le,?_,?_⟩
  · unfold sphereRhoEnd
    have H:(1+1/(d:ℝ))*(d:ℝ)< r*d:=mul_lt_mul_of_pos_right hr hd'
    rw [show (1+1/(d:ℝ))*(d:ℝ)=(d:ℝ)+1 by field_simp [hd'.ne']] at H
    apply (div_le_div_iff₀ hR (by positivity)).mpr
    exact (mul_le_mul_of_nonneg_right hs1 (by positivity :0≤(d:ℝ)+1)).trans (by linarith)
  · linarith [show 0≤1/(d:ℝ) by positivity]

theorem ballVectorKernel_centered_polar {d:ℕ} (hd:2≤ d) {r s:ℝ} (hr:1+1/(d:ℝ)< r) (hs:s∈Ioc (0:ℝ) 1)
    (u v:UnitSphere d):
    ballVectorKernel (r • u.1-s • v.1)-ballVectorKernel (r • u.1)=
     (rieszConstant d/((d:ℝ)-1)/r^d) • (sphereDBoundedMap d (s/r) (u,v)-sphereDBoundedMap d 0 (u,v)):=by
  obtain ⟨hr0,hρ,hρ1,hsr⟩:=ballExterior_ratio (by omega:0< d) hr hs
  rw [sphereDBoundedMap_apply hρ hρ1,sphereDBoundedMap_apply le_rfl (sphereRhoEnd_nonneg d)]
  have H0:=ballVectorKernel_polar hd hr0 (le_rfl:0≤(0:ℝ)) hr0 u v
  simp only [zero_smul,sub_zero,zero_div] at H0
  rw [ballVectorKernel_polar hd hr0 hs.1.le hsr u v,H0,smul_sub]

theorem ballPhysical_polar {d:ℕ} (hd:2≤ d) {Q:Space d→Space d} (hQ:Measurable Q) (hI:Integrable Q)
    (hSupp:∀ x,1<‖x‖→Q x=0) (hMean:∀ w:Space d,∫ y,⟪Q y,w⟫_ℝ=0)
    {r:ℝ} (hr:1+1/(d:ℝ)< r) (u:UnitSphere d):
    ballPhysical Q (r • u.1)=(sphereRieszConstant d/r^d)*
      ∫ s in Ioc (0:ℝ) 1,s^(d-1)*ballAngular Q s (s/r) u:=by
  have hd0:0< d:=by omega
  have hDp:0<(d:ℝ):=by positivity
  have hr0:0< r:=by linarith [show 0≤1/(d:ℝ) by positivity]
  have hR:1< r:=by linarith [show 0≤1/(d:ℝ) by positivity]
  let F:=fun y=>⟪Q y,ballVectorKernel (r • u.1-y)-ballVectorKernel (r • u.1)⟫_ℝ
  have h1:Integrable (fun y=>⟪Q y,ballVectorKernel (r • u.1-y)⟫_ℝ):=by
    apply ballPhysical_integrand hQ hI (sub_pos.mpr hR) (r • u.1)
    intro y hy
    have hY:‖y‖≤1:=le_of_not_gt (fun H=>hy (hSupp y H))
    have H:=norm_sub_norm_le (r • u.1) y
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hr0,sphere_unit_norm,mul_one] at H
    linarith
  have h2:Integrable (fun y=>⟪Q y,ballVectorKernel (r • u.1)⟫_ℝ):=
    (hI.norm.mul_const _).mono' (hQ.inner measurable_const).aestronglyMeasurable (Eventually.of_forall fun y=>by
      rw [Real.norm_eq_abs];exact abs_real_inner_le_norm _ _)
  have hF:Integrable F:=(h1.sub h2).congr (Eventually.of_forall fun y=>by unfold F;rw [inner_sub_right];rfl)
  have hZ:ballPhysical Q (r • u.1)=∫ y,F y:=by
    unfold ballPhysical F
    simp_rw [inner_sub_right]
    rw [integral_sub h1 h2,hMean _,sub_zero]
  rw [hZ,sphere_polar_integral_radial_first hd0 hF]
  let G:=fun s:ℝ=>s^(d-1)*(∫ v:UnitSphere d,F (s • v.1) ∂sphereSurface d)
  change (∫ s in Ioi 0,G s)=_
  have hCut:∀ s:ℝ, s∈Ioi 0→ G s=(Ioc (0:ℝ) 1).indicator G s:=by
    intro s hs
    by_cases h:s∈Ioc (0:ℝ) 1
    · rw [indicator_of_mem h]
    · rw [indicator_of_notMem h]
      have hS:1< s:=by by_contra! HH;exact h ⟨hs,HH⟩
      have hZ':∀ v:UnitSphere d,F (s • v.1)=0:=by
        intro v
        have HH:‖s • v.1‖=s:=by rw [norm_smul,Real.norm_eq_abs,abs_of_pos hs,sphere_unit_norm,mul_one]
        unfold F
        rw [hSupp _ (HH.symm ▸ hS)];simp
      unfold G
      simp [hZ']
  rw [setIntegral_congr_fun measurableSet_Ioi hCut,integral_indicator measurableSet_Ioc,Measure.restrict_restrict measurableSet_Ioc,inter_eq_left.mpr (Ioc_subset_Ioi_self)]
  have hG:∀ s∈Ioc (0:ℝ) 1,G s=(sphereRieszConstant d/r^d)*(s^(d-1)*ballAngular Q s (s/r) u):=by
    intro s hs
    unfold G F ballAngular
    rw [sphereSurface_integral_eq hd0]
    simp_rw [ballVectorKernel_centered_polar hd hr hs u,real_inner_smul_right,integral_const_mul]
    unfold sphereRieszConstant
    ring
  rw [setIntegral_congr_fun measurableSet_Ioc hG,integral_const_mul]

theorem ballPhysical_polar_positive_bound {d:ℕ} (hd:2≤ d) {Q:Space d→Space d} (hQ:Measurable Q) (hI:Integrable Q)
    (hSupp:∀ x,1<‖x‖→Q x=0) (hMean:∀ w:Space d,∫ y,⟪Q y,w⟫_ℝ=0)
    {r:ℝ} (hr:1+1/(d:ℝ)< r) (u:UnitSphere d):
    ENNReal.ofReal (r^(d-1))*ENNReal.ofReal |ballPhysical Q (r • u.1)|≤
      ENNReal.ofReal (sphereRieszConstant d)*ENNReal.ofReal (1/r)*
        (∫⁻ s in Ioc (0:ℝ) 1,ENNReal.ofReal (s^(d-1))*ENNReal.ofReal |ballAngular Q s (s/r) u|):=by
  have hr0:0< r:=by linarith [show 0≤1/(d:ℝ) by positivity]
  have hC:0< sphereRieszConstant d:=by
    unfold sphereRieszConstant
    have H:(2:ℝ)≤ d:=by exact_mod_cast hd
    exact div_pos (mul_pos (sphereArea_pos (by omega)) (rieszConstant_pos _)) (by linarith)
  rw [ballPhysical_polar hd hQ hI hSupp hMean hr,abs_mul,abs_of_pos (div_pos hC (pow_pos hr0 _)),ENNReal.ofReal_mul (div_nonneg hC.le (by positivity)),←mul_assoc,←ENNReal.ofReal_mul (pow_nonneg hr0.le _)]
  have he:r^(d-1)*(sphereRieszConstant d/r^d)=sphereRieszConstant d*(1/r):=by
    rw [show r^d=r^(d-1)*r from by
      have hd':d=(d-1)+1:=by omega
      conv_lhs => rw [hd',pow_succ]]
    field_simp [hr0.ne'] <;> ring
  rw [he,ENNReal.ofReal_mul hC.le]
  apply mul_le_mul_right
  have H:=eNorm_integral_le_lintegral_eNorm (μ:=volume.restrict (Ioc (0:ℝ) 1)) (fun s=>s^(d-1)*ballAngular Q s (s/r) u)
  simp_rw [←ofReal_norm,Real.norm_eq_abs] at H
  refine H.trans_eq (lintegral_congr_ae ?_)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  rw [abs_mul,abs_of_nonneg (pow_nonneg hs.1.le _),ENNReal.ofReal_mul (pow_nonneg hs.1.le _)]

end
end R248.Actual

end

/-! ## R248.ActualBallUpperEnergy -/

@[expose] public section

/-! Source energy normalization for true arbitrary measurable
ball data and its spherical slice. -/
namespace R248.Actual
open Real MeasureTheory Filter Set Metric
open scoped ENNReal Topology Classical RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 1700000
set_option maxRecDepth 10000

def ballSliceEnergy {d:ℕ} (Q:Space d→Space d) (s:ℝ):ℝ≥0∞:=
  ∫⁻ v:UnitSphere d,ENNReal.ofReal (‖Q (s • v.1)‖^2) ∂sphereProb d

theorem ballSliceEnergy_measurable {d:ℕ} (hd:0< d) {Q:Space d→Space d} (hQ:Measurable Q):
    Measurable (ballSliceEnergy Q):=by
  letI:IsProbabilityMeasure (sphereProb d):=sphereProb_probability hd
  letI:IsFiniteMeasure (sphereProb d):=⟨(sphereProb_univ hd).trans_lt ENNReal.one_lt_top⟩
  letI:SFinite (sphereProb d):=inferInstance
  exact (((hQ.comp (measurable_fst.smul (measurable_subtype_coe.comp measurable_snd))).norm.pow_const (2:ℕ)).ennreal_ofReal).lintegral_prod_right' (ν:=sphereProb d)

set_option backward.isDefEq.respectTransparency false in
theorem ballSlice_actual_L2_ae {d:ℕ} (hd:0< d) {Q:Space d→Space d} (hQ:Measurable Q)
    (hE:Integrable (fun x=>‖Q x‖^2)):
    ∀ᵐ s∂volume.restrict (Ioc (0:ℝ) 1),∃ q:SphereVectorL2 d,
      (∀ᵐ v∂sphereProb d,q v=Q (s • v.1)) ∧ ENNReal.ofReal (‖q‖^2)=ballSliceEnergy Q s:=by
  letI:IsProbabilityMeasure (sphereProb d):=sphereProb_probability hd
  have H:=spherePolar_slice_integrable hd hE
  have H':∀ᵐ s∂volume.restrict (Ioc (0:ℝ) 1),Integrable (fun v:UnitSphere d=>‖Q (s • v.1)‖^2) (sphereProb d):=
    ae_mono (Measure.restrict_mono Ioc_subset_Ioi_self le_rfl) H
  filter_upwards [H'] with s hs
  have hm0 : Measurable (fun v:UnitSphere d=>s • v.1) := measurable_subtype_coe.const_smul s
  have hm1 : Measurable (fun v:UnitSphere d=>Q (s • v.1)) := hQ.comp hm0
  have hM:MemLp (fun v:UnitSphere d=>Q (s • v.1)) 2 (sphereProb d):=
    (memLp_two_iff_integrable_sq_norm hm1.aestronglyMeasurable).mpr hs
  let q:=hM.toLp _
  have hq:∀ᵐ v∂sphereProb d,q v=Q (s • v.1):=hM.coeFn_toLp
  refine ⟨q,hq,?_⟩
  rw [sphereLp_norm_sq,integral_congr_ae (hq.mono fun v hv=>congrArg (fun z:Space d=>‖z‖^2) hv)]
  exact ofReal_integral_eq_lintegral_ofReal hs (Eventually.of_forall fun _=>sq_nonneg _)

theorem unit_ball_radial_weight {d:ℕ} (hd:0< d):
    (∫⁻ s in Ioc (0:ℝ) 1,ENNReal.ofReal (s^(d-1)))=ENNReal.ofReal (1/(d:ℝ)):=by
  have hI:IntegrableOn (fun s:ℝ=>s^(d-1)) (Ioc (0:ℝ) 1):=
    ((continuous_id.pow _).continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  rw [←ofReal_integral_eq_lintegral_ofReal hI (by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    exact pow_nonneg hs.1.le _),←intervalIntegral.integral_of_le (by norm_num: (0:ℝ)≤1),integral_pow]
  have H:(d-1)+1=d:=by omega
  rw [H]
  have hdR:0<(d:ℝ):=by positivity
  simp [Nat.ne_of_gt hd]
  exact congrArg (fun x:ℝ=>ENNReal.ofReal x⁻¹) (by exact_mod_cast H)

theorem ballSliceEnergy_integral {d:ℕ} (hd:0< d) {Q:Space d→Space d} (hQ:Measurable Q)
    (hE:Integrable (fun x=>‖Q x‖^2)) (hB:(∫ x,‖Q x‖^2)≤ ballVolume d):
    (∫⁻ s in Ioc (0:ℝ) 1,ENNReal.ofReal (s^(d-1))*ballSliceEnergy Q s)≤ ENNReal.ofReal (1/(d:ℝ)):=by
  let A:=ENNReal.ofReal (sphereArea d)
  have hA:A≠0:=ENNReal.ofReal_ne_zero_iff.mpr (sphereArea_pos hd)
  have hAt:A≠∞:=ENNReal.ofReal_ne_top
  have H:∫⁻ x,ENNReal.ofReal (‖Q x‖^2)≤ ENNReal.ofReal (ballVolume d):=by
    rw [←ofReal_integral_eq_lintegral_ofReal hE (Eventually.of_forall fun _=>sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal hB
  have hPolar:=sphere_polar_lintegral_radial_first hd ((hQ.norm.pow_const (2:ℕ)).ennreal_ofReal)
  simp_rw [sphereSurface_lintegral_eq hd,mul_left_comm (ENNReal.ofReal (_^_))] at hPolar
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at hPolar
  change (∫⁻ x,ENNReal.ofReal (‖Q x‖^2))=A*(∫⁻ s in Ioi 0,ENNReal.ofReal (s^(d-1))*ballSliceEnergy Q s) at hPolar
  rw [hPolar] at H
  have hId:A*ENNReal.ofReal (1/(d:ℝ))=ENNReal.ofReal (ballVolume d):=by
    unfold A
    rw [←ENNReal.ofReal_mul (sphereArea_pos hd).le,sphereArea_eq_ballVolume hd]
    congr 1
    field_simp [show (d:ℝ)≠0 by positivity]
  rw [←hId] at H
  exact (lintegral_mono_set Ioc_subset_Ioi_self).trans ((ENNReal.mul_le_mul_iff_right hA hAt).mp H)

theorem ballSliceNorm_budget {d:ℕ} (hd:0< d) {Q:Space d→Space d} (hQ:Measurable Q)
    (hE:Integrable (fun x=>‖Q x‖^2)) (hB:(∫ x,‖Q x‖^2)≤ ballVolume d):
    (∫⁻ s in Ioc (0:ℝ) 1,ENNReal.ofReal (s^(d-1))*((1+ballSliceEnergy Q s)*(1/2)))≤
      ENNReal.ofReal (1/(d:ℝ)):=by
  let w:=fun s:ℝ=>ENNReal.ofReal (s^(d-1))
  have hw:Measurable w:=(continuous_id.pow _).measurable.ennreal_ofReal
  have hE':Measurable (ballSliceEnergy Q):=ballSliceEnergy_measurable hd hQ
  change (∫⁻ s in Ioc (0:ℝ) 1,w s*((1+ballSliceEnergy Q s)*(1/2)))≤_
  simp_rw [show ∀ s:ℝ,w s*((1+ballSliceEnergy Q s)*(1/2))=(1/2:ℝ≥0∞)*(w s+w s*ballSliceEnergy Q s) from fun s=>by ring]
  rw [lintegral_const_mul' _ _ (by norm_num : (1/2:ℝ≥0∞)≠∞),lintegral_add_right _ (hw.fun_mul hE')]
  change (1/2:ℝ≥0∞)*((∫⁻ s in Ioc (0:ℝ) 1,ENNReal.ofReal (s^(d-1)))+∫⁻ s in Ioc (0:ℝ) 1,w s*ballSliceEnergy Q s)≤_
  rw [unit_ball_radial_weight hd]
  have H:=ballSliceEnergy_integral hd hQ hE hB
  change (∫⁻ s in Ioc (0:ℝ) 1,w s*ballSliceEnergy Q s)≤_ at H
  refine (mul_le_mul_right (add_le_add_right H _) _).trans_eq ?_
  rw [←two_mul,←mul_assoc]
  rw [show (1/2:ℝ≥0∞)*2=1 from by rw [one_div,ENNReal.inv_mul_cancel (by norm_num) (by norm_num)],one_mul]

end
end R248.Actual

end

/-! ## R248.ActualBallUpperSpectralReceiver -/

@[expose] public section

/-! Tonelli and positive source/receiver recombination of actual
ball kernels. The only argument passed through the interface is the
separately established spherical spectral integral. -/
namespace R248.Actual
open Real MeasureTheory Filter Set Metric
open scoped ENNReal Topology Classical RealInnerProductSpace InnerProductSpace
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

def BallSpectralBound (d:ℕ) [Fact (0< d)] (C:ℝ):Prop:=
  ∀ q:SphereVectorL2 d,IntegrableOn (fun ρ=>‖sphereKernelLp (sphereDBoundedMap d ρ) q-
       sphereKernelLp (sphereDBoundedMap d 0) q‖/ρ) (Ioc 0 (sphereRhoEnd d)) ∧
    (∫ ρ in Ioc 0 (sphereRhoEnd d),‖sphereKernelLp (sphereDBoundedMap d ρ) q-
      sphereKernelLp (sphereDBoundedMap d 0) q‖/ρ)≤ C*Real.sqrt (d:ℝ)*Real.sqrt (Real.log ((d:ℝ)+2))*‖q‖

theorem ballRadialAngular_bound {d:ℕ} [Fact (0< d)] {C:ℝ} (hC:0≤ C) (hSpec:BallSpectralBound d C)
    {Q:Space d→Space d} {s:ℝ} (hs:s∈Ioc (0:ℝ) 1) (q:SphereVectorL2 d)
    (hq:∀ᵐ v∂sphereProb d,q v=Q (s • v.1)) (hE:ENNReal.ofReal (‖q‖^2)=ballSliceEnergy Q s):
    (∫⁻ r in Ioi (1+1/(d:ℝ)),ENNReal.ofReal (1/r)*ballAngularAbs Q s (s/r))≤
      ENNReal.ofReal (C*Real.sqrt (d:ℝ)*Real.sqrt (Real.log ((d:ℝ)+2)))*((1+ballSliceEnergy Q s)*(1/2)):=by
  let R:ℝ:=1+1/(d:ℝ)
  let F:=fun ρ=>ballAngularAbs Q s ρ
  have hd0:0< d:=Fact.out
  have hDp:0<(d:ℝ):=by exact_mod_cast hd0
  have hR:0< R:=by unfold R;positivity
  have hr:s/R≤ sphereRhoEnd d:=by
    unfold R sphereRhoEnd
    have he:1+1/(d:ℝ)=((d:ℝ)+1)/d:=by field_simp [hDp.ne']
    rw [he,div_div_eq_mul_div]
    exact div_le_div_of_nonneg_right (by nlinarith [mul_le_mul_of_nonneg_right hs.2 hDp.le]) (by positivity)
  change (∫⁻ r in Ioi R,ENNReal.ofReal (1/r)*F (s/r))≤_
  rw [reciprocal_radial_clock hs.1 hR F]
  have hSub:Ioo 0 (s/R)⊆Ioc 0 (sphereRhoEnd d):=fun ρ hρ=>⟨hρ.1,hρ.2.le.trans hr⟩
  have hMono:(∫⁻ ρ in Ioo 0 (s/R),ENNReal.ofReal (1/ρ)*F ρ)≤∫⁻ ρ in Ioc 0 (sphereRhoEnd d),ENNReal.ofReal (1/ρ)*F ρ:=lintegral_mono_set hSub
  refine hMono.trans ?_
  let G:=fun ρ:ℝ=>‖sphereKernelLp (sphereDBoundedMap d ρ) q-sphereKernelLp (sphereDBoundedMap d 0) q‖/ρ
  have hB:(∫⁻ ρ in Ioc 0 (sphereRhoEnd d),ENNReal.ofReal (1/ρ)*F ρ)≤∫⁻ ρ in Ioc 0 (sphereRhoEnd d),ENNReal.ofReal (G ρ):=by
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with ρ hρ
    refine (mul_le_mul_right (ballAngularAbs_L2 q hq ρ) _).trans_eq ?_
    unfold G
    rw [←ENNReal.ofReal_mul (div_nonneg zero_le_one hρ.1.le)]
    rw [show 1/ρ*‖sphereKernelLp (sphereDBoundedMap d ρ) q-sphereKernelLp (sphereDBoundedMap d 0) q‖=‖sphereKernelLp (sphereDBoundedMap d ρ) q-sphereKernelLp (sphereDBoundedMap d 0) q‖/ρ by rw [div_eq_mul_inv,one_mul,div_eq_mul_inv,mul_comm]]
  refine hB.trans ?_
  unfold BallSpectralBound at hSpec
  have hSpecQ:=hSpec q
  have hI:IntegrableOn G (Ioc 0 (sphereRhoEnd d)):=hSpecQ.1
  have hSpec':(∫ ρ in Ioc 0 (sphereRhoEnd d),G ρ)≤ C*Real.sqrt (d:ℝ)*Real.sqrt (Real.log ((d:ℝ)+2))*‖q‖:=hSpecQ.2
  have hNN:∀ᵐ ρ∂volume.restrict (Ioc 0 (sphereRhoEnd d)),0≤ G ρ:=by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with ρ hρ
    exact div_nonneg (norm_nonneg _) hρ.1.le
  have hIntEq:ENNReal.ofReal (∫ ρ in Ioc 0 (sphereRhoEnd d),G ρ)=∫⁻ ρ in Ioc 0 (sphereRhoEnd d),ENNReal.ofReal (G ρ):=
    ofReal_integral_eq_lintegral_ofReal hI hNN
  rw [←hIntEq]
  have hN:ENNReal.ofReal ‖q‖≤(1+ballSliceEnergy Q s)*(1/2):=by
    calc
      _≤ ENNReal.ofReal ((1+‖q‖^2)*(1/2:ℝ)):=ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg (‖q‖-1)])
      _=_:=by
        rw [ENNReal.ofReal_mul (by positivity :0≤(1+‖q‖^2)),ENNReal.ofReal_add zero_le_one (sq_nonneg _),ENNReal.ofReal_one,hE]
        congr 1
        rw [ENNReal.ofReal_div_of_pos (by norm_num : (0:ℝ)<2),ENNReal.ofReal_one,ENNReal.ofReal_ofNat]
  have hK:0≤ C*Real.sqrt (d:ℝ)*Real.sqrt (Real.log ((d:ℝ)+2)):=by positivity
  exact (ENNReal.ofReal_le_ofReal hSpec').trans (by rw [ENNReal.ofReal_mul hK];exact mul_le_mul_right hN _)


end
end R248.Actual

end

/-! ## R248.ActualBallUpperTransportTools -/

@[expose] public section

namespace R248.Actual
open Real MeasureTheory Filter Set Metric
open scoped ENNReal Topology Classical RealInnerProductSpace InnerProductSpace
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000

theorem weighted_lintegral_swap {X Y:Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ:Measure X) (ν:Measure Y) [SFinite μ] [SFinite ν]
    (a:X→ℝ≥0∞) (b:Y→ℝ≥0∞) (F:X×Y→ℝ≥0∞)
    (ha:Measurable a) (hb:Measurable b) (hF:Measurable F)
    (hat:∀ x,a x≠∞) (hbt:∀ y,b y≠∞):
    (∫⁻ x,a x*(∫⁻ y,b y*F (x,y) ∂ν) ∂μ)=∫⁻ y,b y*(∫⁻ x,a x*F (x,y) ∂μ) ∂ν:=by
  have hM:Measurable (fun p:X×Y=>a p.1*(b p.2*F p)):=(ha.comp measurable_fst).mul ((hb.comp measurable_snd).mul hF)
  calc
    _=∫⁻ x,∫⁻ y,a x*(b y*F (x,y)) ∂ν ∂μ:=lintegral_congr (fun x=>(lintegral_const_mul' (a x) _ (hat x)).symm)
    _=∫⁻ y,∫⁻ x,a x*(b y*F (x,y)) ∂μ ∂ν:=lintegral_lintegral_swap hM.aemeasurable
    _=_:=by
      apply lintegral_congr
      intro y
      calc
        _=∫⁻ x,b y*(a x*F (x,y)) ∂μ:=lintegral_congr (fun x=>mul_left_comm _ _ _)
        _=_:=lintegral_const_mul' (b y) _ (hbt y)

theorem positive_outer_receiver {X Y:Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ:Measure X) (ν:Measure Y) [SFinite μ] [SFinite ν]
    (P:X→ℝ≥0∞) (a:X→ℝ≥0∞) (b:Y→ℝ≥0∞) (F:X×Y→ℝ≥0∞) (C:ℝ≥0∞)
    (ha:Measurable a) (hb:Measurable b) (hF:Measurable F)
    (hat:∀ x,a x≠∞) (hbt:∀ y,b y≠∞) (hC:C≠∞)
    (hP:∀ᵐ x∂μ,P x≤ C*(a x*(∫⁻ y,b y*F (x,y) ∂ν))):
    (∫⁻ x,P x ∂μ)≤ C*(∫⁻ y,b y*(∫⁻ x,a x*F (x,y) ∂μ) ∂ν):=by
  calc
    _≤∫⁻ x,C*(a x*(∫⁻ y,b y*F (x,y) ∂ν)) ∂μ:=lintegral_mono_ae hP
    _=C*(∫⁻ x,a x*(∫⁻ y,b y*F (x,y) ∂ν) ∂μ):=lintegral_const_mul' C _ hC
    _=_:=congrArg (fun t=>C*t) (weighted_lintegral_swap μ ν a b F ha hb hF hat hbt)

theorem ballPhysical_polar_integrated_bound {d:ℕ} (hd:2≤ d) {Q:Space d→Space d} (hQ:Measurable Q)
    (hI:Integrable Q) (hSupp:∀ x,1<‖x‖→ Q x=0) (hMean:∀ w:Space d,∫ y,⟪Q y,w⟫_ℝ=0)
    {r:ℝ} (hr:1+1/(d:ℝ)< r):
    ENNReal.ofReal (r^(d-1))*(∫⁻ u:UnitSphere d,ENNReal.ofReal |ballPhysical Q (r • u.1)| ∂sphereProb d)≤
      ENNReal.ofReal (sphereRieszConstant d)*
        (ENNReal.ofReal (1/r)*(∫⁻ s in Ioc (0:ℝ) 1,ENNReal.ofReal (s^(d-1))*ballAngularAbs Q s (s/r))):=by
  have hd0:0< d:=by omega
  letI:IsProbabilityMeasure (sphereProb d):=sphereProb_probability hd0
  letI:IsFiniteMeasure (sphereProb d):=⟨(sphereProb_univ hd0).trans_lt ENNReal.one_lt_top⟩
  letI:SFinite (sphereProb d):=inferInstance
  let C:=ENNReal.ofReal (sphereRieszConstant d)
  let U:=ENNReal.ofReal (1/r)
  let W:=fun s:ℝ=>ENNReal.ofReal (s^(d-1))
  let I:=Ioc (0:ℝ) 1
  let F:=fun p:UnitSphere d×ℝ=>ENNReal.ofReal |ballAngular Q p.2 (p.2/r) p.1|
  have hW:Measurable W:=(continuous_id.pow _).measurable.ennreal_ofReal
  have hF:Measurable F:=((ballAngular_measurable hd0 hQ).comp
    ((measurable_snd.prodMk (measurable_snd.div_const r)).prodMk measurable_fst)).abs.ennreal_ofReal
  have hPt:∀ u:UnitSphere d,W r*ENNReal.ofReal |ballPhysical Q (r • u.1)|≤
      (C*U)*(∫⁻ s in I,W s*F (u,s)):=fun u=>ballPhysical_polar_positive_bound hd hQ hI hSupp hMean hr u
  have hSwap:=weighted_lintegral_swap (sphereProb d) (volume.restrict I)
    (fun _:UnitSphere d=>(C*U)) W F measurable_const hW hF
    (fun _=>ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
    (fun _=>ENNReal.ofReal_ne_top)
  change W r*(∫⁻ u:UnitSphere d,ENNReal.ofReal |ballPhysical Q (r • u.1)| ∂sphereProb d)≤_
  calc
    _=∫⁻ u:UnitSphere d,W r*ENNReal.ofReal |ballPhysical Q (r • u.1)| ∂sphereProb d:=
      (lintegral_const_mul' (W r) _ ENNReal.ofReal_ne_top).symm
    _≤∫⁻ u:UnitSphere d,(C*U)*(∫⁻ s in I,W s*F (u,s)) ∂sphereProb d:=lintegral_mono hPt
    _=∫⁻ s in I,W s*(∫⁻ u:UnitSphere d,(C*U)*F (u,s) ∂sphereProb d):=hSwap
    _=∫⁻ s in I,(C*U)*(W s*ballAngularAbs Q s (s/r)):=by
      apply lintegral_congr
      intro s
      have H:(∫⁻ u:UnitSphere d,(C*U)*F (u,s) ∂sphereProb d)=(C*U)*ballAngularAbs Q s (s/r):=
        lintegral_const_mul' (C*U) _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
      rw [H,mul_left_comm]
    _=_:=by
      rw [lintegral_const_mul' (C*U) _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top),mul_assoc]

end
end R248.Actual

end

/-! ## R248.ActualBallUpperTransport -/

@[expose] public section

namespace R248.Actual
open Real MeasureTheory Filter Set Metric
open scoped ENNReal Topology Classical RealInnerProductSpace InnerProductSpace
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000

theorem ballPolar_positive_transport {d:ℕ} (hd:2≤ d) {Q:Space d→Space d} (hQ:Measurable Q)
    (hI:Integrable Q) (hSupp:∀ x,1<‖x‖→ Q x=0) (hMean:∀ w:Space d,∫ y,⟪Q y,w⟫_ℝ=0):
    (∫⁻ x in (closedBall (0:Space d) (1+1/(d:ℝ)))ᶜ,ENNReal.ofReal |ballPhysical Q x|)≤
      (ENNReal.ofReal (sphereArea d)*ENNReal.ofReal (sphereRieszConstant d))*
        ∫⁻ s in Ioc (0:ℝ) 1,ENNReal.ofReal (s^(d-1))*
          (∫⁻ r in Ioi (1+1/(d:ℝ)),ENNReal.ofReal (1/r)*ballAngularAbs Q s (s/r)):=by
  have hd0:0< d:=by omega
  let A:=ENNReal.ofReal (sphereArea d)
  let C:=ENNReal.ofReal (sphereRieszConstant d)
  let R:ℝ:=1+1/(d:ℝ)
  let W:=fun s:ℝ=>ENNReal.ofReal (s^(d-1))
  let U:=fun r:ℝ=>ENNReal.ofReal (1/r)
  let I:=Ioc (0:ℝ) 1
  let J:=Ioi R
  let F0:=fun p:ℝ×ℝ=>ballAngularAbs Q p.1 p.2
  let φ:=fun p:ℝ×ℝ=>(p.2,p.2/p.1)
  let F:=F0 ∘ φ
  have hW:Measurable W:=(continuous_id.pow _).measurable.ennreal_ofReal
  have hU:Measurable U:=(measurable_const.div measurable_id).ennreal_ofReal
  have hArg:Measurable φ:=
    (show Measurable (Prod.snd:ℝ×ℝ→ℝ) from measurable_snd).prodMk ((show Measurable (Prod.snd:ℝ×ℝ→ℝ) from measurable_snd).div (show Measurable (Prod.fst:ℝ×ℝ→ℝ) from measurable_fst))
  have hF0:Measurable F0:=ballAngularAbs_measurable (d:=d) hd0 hQ
  have hF:Measurable F:=hF0.comp hArg
  have hR:0≤ R:=by unfold R;positivity
  let P:=fun r:ℝ=>W r*(∫⁻ u:UnitSphere d,ENNReal.ofReal |ballPhysical Q (r • u.1)| ∂sphereProb d)
  have hAE:∀ᵐ r∂volume.restrict J,P r≤ C*(U r*(∫⁻ s in I,W s*F (r,s))):=by
    apply (ae_restrict_mem (show MeasurableSet J from measurableSet_Ioi)).mono
    intro r hr
    exact ballPhysical_polar_integrated_bound hd hQ hI hSupp hMean hr
  have hRec:(∫⁻ r in J,P r)≤ C*(∫⁻ s in I,W s*(∫⁻ r in J,U r*F (r,s))):=
    positive_outer_receiver (volume.restrict J) (volume.restrict I) P U W F C hU hW hF
      (fun _=>ENNReal.ofReal_ne_top) (fun _=>ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top hAE
  have hEq:(∫⁻ x in (closedBall (0:Space d) R)ᶜ,ENNReal.ofReal |ballPhysical Q x|)=A*(∫⁻ r in J,P r):=
    polar_lintegral_exterior_prob hd0 ((ballPhysical_measurable hQ).abs.ennreal_ofReal) hR
  calc
    _=A*(∫⁻ r in J,P r):=hEq
    _≤ A*(C*(∫⁻ s in I,W s*(∫⁻ r in J,U r*F (r,s)))):=mul_le_mul_right hRec A
    _=_:=(mul_assoc _ _ _).symm

end
end R248.Actual

end

/-! ## R248.ActualBallUpperTonelli -/

@[expose] public section

/-! Tonelli and positive source/receiver recombination of actual
ball kernels. The only argument passed through the interface is the
separately established spherical spectral integral. -/
namespace R248.Actual
open Real MeasureTheory Filter Set Metric
open scoped ENNReal Topology Classical RealInnerProductSpace InnerProductSpace
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

theorem ballReal_exterior_upper {d:ℕ} [Fact (0< d)] (hd:2≤ d) {C:ℝ} (hC:0≤ C) (hSpec:BallSpectralBound d C)
    {Q:Space d→Space d} (hQ:Measurable Q) (hI:Integrable Q) (hSq:Integrable (fun x=>‖Q x‖^2))
    (hB:(∫ x,‖Q x‖^2)≤ ballVolume d) (hSupp:∀ x,1<‖x‖→ Q x=0) (hMean:∀ w:Space d,∫ y,⟪Q y,w⟫_ℝ=0):
    (∫⁻ x in (closedBall (0:Space d) (1+1/(d:ℝ)))ᶜ,ENNReal.ofReal |ballPhysical Q x|)≤
      ENNReal.ofReal (ballVolume d*(3*C*Real.sqrt (Real.log ((d:ℝ)+2)))):=by
  have hd0:0< d:=Fact.out
  let K:=C*Real.sqrt (d:ℝ)*Real.sqrt (Real.log ((d:ℝ)+2))
  have hK:0≤ K:=by unfold K;positivity
  let A:=ENNReal.ofReal (sphereArea d)*ENNReal.ofReal (sphereRieszConstant d)
  have H:=ballPolar_positive_transport hd hQ hI hSupp hMean
  refine H.trans ?_
  have hBound:(∫⁻ s in Ioc (0:ℝ) 1,ENNReal.ofReal (s^(d-1))*
          (∫⁻ r in Ioi (1+1/(d:ℝ)),ENNReal.ofReal (1/r)*ballAngularAbs Q s (s/r)))≤
        ENNReal.ofReal K*(∫⁻ s in Ioc (0:ℝ) 1,ENNReal.ofReal (s^(d-1))*((1+ballSliceEnergy Q s)*(1/2))):=by
    rw [←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_mono_ae
    filter_upwards [ballSlice_actual_L2_ae hd0 hQ hSq,ae_restrict_mem measurableSet_Ioc] with s hs hs'
    obtain ⟨q,hq,hE⟩:=hs
    exact (mul_le_mul_right (ballRadialAngular_bound hC hSpec hs' q hq hE) _).trans_eq (by ring)
  have hSrc:=ballSliceNorm_budget hd0 hQ hSq hB
  change A*(∫⁻ s in Ioc (0:ℝ) 1,ENNReal.ofReal (s^(d-1))*
          (∫⁻ r in Ioi (1+1/(d:ℝ)),ENNReal.ofReal (1/r)*ballAngularAbs Q s (s/r)))≤_
  refine (mul_le_mul_right (hBound.trans (mul_le_mul_right hSrc _)) A).trans ?_
  have hCD:0≤ sphereRieszConstant d:=by
    have H:=sphereRieszConstant_scaled_bounds hd
    have hS:0< Real.sqrt (d:ℝ):=by positivity
    exact (mul_nonneg_iff_of_pos_right hS).mp (by linarith [H.1])
  have hCd:= (sphereRieszConstant_scaled_bounds hd).2
  unfold A
  rw [←ENNReal.ofReal_mul (sphereArea_pos hd0).le,←ENNReal.ofReal_mul hK,
    ←ENNReal.ofReal_mul (mul_nonneg (sphereArea_pos hd0).le hCD),sphereArea_eq_ballVolume hd0]
  apply ENNReal.ofReal_le_ofReal
  have hId:((d:ℝ)*ballVolume d*sphereRieszConstant d)*(K*(1/(d:ℝ)))=
      ballVolume d*(C*Real.sqrt (Real.log ((d:ℝ)+2)))*(sphereRieszConstant d*Real.sqrt (d:ℝ)):=by
    unfold K;field_simp [show (d:ℝ)≠0 by positivity] <;> ring
  rw [hId]
  exact (mul_le_mul_of_nonneg_left hCd (by have :=ballVolume_pos hd0;positivity)).trans_eq (by ring)

end
end R248.Actual

end

/-! ## R248.ActualBallAtomEndpoint -/

@[expose] public section
namespace R248.Actual
open MeasureTheory Set Filter Real Finset Complex Metric
open scoped ENNReal Topology Classical RealInnerProductSpace InnerProductSpace
noncomputable section
set_option maxHeartbeats 1200000

theorem ballActualRealBound_proved {d:ℕ} (hd:3≤ d):BallActualRealBound d :=by
  letI:Fact (0< d):=⟨by omega⟩
  intro Q hQ hI hSq hB hSupp hMean
  exact ballReal_exterior_upper (by omega:2≤ d) (by norm_num: (0:ℝ)≤100)
    (sphereD_integral_bound hd) hQ hI hSq hB hSupp hMean

theorem complex_ball_normalized_atom_exterior {d:ℕ} (hd:3≤ d) (c:Space d) {r:ℝ} (hr:0< r)
    {A:Fin d→L2Space d} (hA:IsBMOAtom (geometricRegion .ball c r) A):
    ∫⁻ x in physicalBallExterior d,ENNReal.ofReal
       ‖∑ i,convolution (classicalKernel i) (affineScaled (atomRep (geometricRegion .ball c r) (A i)) c r) x‖≤
      ENNReal.ofReal (600*Real.sqrt (Real.log ((d:ℝ)+2))):=
  complex_ball_normalized_atom_exterior_receiver hd (ballActualRealBound_proved hd) c hr hA

theorem ballAtom_actual_exterior {d:ℕ} (hd:3≤ d) (c:Space d) {r:ℝ} (hr:0< r)
    {A:Fin d→L2Space d} (hA:IsBMOAtom (geometricRegion .ball c r) A):
    ∫⁻ x in (geometricRegion .ball c (r*(1+1/(d:ℝ))))ᶜ,
      ENNReal.ofReal ‖rieszDivergence A x‖≤ ENNReal.ofReal (600*Real.sqrt (Real.log ((d:ℝ)+2))):=
  ballAtom_actual_exterior_receiver hd (ballActualRealBound_proved hd) c hr hA

theorem ballAtom_actual_L1 {d:ℕ} (hd:3≤ d) (c:Space d) {r:ℝ} (hr:0< r)
    {A:Fin d→L2Space d} (hA:IsBMOAtom (geometricRegion .ball c r) A):
    Integrable (rieszDivergence A:Space d→ℂ) ∧
      ∫ x,‖rieszDivergence A x‖≤602*Real.sqrt (Real.log ((d:ℝ)+2)):=
  ballAtom_actual_L1_receiver hd (ballActualRealBound_proved hd) c hr hA

theorem ball_truncated_vector_sharp_upper {d:ℕ} (hd:3≤ d) (p:OscExponent):
    truncatedRieszVectorNorm d .ball p≤ ENNReal.ofReal (602*Real.sqrt (Real.log ((d:ℝ)+2))):=
  ball_truncated_vector_sharp_upper_receiver hd (ballActualRealBound_proved hd) p

theorem ball_full_vector_sharp_upper {d:ℕ} (hd:3≤ d) (p:OscExponent):
    fullRieszVectorNorm (by omega:0< d) .ball p≤ ENNReal.ofReal (602*Real.sqrt (Real.log ((d:ℝ)+2))):=
  ball_full_vector_sharp_upper_receiver hd (ballActualRealBound_proved hd) p

-- Auxiliary axiom audit in scripts/auxiliary.json
-- Auxiliary axiom audit in scripts/auxiliary.json
-- Auxiliary axiom audit in scripts/auxiliary.json
end
end R248.Actual

end

/-! ## R248.ActualLinftyRepresentatives -/

@[expose] public section

/-! Exact equality between pointwise bounded measurable representatives
and the actual Mathlib L∞ unit ball; local outputs depend only on
the almost-everywhere class. -/
namespace R248.Actual
open MeasureTheory Filter Set
open scoped ENNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 10000

abbrev ActualLinfty (d:ℕ):=Lp ℂ ∞ (volume:Measure (Space d))

theorem actualLinfty_ae_bounded {d:ℕ} (f:ActualLinfty d) (hf:‖f‖≤1):
    ∀ᵐ x∂volume,‖f x‖≤1:=by
  have H:‖f‖ₑ≤1:=by rw [←ofReal_norm,←ENNReal.ofReal_one];exact ENNReal.ofReal_le_ofReal hf
  filter_upwards [eNorm_ae_le_eLpNormEssSup (fun x=>f x) (volume:Measure (Space d))] with x hx
  have h:‖f x‖ₑ≤‖f‖ₑ:=by rw [Lp.eNorm_def,eLpNorm_exponent_top (Lp.aestronglyMeasurable f)];exact hx
  have H':‖f x‖ₑ≤1:=h.trans H
  rw [←ofReal_norm,←ENNReal.ofReal_one] at H'
  exact (ENNReal.ofReal_le_ofReal_iff zero_le_one).mp H'

theorem actualLinfty_has_boundedData {d:ℕ} (f:ActualLinfty d) (hf:‖f‖≤1):
    ∃ g:BoundedData d,g.val=ᵐ[volume] f:=by
  let S:={x:Space d|‖f x‖≤1}
  have hS:MeasurableSet S:=measurableSet_le ((Lp.stronglyMeasurable f).measurable.norm) measurable_const
  let g:=S.indicator (fun x=>f x)
  have hM:Measurable g:=(Lp.stronglyMeasurable f).measurable.indicator hS
  have hb:∀ x,‖g x‖≤1:=by
    intro x
    by_cases hx:x∈S
    · unfold g;rw [indicator_of_mem hx];exact hx
    · unfold g;rw [indicator_of_notMem hx,norm_zero];norm_num
  refine ⟨⟨g,hM,hb⟩,?_⟩
  filter_upwards [actualLinfty_ae_bounded f hf] with x hx
  exact indicator_of_mem (show x∈S from hx) _

theorem boundedData_memLp {d:ℕ} (f:BoundedData d):MemLp f.val ∞ volume:=by
  rw [memLp_exponent_top f.property.1.aestronglyMeasurable]
  exact (eLpNormEssSup_le_of_ae_bound (Eventually.of_forall f.property.2)).trans_lt ENNReal.ofReal_lt_top

def boundedData_toLinfty {d:ℕ} (f:BoundedData d):ActualLinfty d:=(boundedData_memLp f).toLp f.val

theorem boundedData_toLinfty_norm {d:ℕ} (f:BoundedData d):‖boundedData_toLinfty f‖≤1:=by
  rw [boundedData_toLinfty,Lp.norm_def,eLpNorm_congr_ae (boundedData_memLp f).coeFn_toLp,
    eLpNorm_exponent_top f.property.1.aestronglyMeasurable]
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (eLpNormEssSup_le_of_ae_bound (Eventually.of_forall f.property.2))

theorem localExtended_input_ae_congr {d:ℕ} (j:Fin d) (R:ℝ)
    (f g:BoundedData d) (h:f.val=ᵐ[volume] g.val):
    localExtended j R f.property.1 f.property.2=ᵐ[volume] localExtended j R g.property.1 g.property.2:=by
  have hCut:cutoffL2 R f.property.1 f.property.2=cutoffL2 R g.property.1 g.property.2:=by
    apply Lp.ext
    filter_upwards [cutoffL2_ae R f.property.1 f.property.2,cutoffL2_ae R g.property.1 g.property.2,h] with x h1 h2 hx
    rw [h1,h2]
    unfold cutoff
    by_cases hx':x∈cutoffRegion R
    · rw [indicator_of_mem hx',indicator_of_mem hx',hx]
    · rw [indicator_of_notMem hx',indicator_of_notMem hx']
  have hTail:∀ x,tailCorrection j R f.val x=tailCorrection j R g.val x:=by
    intro x
    unfold tailCorrection
    exact integral_congr_ae ((ae_restrict_of_ae (s:=outerRegion R) h).mono fun y hy=>by dsimp only;rw [hy])
  exact Eventually.of_forall fun x=>by unfold localExtended;rw [hCut,hTail]

theorem fullLocalRep_ae_input_congr {d:ℕ} (hd:0< d) (b:GeometricBasis) (c:Space d) (r:{r:ℝ // 0< r})
    (f g:BoundedData d) (h:f.val=ᵐ[volume] g.val) (R:admissibleCutoffs (geometricRegion b c r.val)) (j:Fin d):
    fullLocalRep hd b c r f R j=ᵐ[volume.restrict (geometricRegion b c r.val)] fullLocalRep hd b c r g R j:=
  by
    have H:localExtended j R.val f.property.1 f.property.2=ᵐ[volume.restrict (geometricRegion b c r.val)]
        localExtended j R.val g.property.1 g.property.2:=
      ae_restrict_of_ae (s:=geometricRegion b c r.val) (localExtended_input_ae_congr j R.val f g h)
    exact (fullLocalRep_ae hd b c r f R j).trans (H.trans (fullLocalRep_ae hd b c r g R j).symm)

end
end R248.Actual

end
