module

public import R136.BVPolarLimit
public import R136.BVDensityPolar
public import R136.BVStrongApproximation
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! ## R136.BVGradientFromSup -/

@[expose] public section
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap CompactlySupported
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 2000000

lemma finite_rn_toReal_integrable {X:Type*} [MeasurableSpace X] (μ ν:Measure X) [IsFiniteMeasure μ]:
    Integrable (fun x=>(μ.rnDeriv ν x).toReal) ν:=by
  simpa only [integrableOn_univ] using (Measure.integrableOn_toReal_rnDeriv (ν:=ν) (s:=univ) (measure_ne_top μ univ))

lemma finite_rn_test {X:Type*} [MeasurableSpace X] (μ ν:Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (ha:μ≪ν) (φ:X→ℝ):
    (∫ x,φ x*(μ.rnDeriv ν x).toReal ∂ν)=∫ x,φ x ∂μ:=by
  have H:=integral_rnDeriv_smul ha (f:=φ)
  simpa only [smul_eq_mul,mul_comm] using H

/-- A true multidimensional distributional BV existence/closedness receiver.
Coordinate tests bounded by C_i times the global sup norm yield an actual
finite polar gradient, with total variation at most 3 Σ_i C_i. Hahn–Banach,
Jordan decomposition on C_c, Riesz–Markov and actual RN densities are proved
or imported theorems, not assumptions about the input derivative. -/
theorem actualGradient_of_sup_actions {d:ℕ} (u:BVSpace d→ℝ) (hu:LocallyIntegrable u volume)
    (C:Fin d→ℝ) (hC:∀ i,0≤ C i)
    (hBound:∀ (i:Fin d) (φ:BVTestSpace d) (B:ℝ),0≤ B→(∀ x,|φ.1 x|≤ B)→
      ‖BVTestAction u hu (EuclideanSpace.single i 1) φ‖≤ C i*B):
    ∃ G:PolarGradient univ u,G.mass univ≤∑ i:Fin d,ENNReal.ofReal (3*C i):=by
  have H(i:Fin d):∃ μp μm:Measure (BVSpace d),μp univ≤ ENNReal.ofReal (C i) ∧ μm univ≤ ENNReal.ofReal (2*C i) ∧
      ∀ φ:BVTestSpace d,BVTestAction u hu (EuclideanSpace.single i 1) φ=
        (∫ x,φ.1 x ∂μp)-(∫ x,φ.1 x ∂μm):=by
    obtain ⟨L,hL,hA⟩:=BVTestAction_sup_extension u hu (EuclideanSpace.single i 1) (hC i) (hBound i)
    obtain ⟨μp,μm,hp,hm,hr⟩:=signedCc_measure_representation L (hC i) hL
    refine ⟨μp,μm,hp,hm,?_⟩
    intro φ
    rw [←hA φ,hr]
    rfl
  choose p m hp hm hpm using H
  letI(i:Fin d):IsFiniteMeasure (p i):=⟨(hp i).trans_lt ENNReal.ofReal_lt_top⟩
  letI(i:Fin d):IsFiniteMeasure (m i):=⟨(hm i).trans_lt ENNReal.ofReal_lt_top⟩
  let ν:=Measure.sum (fun i:Fin d=>p i+m i)
  haveI:IsFiniteMeasure ν:=by unfold ν;infer_instance
  have hpa(i:Fin d):p i≪ν:=Measure.absolutelyContinuous_of_le ((Measure.le_add_right le_rfl).trans (Measure.le_sum (fun k : Fin d => p k+m k) i))
  have hma(i:Fin d):m i≪ν:=Measure.absolutelyContinuous_of_le ((Measure.le_add_left le_rfl).trans (Measure.le_sum (fun k : Fin d => p k+m k) i))
  let f(i:Fin d):BVSpace d→ℝ:=fun x=>( (p i).rnDeriv ν x).toReal-((m i).rnDeriv ν x).toReal
  have hfm(i:Fin d):Measurable (f i):=
    (Measure.measurable_rnDeriv _ _).ennreal_toReal.sub (Measure.measurable_rnDeriv _ _).ennreal_toReal
  have hfi(i:Fin d):Integrable (f i) ν:=(finite_rn_toReal_integrable (p i) ν).sub (finite_rn_toReal_integrable (m i) ν)
  let V:=fun x:BVSpace d=>∑ i:Fin d,f i x • EuclideanSpace.single i (1:ℝ)
  have hVm:Measurable V:=Finset.measurable_sum _ (fun i _=>(hfm i).smul measurable_const)
  have hVi:Integrable V ν:=integrable_finsetSum _ (fun i _=>(hfi i).smul_const _)
  have hDeriv:∀ (φ:BVSpace d→ℝ),ContDiff ℝ ((⊤:ℕ∞):WithTop ℕ∞) φ→HasCompactSupport φ→
      ∀ v:BVSpace d,-(∫ x,u x*fderiv ℝ φ x v)=∫ x,φ x*@inner ℝ _ _ (V x) v ∂ν:=by
    intro φ hφ hφK v
    let ψ:BVTestSpace d:=⟨φ,hφ,hφK⟩
    have hv:v=∑ i:Fin d,v i • EuclideanSpace.single i (1:ℝ):=by
      simpa only [EuclideanSpace.basisFun_repr,EuclideanSpace.basisFun_apply] using ((EuclideanSpace.basisFun (Fin d) ℝ).sum_repr v).symm
    obtain ⟨B,hB⟩:=hφK.exists_bound_of_continuous hφ.continuous
    have hId(i:Fin d):-(∫ x,u x*fderiv ℝ φ x (EuclideanSpace.single i 1))=
        ∫ x,φ x*f i x ∂ν:=by
      have H:=hpm i ψ
      change -(∫ x,u x*fderiv ℝ φ x (EuclideanSpace.single i 1))=
        (∫ x,φ x ∂p i)-(∫ x,φ x ∂m i) at H
      rw [H]
      unfold f
      simp_rw [mul_sub]
      rw [integral_sub ((finite_rn_toReal_integrable (p i) ν).bdd_mul (c:=B) hφ.continuous.aestronglyMeasurable (Filter.Eventually.of_forall (hB)))
        ((finite_rn_toReal_integrable (m i) ν).bdd_mul (c:=B) hφ.continuous.aestronglyMeasurable (Filter.Eventually.of_forall (hB))),
        finite_rn_test (p i) ν (hpa i),finite_rn_test (m i) ν (hma i)]
    have hT(i:Fin d):Integrable (fun x=>φ x*f i x) ν:=
      (hfi i).bdd_mul (c:=B) hφ.continuous.aestronglyMeasurable (Filter.Eventually.of_forall (hB))
    calc
      _ = -(∫ x,∑ i:Fin d,v i*(u x*fderiv ℝ φ x (EuclideanSpace.single i 1))) := by
        apply congrArg Neg.neg
        apply integral_congr_ae
        apply Eventually.of_forall
        intro x
        conv_lhs => rw [hv]
        simp only [_root_.map_sum,map_smul,smul_eq_mul,Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i hi
        ring
      _ = ∑ i:Fin d,v i*(-(∫ x,u x*fderiv ℝ φ x (EuclideanSpace.single i 1))) := by
        rw [integral_finsetSum _ (fun i _=>(local_test_product_integrable hu φ (hφ.of_le (by norm_num)) hφK (EuclideanSpace.single i 1)).const_mul _)]
        simp_rw [integral_const_mul,mul_neg,Finset.sum_neg_distrib]
      _ = ∑ i:Fin d,v i*(∫ x,φ x*f i x ∂ν) := by simp_rw [hId]
      _ = ∫ x,∑ i:Fin d,v i*(φ x*f i x) ∂ν:=by
        rw [integral_finsetSum _ (fun i _=>(hT i).const_mul _)]
        simp_rw [integral_const_mul]
      _ = _ := by
        apply integral_congr_ae
        apply Eventually.of_forall
        intro x
        unfold V
        simp only [sum_inner,real_inner_smul_left,EuclideanSpace.inner_single_left,conj_trivial,one_mul,Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i hi
        ring
  refine ⟨densityPolar ν V hVm hVi hDeriv,?_⟩
  change vectorDensity ν V univ≤_
  rw [vectorDensity,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
  calc
    _ ≤ ∫⁻ x,∑ i:Fin d,((p i).rnDeriv ν x+(m i).rnDeriv ν x) ∂ν:=by
      apply lintegral_mono
      intro x
      have hn:‖V x‖≤∑ i:Fin d,(((p i).rnDeriv ν x).toReal+((m i).rnDeriv ν x).toReal):=by
        unfold V
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi=>?_)
        rw [norm_smul,PiLp.norm_single,norm_one,mul_one,Real.norm_eq_abs]
        unfold f
        rw [sub_eq_add_neg]
        have H:=abs_add_le (((p i).rnDeriv ν x).toReal) (-((m i).rnDeriv ν x).toReal)
        rwa [abs_of_nonneg ENNReal.toReal_nonneg,abs_neg,abs_of_nonneg ENNReal.toReal_nonneg] at H
      refine (ENNReal.ofReal_le_ofReal hn).trans ?_
      rw [ENNReal.ofReal_sum_of_nonneg (fun i _=>add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)]
      apply Finset.sum_le_sum
      intro i hi
      rw [ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg]
      exact add_le_add ENNReal.ofReal_toReal_le ENNReal.ofReal_toReal_le
    _ = ∑ i:Fin d,(p i univ+m i univ):=by
      rw [lintegral_finsetSum _ (f:=fun i x => (p i).rnDeriv ν x+(m i).rnDeriv ν x) (fun i _=>(Measure.measurable_rnDeriv _ _).add (Measure.measurable_rnDeriv _ _))]
      apply Finset.sum_congr rfl
      intro i hi
      rw [lintegral_add_left (Measure.measurable_rnDeriv _ _)]
      letI : (p i).HaveLebesgueDecomposition ν := Measure.haveLebesgueDecomposition_of_finiteMeasure
      letI : (m i).HaveLebesgueDecomposition ν := Measure.haveLebesgueDecomposition_of_finiteMeasure
      have hpI : (∫⁻ x, (p i).rnDeriv ν x ∂ν) = p i univ := Measure.lintegral_rnDeriv (hpa i)
      have hmI : (∫⁻ x, (m i).rnDeriv ν x ∂ν) = m i univ := Measure.lintegral_rnDeriv (hma i)
      rw [hpI,hmI]
    _ ≤ ∑ i:Fin d,ENNReal.ofReal (3*C i):=by
      apply Finset.sum_le_sum
      intro i hi
      have H:=add_le_add (hp i) (hm i)
      rw [←ENNReal.ofReal_add (hC i) (mul_nonneg (by norm_num) (hC i)),show C i+2*C i=3*C i by ring] at H
      exact H

end
end R136

end

/-! ## R136.BVLevelSets -/

@[expose] public section
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1800000

def superlevelIndicator {d:ℕ} (u:BVSpace d→ℝ) (t:ℝ) (x:BVSpace d):ℝ:=if t< u x then 1 else 0

lemma layerApprox_tends {d:ℕ} {u:BVSpace d→ℝ} {x:BVSpace d} {t:ℝ}
    (h:Tendsto (fun n=>mollification u n x) atTop (𝓝 (u x))) (hne:u x≠t):
    Tendsto (fun n=>layerApprox u n t x) atTop (𝓝 (superlevelIndicator u t x)):=by
  rcases lt_or_gt_of_ne hne with hl|hl
  · rw [superlevelIndicator,if_neg (not_lt_of_ge hl.le)]
    apply tendsto_const_nhds.congr'
    filter_upwards [h.eventually (Iio_mem_nhds hl)] with n hn
    exact (layerRamp_zero_left (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hn.le) (layerScale_pos n).le)).symm
  · rw [superlevelIndicator,if_pos hl]
    apply tendsto_const_nhds.congr'
    have H:Tendsto (fun n=>t+2*layerScale n) atTop (𝓝 t):=by
      simpa using (tendsto_const_nhds (x:=t)).add ((tendsto_const_nhds (x:=(2:ℝ))).mul layerScale_tends)
    filter_upwards [H.eventually_lt h hl] with n hn
    exact (layerRamp_one_right ((le_div_iff₀ (layerScale_pos n)).mpr (by linarith))).symm

lemma ae_superlevel_nonatom {d:ℕ} {u:BVSpace d→ℝ} (hm:AEMeasurable u volume):
    ∀ᵐ t:ℝ ∂volume,∀ᵐ x:BVSpace d ∂volume,u x≠t:=by
  let U:=hm.mk u
  have hU:Measurable U:=hm.measurable_mk
  have H:∀ᵐ x:BVSpace d ∂volume,∀ᵐ t:ℝ ∂volume,U x≠t:=by
    apply Eventually.of_forall
    intro x
    rw [ae_iff]
    simp
  have H':∀ᵐ t:ℝ ∂volume,∀ᵐ x:BVSpace d ∂volume,U x≠t:=
    (ae_ae_comm (μ:=(volume:Measure (BVSpace d))) (ν:=(volume:Measure ℝ))
      ((measurableSet_eq_fun (hU.comp measurable_fst) measurable_snd).compl)).mp H
  filter_upwards [H'] with t ht
  filter_upwards [ht,hm.ae_eq_mk] with x hx he
  rw [he]
  exact hx

lemma superlevelIndicator_locallyIntegrable {d:ℕ} {u:BVSpace d→ℝ}
    (hu:LocallyIntegrable u volume) (t:ℝ):LocallyIntegrable (superlevelIndicator u t) volume:=by
  have hm:AEMeasurable (superlevelIndicator u t) volume:=by
    have H:AEMeasurable (({x|t< u x}:Set (BVSpace d)).indicator (fun _=>(1:ℝ))) volume:=
      aemeasurable_const.indicator₀ (nullMeasurableSet_lt aemeasurable_const hu.aestronglyMeasurable.aemeasurable)
    exact H
  apply (locallyIntegrable_const (1:ℝ)).mono hm.aestronglyMeasurable
  exact Eventually.of_forall (fun x=>by unfold superlevelIndicator;split_ifs <;> simp)

lemma layerApprox_test_tends {d:ℕ} {u:BVSpace d→ℝ} (hu:LocallyIntegrable u volume)
    {t:ℝ} (ht:∀ᵐ x ∂volume,u x≠t) (φ:BVSpace d→ℝ)
    (hφ:ContDiff ℝ ((⊤:ℕ∞):WithTop ℕ∞) φ) (hK:HasCompactSupport φ) (v:BVSpace d):
    Tendsto (fun n=>∫ x,layerApprox u n t x*fderiv ℝ φ x v) atTop
      (𝓝 (∫ x,superlevelIndicator u t x*fderiv ℝ φ x v)):=by
  have hDerivI:Integrable (fun x=>fderiv ℝ φ x v) volume:=
    ((hφ.continuous_fderiv (by norm_num)).clm_apply continuous_const).integrable_of_hasCompactSupport (hK.fderiv_apply ℝ v)
  apply tendsto_integral_filter_of_dominated_convergence (fun x=>‖fderiv ℝ φ x v‖)
  · exact Eventually.of_forall fun n=>(layerApprox_smooth hu n t).continuous.aestronglyMeasurable.mul hDerivI.aestronglyMeasurable
  · apply Eventually.of_forall
    intro n
    apply Eventually.of_forall
    intro x
    change ‖layerApprox u n t x*fderiv ℝ φ x v‖≤‖fderiv ℝ φ x v‖
    rw [norm_mul]
    unfold layerApprox
    rw [Real.norm_of_nonneg (layerRamp_bounds _).1]
    exact (mul_le_mul_of_nonneg_right (layerRamp_bounds _).2 (norm_nonneg _)).trans_eq (one_mul _)
  · exact hDerivI.norm
  · filter_upwards [mollification_ae_tends hu,ht] with x hx hxt
    exact (layerApprox_tends hx hxt).mul_const _

lemma layerEnergy_liminf_finite_ae {d:ℕ} {u:BVSpace d→ℝ} (hu:LocallyIntegrable u volume)
    (G:PolarGradient univ u):∀ᵐ t:ℝ ∂volume,liminf (fun n=>layerEnergy u n t) atTop<⊤:=by
  have H:(∫⁻ t:ℝ,liminf (fun n=>layerEnergy u n t) atTop)≤2*G.mass univ:=
    (lintegral_liminf_le (layerEnergy_measurable hu)).trans
      (liminf_le_of_frequently_le' (Eventually.of_forall (layerEnergy_integral_bound hu G)).frequently)
  exact ae_lt_top (Measurable.liminf (layerEnergy_measurable hu)) (H.trans_lt (ENNReal.mul_lt_top (by norm_num) G.finite)).ne

lemma layerApprox_energy_integrable {d:ℕ} {u:BVSpace d→ℝ} (hu:LocallyIntegrable u volume)
    (G:PolarGradient univ u) (n:ℕ) (t:ℝ):
    Integrable (fun x=>‖fderiv ℝ (layerApprox u n t) x‖) volume:=
  ⟨((layerApprox_smooth hu n t).continuous_fderiv (by norm_num)).norm.aestronglyMeasurable,
    (hasFiniteIntegral_iff_norm _).mpr (by
      simp_rw [Real.norm_of_nonneg (norm_nonneg _),layerApprox_deriv_energy hu]
      exact layerEnergy_finite hu G n t)⟩

/-- Almost every true superlevel set of a finite BV derivative has finite
perimeter, constructed through smooth layer ramps, actual Fatou and genuine
signed Riesz-Markov BV closedness. No coarea equality is assumed. -/
theorem actualBV_superlevel_perimeter_ae {d:ℕ} {u:BVSpace d→ℝ}
    (hu:LocallyIntegrable u volume) (G:PolarGradient univ u):
    ∀ᵐ t:ℝ ∂volume,Nonempty (PolarGradient univ (superlevelIndicator u t)):=by
  filter_upwards [layerEnergy_liminf_finite_ae hu G,ae_superlevel_nonatom hu.aestronglyMeasurable.aemeasurable] with t ht htn
  let E:=liminf (fun n=>layerEnergy u n t) atTop
  let C:=E.toReal+1
  have hC:0≤ C:=by unfold C;positivity
  have hlt:E< ENNReal.ofReal C:=by
    have HH:ENNReal.ofReal C=E+1:=by
      unfold C
      rw [ENNReal.ofReal_add ENNReal.toReal_nonneg zero_le_one,ENNReal.ofReal_toReal ht.ne,ENNReal.ofReal_one]
    rw [HH]
    exact ENNReal.lt_add_right ht.ne one_ne_zero
  have hfreq:∃ᶠ n:ℕ in atTop,layerEnergy u n t< ENNReal.ofReal C:=frequently_lt_of_liminf_lt (by isBoundedDefault) hlt
  have hLoc:=superlevelIndicator_locallyIntegrable hu t
  obtain ⟨H,hH⟩:=actualGradient_of_sup_actions (superlevelIndicator u t) hLoc (fun _=>C) (fun _=>hC) (by
    intro i φ B hB hb
    let v:=EuclideanSpace.single i (1:ℝ)
    have hv:‖v‖=1:=by simp [v]
    change ‖-(∫ x,superlevelIndicator u t x*fderiv ℝ φ.1 x v)‖≤ C*B
    rw [norm_neg]
    apply le_of_tendsto_of_frequently (layerApprox_test_tends hu htn φ.1 φ.2.1 φ.2.2 v).norm
    apply hfreq.mono
    intro n hn
    have hSm:=layerApprox_smooth hu n t
    have hEnergy:=layerApprox_energy_integrable hu G n t
    have hEn:(∫ x,‖fderiv ℝ (layerApprox u n t) x‖) ≤ C:=by
      have HH:=ENNReal.toReal_mono ENNReal.ofReal_ne_top hn.le
      rwa [ENNReal.toReal_ofReal hC,←show ENNReal.ofReal (∫ x,‖fderiv ℝ (layerApprox u n t) x‖)=layerEnergy u n t from by
        rw [ofReal_integral_eq_lintegral_ofReal hEnergy (Eventually.of_forall fun _=>norm_nonneg _)]
        simp_rw [layerApprox_deriv_energy hu];rfl,ENNReal.toReal_ofReal (integral_nonneg fun _=>norm_nonneg _)] at HH
    rw [smooth_test_ibp hSm (φ.2.1.of_le (by norm_num)) φ.2.2 v,norm_neg]
    refine (norm_integral_le_integral_norm _).trans ?_
    calc
      _ ≤ ∫ x,B*‖fderiv ℝ (layerApprox u n t) x‖:=by
        apply integral_mono_of_nonneg (Eventually.of_forall fun _=>norm_nonneg _) (hEnergy.const_mul B)
        apply Eventually.of_forall
        intro x
        change ‖fderiv ℝ (layerApprox u n t) x v *φ.1 x‖ ≤ B*‖fderiv ℝ (layerApprox u n t) x‖
        rw [norm_mul]
        have Hderiv:‖fderiv ℝ (layerApprox u n t) x v‖≤‖fderiv ℝ (layerApprox u n t) x‖:=
          (ContinuousLinearMap.le_opNorm _ _).trans_eq (by rw [hv,mul_one])
        exact (mul_le_mul Hderiv (show ‖φ.1 x‖≤ B from hb x) (norm_nonneg _) (norm_nonneg _)).trans_eq (mul_comm _ _)
      _ = B*(∫ x,‖fderiv ℝ (layerApprox u n t) x‖):=integral_const_mul _ _
      _ ≤ B*C:=mul_le_mul_of_nonneg_left hEn hB
      _ = C*B:=mul_comm _ _)
  exact ⟨H⟩

end
end R136

end

/-! ## R136.BVLevelSetsQuantitative -/

@[expose] public section
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1800000

lemma layerEnergy_liminf_integral_bound {d:ℕ} {u:BVSpace d→ℝ} (hu:LocallyIntegrable u volume)
    (G:PolarGradient univ u):
    (∫⁻ t:ℝ,liminf (fun n=>layerEnergy u n t) atTop)≤2*G.mass univ:=
  (lintegral_liminf_le (layerEnergy_measurable hu)).trans
    (liminf_le_of_frequently_le' (Eventually.of_forall (layerEnergy_integral_bound hu G)).frequently)

theorem actualBV_superlevel_perimeter_bound {d:ℕ} {u:BVSpace d→ℝ}
    (hu:LocallyIntegrable u volume) (G:PolarGradient univ u) (t:ℝ)
    (ht:liminf (fun n=>layerEnergy u n t) atTop<⊤) (htn:∀ᵐ x ∂volume,u x≠t)
    {δ:ℝ} (hδ:0<δ):
    ∃ H:PolarGradient univ (superlevelIndicator u t),
      H.mass univ≤ ENNReal.ofReal (3*(d:ℝ)*((liminf (fun n=>layerEnergy u n t) atTop).toReal+δ)):=by
  let E:=liminf (fun n=>layerEnergy u n t) atTop
  let C:=E.toReal+δ
  have hC:0≤ C:=by unfold C;positivity
  have hlt:E< ENNReal.ofReal C:=by
    have HH:ENNReal.ofReal C=E+ENNReal.ofReal δ:=by
      unfold C
      rw [ENNReal.ofReal_add ENNReal.toReal_nonneg hδ.le,ENNReal.ofReal_toReal ht.ne]
    rw [HH]
    exact ENNReal.lt_add_right ht.ne (ENNReal.ofReal_pos.mpr hδ).ne'
  have hfreq:∃ᶠ n:ℕ in atTop,layerEnergy u n t< ENNReal.ofReal C:=frequently_lt_of_liminf_lt (by isBoundedDefault) hlt
  have hLoc:=superlevelIndicator_locallyIntegrable hu t
  obtain ⟨H,hH⟩:=actualGradient_of_sup_actions (superlevelIndicator u t) hLoc (fun _=>C) (fun _=>hC) (by
    intro i φ B hB hb
    let v:=EuclideanSpace.single i (1:ℝ)
    have hv:‖v‖=1:=by simp [v]
    change ‖-(∫ x,superlevelIndicator u t x*fderiv ℝ φ.1 x v)‖≤ C*B
    rw [norm_neg]
    apply le_of_tendsto_of_frequently (layerApprox_test_tends hu htn φ.1 φ.2.1 φ.2.2 v).norm
    apply hfreq.mono
    intro n hn
    have hSm:=layerApprox_smooth hu n t
    have hEnergy:=layerApprox_energy_integrable hu G n t
    have hEn:(∫ x,‖fderiv ℝ (layerApprox u n t) x‖) ≤ C:=by
      have HH:=ENNReal.toReal_mono ENNReal.ofReal_ne_top hn.le
      rwa [ENNReal.toReal_ofReal hC,←show ENNReal.ofReal (∫ x,‖fderiv ℝ (layerApprox u n t) x‖)=layerEnergy u n t from by
        rw [ofReal_integral_eq_lintegral_ofReal hEnergy (Eventually.of_forall fun _=>norm_nonneg _)]
        simp_rw [layerApprox_deriv_energy hu];rfl,ENNReal.toReal_ofReal (integral_nonneg fun _=>norm_nonneg _)] at HH
    rw [smooth_test_ibp hSm (φ.2.1.of_le (by norm_num)) φ.2.2 v,norm_neg]
    refine (norm_integral_le_integral_norm _).trans ?_
    calc
      _ ≤ ∫ x,B*‖fderiv ℝ (layerApprox u n t) x‖:=by
        apply integral_mono_of_nonneg (Eventually.of_forall fun _=>norm_nonneg _) (hEnergy.const_mul B)
        apply Eventually.of_forall
        intro x
        change ‖fderiv ℝ (layerApprox u n t) x v *φ.1 x‖ ≤ B*‖fderiv ℝ (layerApprox u n t) x‖
        rw [norm_mul]
        have Hderiv:‖fderiv ℝ (layerApprox u n t) x v‖≤‖fderiv ℝ (layerApprox u n t) x‖:=
          (ContinuousLinearMap.le_opNorm _ _).trans_eq (by rw [hv,mul_one])
        exact (mul_le_mul Hderiv (show ‖φ.1 x‖≤ B from hb x) (norm_nonneg _) (norm_nonneg _)).trans_eq (mul_comm _ _)
      _ = B*(∫ x,‖fderiv ℝ (layerApprox u n t) x‖):=integral_const_mul _ _
      _ ≤ B*C:=mul_le_mul_of_nonneg_left hEn hB
      _ = C*B:=mul_comm _ _)
  refine ⟨H,hH.trans_eq ?_⟩
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [show (d:ℝ≥0∞)=ENNReal.ofReal (d:ℝ) by simp,←ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

end
end R136

end

/-! ## R136.BVHighLevelSmallPerimeter -/

@[expose] public section
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1500000

/-- Arbitrarily high actual superlevels can be chosen with arbitrarily small
actual perimeter. This follows from the integrated ramp bound and the
quantitative distributional closure theorem. -/
theorem actualBV_high_level_small_perimeter {d:ℕ} {u:BVSpace d→ℝ}
    (hu:LocallyIntegrable u volume) (G:PolarGradient univ u)
    (R:ℝ) {η:ℝ} (hη:0<η):
    ∃ t:ℝ,R< t ∧ ∃ H:PolarGradient univ (superlevelIndicator u t),
      H.mass univ≤ ENNReal.ofReal (6*(d:ℝ)*η):=by
  let F:=fun t:ℝ=>liminf (fun n=>layerEnergy u n t) atTop
  have hF:Measurable F:=Measurable.liminf (layerEnergy_measurable hu)
  have hInt:(∫⁻ t:ℝ,F t)<⊤:=(layerEnergy_liminf_integral_bound hu G).trans_lt (ENNReal.mul_lt_top (by norm_num) G.finite)
  let B:Set ℝ:={t|ENNReal.ofReal η≤ F t}
  let J:=Ioi R\B
  have hB:MeasurableSet B:=measurableSet_le measurable_const hF
  have hJ:MeasurableSet J:=measurableSet_Ioi.diff hB
  have hBfin:volume B<⊤:=
    (meas_ge_le_lintegral_div (μ:=volume) hF.aemeasurable (ENNReal.ofReal_pos.mpr hη).ne' ENNReal.ofReal_ne_top).trans_lt
      (ENNReal.div_lt_top hInt.ne (ENNReal.ofReal_pos.mpr hη).ne')
  have hJne:volume J≠0:=by
    intro h0
    have hsub:Ioi R⊆J∪B:=fun t ht=>by
      by_cases h:t∈B
      · exact Or.inr h
      · exact Or.inl ⟨ht,h⟩
    have H:volume (Ioi R)≤ volume J+volume B:=(measure_mono hsub).trans (measure_union_le J B)
    rw [Real.volume_Ioi,h0,zero_add] at H
    exact (not_le_of_gt hBfin) H
  letI:NeBot (ae (volume.restrict J)):=ae_restrict_neBot.mpr hJne
  obtain ⟨t,ht,hne⟩:=((ae_restrict_mem (μ:=volume) hJ).and
    (ae_restrict_of_ae (ae_superlevel_nonatom hu.aestronglyMeasurable.aemeasurable))).exists
  have htR:R< t:=ht.1
  have hFlt:F t< ENNReal.ofReal η:=lt_of_not_ge ht.2
  obtain ⟨H,hH⟩:=actualBV_superlevel_perimeter_bound hu G t (hFlt.trans ENNReal.ofReal_lt_top) hne hη
  refine ⟨t,htR,H,hH.trans ?_⟩
  apply ENNReal.ofReal_le_ofReal
  have hFreal:(F t).toReal≤η:=(ENNReal.toReal_mono ENNReal.ofReal_ne_top hFlt.le).trans_eq (ENNReal.toReal_ofReal hη.le)
  nlinarith [show 0≤(d:ℝ) by positivity]

end
end R136

end

/-! ## R136.BVUpperDensityHausdorff -/

@[expose] public section
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1600000

def codimUpperDensitySet {d:ℕ} (μ:Measure (X d)) (c:ℝ≥0∞) (n:ℕ):Set (X d):=
  {x|∀ ε:ℝ,0<ε→∃ r:ℝ,0< r ∧ r≤ε ∧ c*(ENNReal.ofReal r)^n≤μ (ball x r)}

lemma density_disjoint_cover {d:ℕ} (μ:Measure (X d)) (c:ℝ≥0∞) (n:ℕ) {ε:ℝ} (hε:0<ε):
    ∃ U:Set (X d×ℝ),U.Countable ∧
      (∀ a∈U,0< a.2 ∧ a.2≤ε ∧ c*(ENNReal.ofReal a.2)^n≤μ (ball a.1 a.2)) ∧
      U.PairwiseDisjoint (fun a=>ball a.1 a.2) ∧
      codimUpperDensitySet μ c n⊆⋃a∈U,ball a.1 (3*a.2):=by
  let T:Set (X d×ℝ):={a|0< a.2 ∧ a.2≤ε ∧ c*(ENNReal.ofReal a.2)^n≤μ (ball a.1 a.2)}
  obtain ⟨U,hUT,hdisj,hcov⟩:=Vitali.exists_disjoint_subfamily_covering_enlargement
    (fun a:X d×ℝ=>ball a.1 a.2) T Prod.snd 2 (by norm_num)
    (fun a ha=>ha.1.le) ε
    (fun a ha=>ha.2.1) (fun a ha=>⟨a.1,mem_ball_self ha.1⟩)
  have hcount:U.Countable:=hdisj.countable_of_isOpen (fun _ _=>isOpen_ball)
    (fun a ha=>⟨a.1,mem_ball_self (hUT ha).1⟩)
  refine ⟨U,hcount,fun a ha=>hUT ha,hdisj,?_⟩
  intro x hx
  obtain ⟨r,hr,hrε,hμ⟩:=hx ε hε
  obtain ⟨b,hb,hint,hR⟩:=hcov (x,r) ⟨hr,hrε,hμ⟩
  obtain ⟨z,hzx,hzb⟩:=hint
  refine mem_iUnion.mpr ⟨b,mem_iUnion.mpr ⟨hb,?_⟩⟩
  change dist x b.1<3*b.2
  have H:=dist_triangle x z b.1
  rw [dist_comm x z] at H
  change dist z x< r at hzx
  change dist z b.1< b.2 at hzb
  change r≤2*b.2 at hR
  linarith only [H,hzx,hzb,hR]

/-- A positive upper n-density of a finite measure lies in a set of finite
n-dimensional Hausdorff measure. Quantitative bound via actual countable
Vitali coverings, including n=0. -/
theorem codimUpperDensitySet_hausdorff_le {d:ℕ} (μ:Measure (X d)) [IsFiniteMeasure μ]
    {c:ℝ≥0∞} (hc:0< c) (hct:c≠⊤) (n:ℕ):
    μH[(n:ℝ)] (codimUpperDensitySet μ c n) ≤ (6:ℝ≥0∞)^n*μ univ/c:=by
  let r(k:ℕ):ℝ:=1/((k:ℝ)+1)
  have hR(k:ℕ):0< r k:=by unfold r;positivity
  choose U hcount hU hD hcov using (fun k:ℕ=>density_disjoint_cover μ c n (hR k))
  letI(k:ℕ):Countable (U k):=hcount k
  let D(k:ℕ)(a:U k):Set (X d):=ball a.1.1 (3*a.1.2)
  have hDiam(k:ℕ)(a:U k):Metric.ediam (D k a)≤6*ENNReal.ofReal a.1.2:=by
    unfold D
    refine Metric.ediam_ball_le.trans_eq ?_
    rw [ENNReal.ofReal_mul (by norm_num:0≤(3:ℝ)),ENNReal.ofReal_ofNat]
    ring
  have hRD:Tendsto (fun k=>6*ENNReal.ofReal (r k)) atTop (𝓝 0):=by
    simpa [r,Function.comp_def] using ((ENNReal.continuous_const_mul (a:=6) (by norm_num)).continuousAt.tendsto.comp
      (ENNReal.continuous_ofReal.continuousAt.tendsto.comp tendsto_one_div_add_atTop_nhds_zero_nat))
  have HC:=hausdorffMeasure_le_liminf_tsum (n:ℝ) (codimUpperDensitySet μ c n)
    (fun k=>6*ENNReal.ofReal (r k)) hRD D
    (Eventually.of_forall (fun k a=>(hDiam k a).trans (mul_le_mul_right (ENNReal.ofReal_le_ofReal (hU k a.1 a.2).2.1) _)))
    (Eventually.of_forall (fun k=>by simpa only [iUnion_subtype] using hcov k))
  refine HC.trans (liminf_le_of_frequently_le' (Eventually.of_forall fun k=>?_).frequently)
  have Hbudget:(∑' a:U k,c*(ENNReal.ofReal a.1.2)^n)≤μ univ:=by
    have H:(∑' a:U k,c*(ENNReal.ofReal a.1.2)^n)≤∑' a:U k,μ (ball a.1.1 a.1.2):=
      ENNReal.tsum_le_tsum (fun a=>(hU k a.1 a.2).2.2)
    rw [←measure_biUnion (hcount k) (hD k) (fun _ _=>measurableSet_ball)] at H
    exact H.trans (measure_mono (subset_univ _))
  rw [ENNReal.tsum_mul_left] at Hbudget
  have Hsmall:(∑' a:U k,(ENNReal.ofReal a.1.2)^n)≤μ univ/c:=
    (ENNReal.le_div_iff_mul_le (Or.inl hc.ne') (Or.inl hct)).mpr (by simpa only [mul_comm] using Hbudget)
  calc
    _ ≤ ∑' a:U k,((6:ℝ≥0∞)*ENNReal.ofReal a.1.2)^n:=by
      simp only [ENNReal.rpow_natCast]
      exact ENNReal.tsum_le_tsum fun a=>pow_le_pow_left' (hDiam k a) n
    _ = (6:ℝ≥0∞)^n*(∑' a:U k,(ENNReal.ofReal a.1.2)^n):=by simp_rw [mul_pow,ENNReal.tsum_mul_left]
    _ ≤ _:=by rw [mul_div_assoc];exact mul_le_mul_right Hsmall _

end
end R136

end

/-! ## R136.BVVanishingDensityBudget -/

@[expose] public section
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1500000
lemma fixedScale_density_disjoint_cover {d:ℕ} (μ:Measure (X d)) (c:ℝ≥0∞) (n:ℕ) {ε:ℝ} (hε:0<ε) (S:Set (X d))
    (hw:∀x∈S,∃ r:ℝ,0< r ∧ r≤ε ∧ c*(ENNReal.ofReal r)^n≤μ (ball x r)):
    ∃ U:Set (X d×ℝ),U.Countable ∧
      (∀ a∈U,0< a.2 ∧ a.2≤ε ∧ c*(ENNReal.ofReal a.2)^n≤μ (ball a.1 a.2)) ∧
      U.PairwiseDisjoint (fun a=>ball a.1 a.2) ∧
      S⊆⋃a∈U,ball a.1 (3*a.2):=by
  let T:Set (X d×ℝ):={a|0< a.2 ∧ a.2≤ε ∧ c*(ENNReal.ofReal a.2)^n≤μ (ball a.1 a.2)}
  obtain ⟨U,hUT,hdisj,hcov⟩:=Vitali.exists_disjoint_subfamily_covering_enlargement
    (fun a:X d×ℝ=>ball a.1 a.2) T Prod.snd 2 (by norm_num)
    (fun a ha=>ha.1.le) ε
    (fun a ha=>ha.2.1) (fun a ha=>⟨a.1,mem_ball_self ha.1⟩)
  have hcount:U.Countable:=hdisj.countable_of_isOpen (fun _ _=>isOpen_ball)
    (fun a ha=>⟨a.1,mem_ball_self (hUT ha).1⟩)
  refine ⟨U,hcount,fun a ha=>hUT ha,hdisj,?_⟩
  intro x hx
  obtain ⟨r,hr,hrε,hμ⟩:=hw x hx
  obtain ⟨b,hb,hint,hR⟩:=hcov (x,r) ⟨hr,hrε,hμ⟩
  obtain ⟨z,hzx,hzb⟩:=hint
  refine mem_iUnion.mpr ⟨b,mem_iUnion.mpr ⟨hb,?_⟩⟩
  change dist x b.1<3*b.2
  have H:=dist_triangle x z b.1
  rw [dist_comm x z] at H
  change dist z x< r at hzx
  change dist z b.1< b.2 at hzb
  change r≤2*b.2 at hR
  linarith only [H,hzx,hzb,hR]

/-- A set admitting shrinking-radius density certificates with vanishing
total variation budgets has zero Hausdorff measure. -/
theorem hausdorff_null_of_vanishing_density_budget {d:ℕ} (μ:ℕ→Measure (X d))
    (hM:Tendsto (fun k=>(μ k) univ) atTop (𝓝 0)) (r:ℕ→ℝ) (hR:∀ k,0< r k)
    (hRt:Tendsto r atTop (𝓝 0)) (S:Set (X d)) {c:ℝ≥0∞} (hc:0< c) (hct:c≠⊤) (n:ℕ)
    (hw:∀ k (x:X d),x∈S→∃ s:ℝ,0< s ∧ s≤ r k ∧ c*(ENNReal.ofReal s)^n≤(μ k) (ball x s)):
    μH[(n:ℝ)] S=0:=by
  choose U hcount hU hD hcov using (fun k:ℕ=>fixedScale_density_disjoint_cover (μ k) c n (hR k) S (hw k))
  letI(k:ℕ):Countable (U k):=hcount k
  let D(k:ℕ)(a:U k):Set (X d):=ball a.1.1 (3*a.1.2)
  have hDiam(k:ℕ)(a:U k):Metric.ediam (D k a)≤6*ENNReal.ofReal a.1.2:=by
    unfold D
    refine Metric.ediam_ball_le.trans_eq ?_
    rw [ENNReal.ofReal_mul (by norm_num:0≤(3:ℝ)),ENNReal.ofReal_ofNat]
    ring
  have hRD:Tendsto (fun k=>6*ENNReal.ofReal (r k)) atTop (𝓝 0):=by
    simpa [Function.comp_def] using ((ENNReal.continuous_const_mul (a:=6) (by norm_num)).continuousAt.tendsto.comp
      (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hRt))
  have HC:=hausdorffMeasure_le_liminf_tsum (n:ℝ) S
    (fun k=>6*ENNReal.ofReal (r k)) hRD D
    (Eventually.of_forall (fun k a=>(hDiam k a).trans (mul_le_mul_right (ENNReal.ofReal_le_ofReal (hU k a.1 a.2).2.1) _)))
    (Eventually.of_forall (fun k=>by simpa only [iUnion_subtype] using hcov k))
  have hcost(k:ℕ):(∑' a:U k,Metric.ediam (D k a)^(n:ℝ))≤(6:ℝ≥0∞)^n*(μ k) univ/c:=by
    have Hbudget:(∑' a:U k,c*(ENNReal.ofReal a.1.2)^n)≤(μ k) univ:=by
      have H:(∑' a:U k,c*(ENNReal.ofReal a.1.2)^n)≤∑' a:U k,(μ k) (ball a.1.1 a.1.2):=
        ENNReal.tsum_le_tsum (fun a=>(hU k a.1 a.2).2.2)
      rw [←measure_biUnion (hcount k) (hD k) (fun _ _=>measurableSet_ball)] at H
      exact H.trans (measure_mono (subset_univ _))
    rw [ENNReal.tsum_mul_left] at Hbudget
    have Hsmall:(∑' a:U k,(ENNReal.ofReal a.1.2)^n)≤(μ k) univ/c:=
      (ENNReal.le_div_iff_mul_le (Or.inl hc.ne') (Or.inl hct)).mpr (by simpa only [mul_comm] using Hbudget)
    calc
      _ ≤ ∑' a:U k,((6:ℝ≥0∞)*ENNReal.ofReal a.1.2)^n:=by
        simp only [ENNReal.rpow_natCast]
        exact ENNReal.tsum_le_tsum fun a=>pow_le_pow_left' (hDiam k a) n
      _ = (6:ℝ≥0∞)^n*(∑' a:U k,(ENNReal.ofReal a.1.2)^n):=by simp_rw [mul_pow,ENNReal.tsum_mul_left]
      _ ≤ _:=by rw [mul_div_assoc];exact mul_le_mul_right Hsmall _
  have HT:Tendsto (fun k=> (6:ℝ≥0∞)^n*(μ k) univ/c) atTop (𝓝 0):=by
    have HB:Tendsto (fun k=> (6:ℝ≥0∞)^n*(μ k) univ) atTop (𝓝 0):=by
      simpa [Function.comp_def] using ((ENNReal.continuous_const_mul (a:=(6:ℝ≥0∞)^n) (by simp)).continuousAt.tendsto.comp hM)
    simpa only [div_eq_mul_inv,zero_mul,Function.comp_def] using ((ENNReal.continuous_mul_const (a:=c⁻¹) (ENNReal.inv_ne_top.mpr hc.ne')).continuousAt.tendsto.comp HB)
  have hlim:liminf (fun k=>∑' a:U k,Metric.ediam (D k a)^(n:ℝ)) atTop≤0:=
    (liminf_le_liminf (Eventually.of_forall hcost)).trans_eq HT.liminf_eq
  exact le_antisymm (HC.trans hlim) (zero_le)

end
end R136

end

/-! ## R136.BVAffineBall -/

@[expose] public section
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical Convolution
noncomputable section
set_option maxHeartbeats 1900000

lemma rescaleHomeo_dist {d:ℕ} (c x y:BVSpace d) {r:ℝ} (hr:0< r):
    dist (rescaleHomeo c r hr.ne' x) (rescaleHomeo c r hr.ne' y)=r*dist x y:=by
  rw [rescaleHomeo_apply,rescaleHomeo_apply,dist_eq_norm,dist_eq_norm,
    show (c+r•x)-(c+r•y)=r•(x-y) by rw [smul_sub];abel,norm_smul,Real.norm_eq_abs,abs_of_pos hr]

lemma rescaleHomeo_ball_preimage {d:ℕ} (c x:BVSpace d) {r:ℝ} (hr:0< r) (s:ℝ):
    (rescaleHomeo c r hr.ne') ⁻¹' (ball (rescaleHomeo c r hr.ne' x) (r*s))=ball x s:=by
  ext y
  change dist (rescaleHomeo c r hr.ne' y) (rescaleHomeo c r hr.ne' x)< r*s ↔ dist y x< s
  rw [rescaleHomeo_dist c y x hr,mul_lt_mul_iff_of_pos_left hr]

lemma rescaleHomeo_ball_image {d:ℕ} (c x:BVSpace d) {r:ℝ} (hr:0< r) (s:ℝ):
    (rescaleHomeo c r hr.ne') '' (ball x s)=ball (rescaleHomeo c r hr.ne' x) (r*s):=by
  rw [←rescaleHomeo_ball_preimage c x hr s,Set.image_preimage_eq _ (rescaleHomeo c r hr.ne').surjective]

lemma rescaleHomeo_ball_volume {d:ℕ} (c x:BVSpace d) {r:ℝ} (hr:0< r) (s:ℝ):
    volume (ball x s)=(ENNReal.ofReal (r^d))⁻¹*volume (ball (rescaleHomeo c r hr.ne' x) (r*s)):=by
  have H:=congrArg (fun μ:Measure (BVSpace d)=>μ (ball (rescaleHomeo c r hr.ne' x) (r*s))) (rescaleHomeo_map_volume c hr)
  change Measure.map (rescaleHomeo c r hr.ne') volume (ball (rescaleHomeo c r hr.ne' x) (r*s))=(ENNReal.ofReal (r^d))⁻¹ • volume (ball (rescaleHomeo c r hr.ne' x) (r*s)) at H
  rw [Measure.map_apply (rescaleHomeo c r hr.ne').continuous.measurable measurableSet_ball,smul_eq_mul,rescaleHomeo_ball_preimage c x hr s] at H
  exact H

lemma affine_ball_integral {d:ℕ} (c x:BVSpace d) {r:ℝ} (hr:0< r) (s:ℝ) (f:BVSpace d→ℝ):
    (∫ y in ball x s,f (rescaleHomeo c r hr.ne' y))=(r^d)⁻¹*(∫ y in ball (rescaleHomeo c r hr.ne' x) (r*s),f y):=by
  let T:=rescaleHomeo c r hr.ne'
  let Q:=ball (T x) (r*s)
  rw [←integral_indicator measurableSet_ball,←integral_indicator (measurableSet_ball (x:=T x) (ε:=r*s))]
  have H:(fun y=> (ball x s).indicator (fun y=>f (T y)) y)=fun y=>(Q.indicator f) (T y):=by
    funext y
    by_cases hy:y∈ball x s
    · have hy':T y∈Q:=by
        change y∈T ⁻¹' Q
        rw [rescaleHomeo_ball_preimage c x hr s];exact hy
      rw [indicator_of_mem hy,indicator_of_mem hy']
    · have hy':T y∉Q:=by
        change y∉T ⁻¹' Q
        rw [rescaleHomeo_ball_preimage c x hr s];exact hy
      rw [indicator_of_notMem hy,indicator_of_notMem hy']
  rw [H]
  exact affine_integral c hr (Q.indicator f)

lemma affine_ball_lintegral {d:ℕ} (c x:BVSpace d) {r:ℝ} (hr:0< r) (s:ℝ) (f:BVSpace d→ℝ≥0∞):
    (∫⁻ y in ball x s,f (rescaleHomeo c r hr.ne' y))=(ENNReal.ofReal (r^d))⁻¹*(∫⁻ y in ball (rescaleHomeo c r hr.ne' x) (r*s),f y):=by
  let T:=rescaleHomeo c r hr.ne'
  let Q:=ball (T x) (r*s)
  rw [←lintegral_indicator measurableSet_ball,←lintegral_indicator (measurableSet_ball (x:=T x) (ε:=r*s))]
  have H:(fun y=> (ball x s).indicator (fun y=>f (T y)) y)=fun y=>(Q.indicator f) (T y):=by
    funext y
    by_cases hy:y∈ball x s
    · have hy':T y∈Q:=by
        change y∈T ⁻¹' Q
        rw [rescaleHomeo_ball_preimage c x hr s];exact hy
      rw [indicator_of_mem hy,indicator_of_mem hy']
    · have hy':T y∉Q:=by
        change y∉T ⁻¹' Q
        rw [rescaleHomeo_ball_preimage c x hr s];exact hy
      rw [indicator_of_notMem hy,indicator_of_notMem hy']
  rw [H]
  calc
    _ = ∫⁻ y,Q.indicator f y ∂Measure.map T volume := (lintegral_map_equiv (Q.indicator f) T.toMeasurableEquiv).symm
    _ = _ := by rw [rescaleHomeo_map_volume c hr,lintegral_smul_measure,smul_eq_mul]

lemma affine_ballAvg {d:ℕ} (c x:BVSpace d) {r:ℝ} (hr:0< r) {s:ℝ} (hs:0< s) (f:BVSpace d→ℝ):
    ballAvg (fun y=>f (rescaleHomeo c r hr.ne' y)) x s=ballAvg f (rescaleHomeo c r hr.ne' x) (r*s):=by
  unfold ballAvg
  rw [affine_ball_integral c x hr s f,rescaleHomeo_ball_volume c x hr s,ENNReal.toReal_mul,ENNReal.toReal_inv,ENNReal.toReal_ofReal (pow_nonneg hr.le _)]
  exact mul_div_mul_left _ _ (inv_ne_zero (pow_pos hr _).ne')

lemma affine_posBallAvg {d:ℕ} (c x:BVSpace d) {r:ℝ} (hr:0< r) {s:ℝ} (hs:0< s) (f:BVSpace d→ℝ≥0∞):
    posBallAvg (fun y=>f (rescaleHomeo c r hr.ne' y)) x s=posBallAvg f (rescaleHomeo c r hr.ne' x) (r*s):=by
  have h0:ENNReal.ofReal (r^d)≠0:=ENNReal.ofReal_ne_zero_iff.mpr (pow_pos hr _)
  have ht:ENNReal.ofReal (r^d)≠⊤:=ENNReal.ofReal_ne_top
  unfold posBallAvg
  rw [affine_ball_lintegral c x hr s f,rescaleHomeo_ball_volume c x hr s]
  rw [ENNReal.mul_div_mul_left _ _ (ENNReal.inv_ne_zero.mpr ht) (ENNReal.inv_ne_top.mpr h0)]

lemma rescaleDatum_ballAvg {d:ℕ} {u:BVSpace d→ℝ} (hu:LocallyIntegrable u volume)
    (c x:BVSpace d) {r a:ℝ} (hr:0< r) (ha:0< a) {s:ℝ} (hs:0< s):
    ballAvg (rescaleDatum u c r a 0 hr.ne') x s=ballAvg u (rescaleHomeo c r hr.ne' x) (r*s)/a:=by
  have heq:rescaleDatum u c r a 0 hr.ne'=fun y=>a⁻¹*u (rescaleHomeo c r hr.ne' y):=by funext y;simp [rescaleDatum,div_eq_inv_mul]
  rw [heq]
  unfold ballAvg
  rw [integral_const_mul,affine_ball_integral c x hr s u,rescaleHomeo_ball_volume c x hr s,ENNReal.toReal_mul,ENNReal.toReal_inv,ENNReal.toReal_ofReal (pow_nonneg hr.le _)]
  have hV:0<(volume (ball (rescaleHomeo c r hr.ne' x) (r*s))).toReal:=ENNReal.toReal_pos (measure_ball_pos volume _ (mul_pos hr hs)).ne' measure_ball_lt_top.ne
  field_simp [hr.ne',ha.ne',hV.ne'] <;> ring

end
end R136

end

/-! ## R136.BVAffineStrongApprox -/

@[expose] public section
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical Convolution
noncomputable section
set_option maxHeartbeats 1200000

lemma posBallAvg_const_mul {d:ℕ} (f:BVSpace d→ℝ≥0∞) (x:BVSpace d) (s:ℝ) (c:ℝ≥0∞) (hc:c≠⊤):
    posBallAvg (fun y=>c*f y) x s=c*posBallAvg f x s:=by
  unfold posBallAvg
  rw [lintegral_const_mul' _ _ hc]
  simp only [div_eq_mul_inv,mul_assoc]

lemma strongApproxValue_rescale {d:ℕ} {u:BVSpace d→ℝ} (c y:BVSpace d) {r a L:ℝ}
    (hr:0< r) (ha:0< a) (h:strongApproxValue u (rescaleHomeo c r hr.ne' y) L):
    strongApproxValue (rescaleDatum u c r a 0 hr.ne') y (L/a):=by
  unfold strongApproxValue at *
  have hR:Tendsto (fun s:ℝ=>r*s) (𝓝[>] 0) (𝓝[>] (0:ℝ)):=by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,?_⟩
    · have he : (fun s : ℝ => r*s) = (fun _ : ℝ => r) * id := by
        funext s; simp only [Pi.mul_apply,id_eq]
      rw [he]
      have H : Continuous (fun s : ℝ => r*s) := by fun_prop
      rw [←he]
      simpa only [mul_zero] using (H.continuousAt (x:=(0:ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with s hs
      exact mul_pos hr hs
  have H:=h.comp hR
  have H':Tendsto (fun s=>ENNReal.ofReal a⁻¹*posBallAvg (fun z=>ENNReal.ofReal |u z-L|) (rescaleHomeo c r hr.ne' y) (r*s))
      (𝓝[>] 0) (𝓝 0):=by
    simpa [Function.comp_def] using (ENNReal.continuous_const_mul (a:=ENNReal.ofReal a⁻¹) ENNReal.ofReal_ne_top).continuousAt.tendsto.comp H
  apply H'.congr'
  filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with s hs
  have E:(fun z=>ENNReal.ofReal |rescaleDatum u c r a 0 hr.ne' z-L/a|)=
      fun z=>ENNReal.ofReal a⁻¹*ENNReal.ofReal |u (rescaleHomeo c r hr.ne' z)-L|:=by
    funext z
    rw [show rescaleDatum u c r a 0 hr.ne' z-L/a=a⁻¹*(u (rescaleHomeo c r hr.ne' z)-L) by simp [rescaleDatum,div_eq_inv_mul];ring,
      abs_mul,abs_of_nonneg (inv_nonneg.mpr ha.le),ENNReal.ofReal_mul (inv_nonneg.mpr ha.le)]
  rw [E,posBallAvg_const_mul _ _ _ _ ENNReal.ofReal_ne_top,affine_posBallAvg c y hr hs (fun z=>ENNReal.ofReal |u z-L|)]

end
end R136

end

/-! ## R136.BVRescaleLocalMass -/

@[expose] public section
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical Convolution
noncomputable section
set_option maxHeartbeats 2100000

def normalizationScale {d:ℕ} {u:BVSpace d→ℝ} (G:PolarGradient univ u) (c:BVSpace d) (r:ℝ):ℝ:=
  r*((G.mass (closedBall c r)).toReal)/(r^d)

lemma normalizationScale_pos {d:ℕ} {u:BVSpace d→ℝ} (G:PolarGradient univ u) (c:BVSpace d)
    {r:ℝ} (hr:0< r) (hm:0< G.mass (closedBall c r)):
    0< normalizationScale G c r :=by
  letI:IsFiniteMeasure G.mass:=⟨G.finite⟩
  have ht:0<(G.mass (closedBall c r)).toReal:=ENNReal.toReal_pos hm.ne' (measure_ne_top _ _)
  unfold normalizationScale
  positivity

lemma normalizationScale_coeff {d:ℕ} {u:BVSpace d→ℝ} (G:PolarGradient univ u) (c:BVSpace d)
    {r:ℝ} (hr:0< r) (hm:0< G.mass (closedBall c r)):
    r/(r^d*normalizationScale G c r)=((G.mass (closedBall c r)).toReal)⁻¹:=by
  letI:IsFiniteMeasure G.mass:=⟨G.finite⟩
  have ht:0<(G.mass (closedBall c r)).toReal:=ENNReal.toReal_pos hm.ne' (measure_ne_top _ _)
  unfold normalizationScale
  field_simp [hr.ne',ht.ne']

def normalizedPolar {d:ℕ} {u:BVSpace d→ℝ} (hu:LocallyIntegrable u volume)
    (G:PolarGradient univ u) (c:BVSpace d) {r:ℝ} (hr:0< r) (hm:0< G.mass (closedBall c r)):
    PolarGradient univ (rescaleDatum u c r (normalizationScale G c r) 0 hr.ne'):=
  rescalePolarGradient hu G c hr (normalizationScale_pos G c hr hm) 0

lemma normalizedPolar_mass {d:ℕ} {u:BVSpace d→ℝ} (hu:LocallyIntegrable u volume)
    (G:PolarGradient univ u) (c:BVSpace d) {r:ℝ} (hr:0< r) (hm:0< G.mass (closedBall c r))
    {S:Set (BVSpace d)} (hS:MeasurableSet S):
    (normalizedPolar hu G c hr hm).mass S=G.mass ((rescaleHomeo c r hr.ne') '' S)/G.mass (closedBall c r):=by
  letI:IsFiniteMeasure G.mass:=⟨G.finite⟩
  unfold normalizedPolar
  rw [rescalePolarGradient_mass hu G c hr (normalizationScale_pos G c hr hm) 0 hS,normalizationScale_coeff G c hr hm,
    ENNReal.ofReal_inv_of_pos (ENNReal.toReal_pos hm.ne' (measure_ne_top _ _)),ENNReal.ofReal_toReal (measure_ne_top _ _),ENNReal.div_eq_inv_mul]

lemma normalizedPolar_ball_mass_up {d:ℕ} {u:BVSpace d→ℝ} (hu:LocallyIntegrable u volume)
    (G:PolarGradient univ u) (c:BVSpace d) {r:ℝ} (hr:0< r) (hm:0< G.mass (closedBall c r)):
    (normalizedPolar hu G c hr hm).mass (ball 0 1)  ≤  1:=by
  letI:IsFiniteMeasure G.mass:=⟨G.finite⟩
  rw [normalizedPolar_mass hu G c hr hm measurableSet_ball,rescaleHomeo_ball_image c 0 hr 1,rescaleHomeo_apply,smul_zero,add_zero,mul_one]
  apply (ENNReal.div_le_iff_le_mul (Or.inr ENNReal.one_ne_top) (Or.inl (measure_ne_top _ _))).mpr
  rw [one_mul]
  exact measure_mono ball_subset_closedBall

lemma normalizedPolar_ball_mass_low {d:ℕ} {u:BVSpace d→ℝ} (hu:LocallyIntegrable u volume)
    (G:PolarGradient univ u) (c:BVSpace d) {r:ℝ} (hr:0< r) (hm:0< G.mass (closedBall c r))
    {q:ℝ≥0∞} (hDouble:q*G.mass (closedBall c r)  ≤  G.mass (closedBall c (r/4))):
    q  ≤  (normalizedPolar hu G c hr hm).mass (ball 0 (1/2)):=by
  letI:IsFiniteMeasure G.mass:=⟨G.finite⟩
  rw [normalizedPolar_mass hu G c hr hm measurableSet_ball,rescaleHomeo_ball_image c 0 hr (1/2),rescaleHomeo_apply,smul_zero,add_zero]
  have H:=hDouble.trans (measure_mono (closedBall_subset_ball (by linarith: r/4< r*(1/2))))
  exact (ENNReal.le_div_iff_mul_le (Or.inl hm.ne') (Or.inl (measure_ne_top _ _))).mpr H

lemma normalizedPolar_bad_mass {d:ℕ} {u:BVSpace d→ℝ} (hu:LocallyIntegrable u volume)
    (G:PolarGradient univ u) (c:BVSpace d) {r:ℝ} (hr:0< r) (hm:0< G.mass (closedBall c r))
    {E:Set (BVSpace d)} (hE:MeasurableSet E):
    (normalizedPolar hu G c hr hm).mass (ball 0 1\(rescaleHomeo c r hr.ne') ⁻¹' E)  ≤ 
      G.mass (Eᶜ∩closedBall c r)/G.mass (closedBall c r):=by
  let T:=rescaleHomeo c r hr.ne'
  rw [normalizedPolar_mass hu G c hr hm (measurableSet_ball.diff (hE.preimage T.continuous.measurable))]
  apply ENNReal.div_le_div_right
  apply measure_mono
  rintro _ ⟨y,hy,rfl⟩
  refine ⟨hy.2,?_⟩
  have H:T y∈T '' ball 0 1:=⟨y,hy.1,rfl⟩
  rw [rescaleHomeo_ball_image c 0 hr 1,rescaleHomeo_apply,smul_zero,add_zero,mul_one] at H
  exact ball_subset_closedBall H

lemma normalizedPolar_error {d:ℕ} {u:BVSpace d→ℝ} (hu:LocallyIntegrable u volume)
    (G:PolarGradient univ u) (c e:BVSpace d) {r:ℝ} (hr:0< r) (hm:0< G.mass (closedBall c r)):
    ENNReal.ofReal (∫ x in ball 0 1,‖(normalizedPolar hu G c hr hm).polar x-e‖ ∂(normalizedPolar hu G c hr hm).mass)  ≤ 
      (∫⁻ x in closedBall c r,ENNReal.ofReal ‖G.polar x-e‖ ∂G.mass)/G.mass (closedBall c r):=by
  letI:IsFiniteMeasure G.mass:=⟨G.finite⟩
  let H:=normalizedPolar hu G c hr hm
  let T:=rescaleHomeo c r hr.ne'
  let M:=G.mass (closedBall c r)
  let f:=fun x:BVSpace d=>ENNReal.ofReal ‖G.polar x-e‖
  have hi:Integrable (fun x=>‖H.polar x-e‖) (H.mass.restrict (ball 0 1)):=polar_error_integrable H e _
  change ENNReal.ofReal (∫ x in ball 0 1,‖H.polar x-e‖ ∂H.mass)  ≤  _
  rw [ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun _=>norm_nonneg _),←lintegral_indicator measurableSet_ball]
  change (∫⁻ x,(ball (0:BVSpace d) 1).indicator (fun x=>f (T x)) x ∂(ENNReal.ofReal (r/(r^d*normalizationScale G c r)) • Measure.map T.symm G.mass))  ≤  _
  rw [normalizationScale_coeff G c hr hm,ENNReal.ofReal_inv_of_pos (ENNReal.toReal_pos hm.ne' (measure_ne_top _ _)),ENNReal.ofReal_toReal (measure_ne_top _ _),lintegral_smul_measure,smul_eq_mul]
  have hmap:(∫⁻ x,(ball (0:BVSpace d) 1).indicator (fun x=>f (T x)) x ∂Measure.map T.symm G.mass)=
      ∫⁻ y,(ball (0:BVSpace d) 1).indicator (fun x=>f (T x)) (T.symm y) ∂G.mass:=
    lintegral_map_equiv _ T.symm.toMeasurableEquiv
  rw [hmap,ENNReal.div_eq_inv_mul]
  apply mul_le_mul_right
  rw [←lintegral_indicator measurableSet_closedBall]
  apply lintegral_mono
  intro y
  change (ball (0:BVSpace d) 1).indicator (fun x=>f (T x)) (T.symm y) ≤ (closedBall c r).indicator f y
  by_cases hy:T.symm y∈ball (0:BVSpace d) 1
  · have H':y∈ball c r:=by
      have H'':y∈T '' ball 0 1:=⟨T.symm y,hy,T.apply_symm_apply y⟩
      rw [rescaleHomeo_ball_image c 0 hr 1,rescaleHomeo_apply,smul_zero,add_zero,mul_one] at H''
      exact H''
    rw [indicator_of_mem hy,indicator_of_mem (ball_subset_closedBall H'),T.apply_symm_apply]
  · rw [indicator_of_notMem hy]
    exact zero_le

end
end R136

end

/-! ## R136.ActualUniformDetachment -/

@[expose] public section
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical Convolution
noncomputable section
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 200000

/-- A positive-mass bad carrier, stated entirely with actual Lebesgue ball
averages, genuine finite distributional gradient and strong approximate
values. It is a counterexample datum, not an assumed analytic theorem. -/
structure BadCarrier (d:ℕ) (α η:ℝ) where
  u : BVSpace d→ℝ
  localIntegrable : LocallyIntegrable u volume
  gradient : PolarGradient univ u
  E : Set (BVSpace d)
  Emeas : MeasurableSet E
  Emass : 0< gradient.mass E
  L : BVSpace d→ℝ
  approx : ∀ x∈E,strongApproxValue u x (L x)
  k₀ : ℕ
  failure : ∀ y∈E,∀ k≥ k₀,∀ z:BVSpace d,dist z y ≤ α*dyadicRadius k→
    ballAvg u z (dyadicRadius k) ≤ L y+η*(dyadicRadius k/(dyadicRadius k)^d)*(gradient.mass (ball y (4*dyadicRadius k))).toReal

lemma fourRadius_mul_dyadic (n k:ℕ):fourRadius n*dyadicRadius k=dyadicRadius (2*n+k):=by
  rw [fourRadius_dyadic];exact (pow_add _ _ _).symm

lemma normalized_error_coefficient (d:ℕ) (η r s m:ℝ) (hr:0< r) (hs:0< s) (hm:0< m):
    η*(r*s/(r*s)^d)*m/(r*m/r^d)=η*(s/s^d):=by
  rw [mul_pow]
  field_simp [hr.ne',hs.ne',hm.ne',pow_ne_zero d hr.ne',pow_ne_zero d hs.ne'] <;> ring

/-- Pure actual uniform detachment: for fixed d and positive aperture, no
positive-mass measurable set of genuine strong approximate values can obey
all sufficiently small dyadic failure inequalities with arbitrarily small
coefficient. This is the mathematical blow-up content of Theorem 1.1,
independent of any external BV structure theorem. -/
theorem actual_uniform_strongApprox_detachment {d:ℕ} [Nonempty (Fin d)]
    (α:ℝ) (hα:0<α):∃ η:ℝ,0< η ∧ IsEmpty (BadCarrier d α η):=by
  by_contra! H
  let η:=fun j:ℕ=>1/((j:ℝ)+1)
  have hη(j:ℕ):0< η j:=by dsimp [η];positivity
  have hηT:Tendsto η atTop (𝓝 0):=tendsto_one_div_add_atTop_nhds_zero_nat
  have H'(j:ℕ):Nonempty (BadCarrier d α (η j)):=H (η j) (hη j)
  let P:=fun j=>(H' j).some
  have sel(j:ℕ):∃ (x:BVSpace d) (n:ℕ), x∈(P j).E ∧ (P j).k₀ ≤ n ∧ ‖(P j).gradient.polar x‖=1 ∧
      0<(P j).gradient.mass (closedBall x (fourRadius n)) ∧
      ((4:ℝ≥0∞)^(d+1))⁻¹*(P j).gradient.mass (closedBall x (fourRadius n)) ≤ (P j).gradient.mass (closedBall x (fourRadius (n+1))) ∧
      (P j).gradient.mass ((P j).Eᶜ∩closedBall x (fourRadius n))/(P j).gradient.mass (closedBall x (fourRadius n))< ENNReal.ofReal (η j) ∧
      (∫⁻ y in closedBall x (fourRadius n),ENNReal.ofReal ‖(P j).gradient.polar y-(P j).gradient.polar x‖ ∂(P j).gradient.mass)/
        (P j).gradient.mass (closedBall x (fourRadius n))< ENNReal.ofReal (η j):=
    actual_good_blowup_selection (P j).gradient (P j).Emeas (P j).Emass (hη j) (P j).k₀
  choose x n hx hn he hm hDouble hBad hPolar using sel
  let r:=fun j=>fourRadius (n j)
  have hr(j:ℕ):0< r j:=fourRadius_pos _
  let M:=fun j=>(P j).gradient.mass (closedBall (x j) (r j))
  have hM0(j:ℕ):M j≠0:=(hm j).ne'
  have hMt(j:ℕ):M j≠⊤:=by letI:IsFiniteMeasure (P j).gradient.mass:=⟨(P j).gradient.finite⟩;exact measure_ne_top _ _
  have hMpos(j:ℕ):0<(M j).toReal:=ENNReal.toReal_pos (hM0 j) (hMt j)
  let a:=fun j=>normalizationScale (P j).gradient (x j) (r j)
  have ha(j:ℕ):0< a j:=normalizationScale_pos (P j).gradient (x j) (hr j) (hm j)
  let T:=fun j=>rescaleHomeo (x j) (r j) (hr j).ne'
  let v:=fun j=>rescaleDatum (P j).u (x j) (r j) (a j) 0 (hr j).ne'
  let G:∀ j,PolarGradient univ (v j):=fun j=>normalizedPolar (P j).localIntegrable (P j).gradient (x j) (hr j) (hm j)
  let A:=fun j=>T j ⁻¹' (P j).E
  let L:=fun j y=>(P j).L (T j y)/(a j)
  let es:=fun j=>(P j).gradient.polar (x j)
  let q:ℝ≥0∞:=((4:ℝ≥0∞)^(d+1))⁻¹
  let c:=q.toReal
  have hq0:q≠0:=by unfold q;apply ENNReal.inv_ne_zero.mpr;norm_num
  have hqt:q≠⊤:=by unfold q;apply ENNReal.inv_ne_top.mpr;norm_num
  have hc:0< c:=ENNReal.toReal_pos hq0 hqt
  have hmassUp(j:ℕ):(G j).mass (ball 0 1) ≤ 1:=normalizedPolar_ball_mass_up (P j).localIntegrable (P j).gradient (x j) (hr j) (hm j)
  have hmassLow(j:ℕ):c ≤ ((G j).mass (ball 0 (1/2))).toReal:=by
    letI:IsFiniteMeasure (G j).mass:=⟨(G j).finite⟩
    have HD:q*M j ≤ (P j).gradient.mass (closedBall (x j) (r j/4)):=by simpa only [r,fourRadius_succ] using hDouble j
    exact ENNReal.toReal_mono (measure_ne_top _ _) (normalizedPolar_ball_mass_low (P j).localIntegrable (P j).gradient (x j) (hr j) (hm j) HD)
  have hBadT:Tendsto (fun j=>(G j).mass (ball 0 1\A j)) atTop (𝓝 0):=by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (g:=fun _=>0) (h:=fun j=>ENNReal.ofReal (η j)) _ (fun _=>zero_le) _
    · simpa [Function.comp_def] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp hηT
    · intro j
      exact (normalizedPolar_bad_mass (P j).localIntegrable (P j).gradient (x j) (hr j) (hm j) (P j).Emeas).trans (hBad j).le
  have hPolarT:Tendsto (fun j=>∫ y in ball 0 1,‖(G j).polar y-es j‖ ∂(G j).mass) atTop (𝓝 0):=by
    apply squeeze_zero (fun _=>integral_nonneg (fun _=>norm_nonneg _)) _ hηT
    intro j
    apply le_of_lt
    apply (ENNReal.ofReal_lt_ofReal_iff (hη j)).mp
    exact (normalizedPolar_error (P j).localIntegrable (P j).gradient (x j) (es j) (hr j) (hm j)).trans_lt (hPolar j)
  apply no_normalized_bad_sequence v G (fun j=>rescaleDatum_locallyIntegrable (P j).localIntegrable (x j) (hr j) (a j) 0) es he hα hc hmassUp hmassLow hPolarT
    A (fun j=>(P j).Emeas.preimage (T j).continuous.measurable) L
    (fun j y hy=>strongApproxValue_rescale (x j) y (hr j) (ha j) ((P j).approx (T j y) hy)) hBadT
    (fun j k=>η j*(dyadicRadius k/(dyadicRadius k)^d)) (fun k=>by simpa only [zero_mul] using hηT.mul_const (dyadicRadius k/(dyadicRadius k)^d))
  intro j y hy k z hz hyB
  let s:=dyadicRadius k
  have hs:0< s:=dyadicRadius_pos _
  have hsz:dist (T j z) (T j y) ≤ α*(r j*s):=by
    rw [rescaleHomeo_dist _ z y (hr j)]
    have H:=mul_le_mul_of_nonneg_left hz (hr j).le
    nlinarith
  have Hfail:ballAvg (P j).u (T j z) (r j*s) ≤ (P j).L (T j y)+η j*(r j*s/(r j*s)^d)*((P j).gradient.mass (ball (T j y) (4*(r j*s)))).toReal:=by
    have hindex:(P j).k₀ ≤ 2*n j+k:=by have H:=hn j;omega
    have HH:dyadicRadius (2*n j+k)=r j*s:=(fourRadius_mul_dyadic (n j) k).symm
    have H:=(P j).failure (T j y) hy (2*n j+k) hindex (T j z) (by rwa [HH])
    rwa [HH] at H
  have hMass:((P j).gradient.mass (ball (T j y) (4*(r j*s)))).toReal ≤ (M j).toReal:=by
    apply ENNReal.toReal_mono (hMt j)
    apply measure_mono
    have H:ball (T j y) (4*(r j*s))⊆ball (x j) (r j):=by
      rw [show 4*(r j*s)=r j*(4*s) by ring,←rescaleHomeo_ball_image (x j) y (hr j) (4*s)]
      have HS:Set.MapsTo (T j) (ball y (4*s)) (ball (x j) (r j)):=by
        intro w hw
        have H':T j w∈T j '' ball (0:BVSpace d) 1:=⟨w,hyB hw,rfl⟩
        rw [rescaleHomeo_ball_image (x j) 0 (hr j) 1,rescaleHomeo_apply,smul_zero,add_zero,mul_one] at H'
        exact H'
      exact HS.image_subset
    exact H.trans ball_subset_closedBall
  have hCoeff:η j*(r j*s/(r j*s)^d)*((P j).gradient.mass (ball (T j y) (4*(r j*s)))).toReal/a j ≤ η j*(s/s^d):=by
    have H:=mul_le_mul_of_nonneg_left hMass (mul_nonneg (hη j).le (div_nonneg (mul_nonneg (hr j).le hs.le) (pow_nonneg (mul_nonneg (hr j).le hs.le) d)))
    apply (div_le_div_of_nonneg_right H (ha j).le).trans
    have E:η j*(r j*s/(r j*s)^d)*(M j).toReal/a j=η j*(s/s^d):=
      normalized_error_coefficient d (η j) (r j) s (M j).toReal (hr j) hs (hMpos j)
    exact le_of_eq E
  change ballAvg (v j) z s ≤ L j y+η j*(s/s^d)
  rw [rescaleDatum_ballAvg (P j).localIntegrable (x j) z (hr j) (ha j) hs]
  have H:=div_le_div_of_nonneg_right Hfail (ha j).le
  rw [add_div] at H
  exact H.trans (add_le_add_right hCoeff _)

end
end R136

end

/-! ## R136.ActualApertureContinuity -/

@[expose] public section
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical Convolution
noncomputable section
set_option maxHeartbeats 1900000

lemma sphere_volume_null {d:ℕ} [Nonempty (Fin d)] (x:BVSpace d) (s:ℝ):volume (sphere x s)=0:=by
  rw [←closedBall_diff_ball,measure_diff ball_subset_closedBall measurableSet_ball.nullMeasurableSet measure_ball_lt_top.ne,
    Measure.addHaar_closedBall_eq_addHaar_ball,tsub_self]

lemma ballAvg_continuous {d:ℕ} [Nonempty (Fin d)] {u:BVSpace d→ℝ} (hu:Integrable u volume)
    {s:ℝ} (hs:0< s):Continuous (fun x=>ballAvg u x s) :=by
  have H:Continuous (fun x:BVSpace d=>∫ y in ball x s,u y):=by
    rw [continuous_iff_continuousAt]
    intro x
    simp_rw [←integral_indicator measurableSet_ball]
    apply tendsto_integral_filter_of_dominated_convergence (fun y=>‖u y‖)
    · exact Eventually.of_forall fun z=>hu.aestronglyMeasurable.indicator measurableSet_ball
    · exact Eventually.of_forall fun z=>Eventually.of_forall fun y=>by
        by_cases hy:y∈ball z s <;> simp [hy,norm_nonneg]
    · exact hu.norm
    · have ha:∀ᵐ y ∂volume,y∉sphere x s:=by rw [ae_iff];simpa only [not_not,setOf_mem_eq] using sphere_volume_null x s
      filter_upwards [ha] with y hy
      have hy':dist y x≠s:=hy
      have heq:(fun z:BVSpace d=>(ball z s).indicator u y)=ᶠ[𝓝 x]fun _=>(ball x s).indicator u y:=by
        by_cases h:dist y x< s
        · filter_upwards [(continuous_const.dist continuous_id).continuousAt.eventually_lt continuousAt_const h] with z hz
          rw [indicator_of_mem (show y∈ball z s from hz),indicator_of_mem (show y∈ball x s from h)]
        · have h':s< dist y x:=lt_of_le_of_ne (le_of_not_gt h) hy'.symm
          filter_upwards [continuousAt_const.eventually_lt (continuous_const.dist continuous_id).continuousAt h'] with z hz
          rw [indicator_of_notMem (show y∉ball z s from fun H=>(not_lt_of_ge hz.le) H),indicator_of_notMem (show y∉ball x s from h)]
      exact tendsto_const_nhds.congr' heq.symm
  unfold ballAvg
  have heq(x:BVSpace d):volume (ball x s)=volume (ball (0:BVSpace d) s):=by rw [volume_ball_scale x hs,volume_ball_scale (0:BVSpace d) hs]
  simp_rw [heq]
  exact H.div_const _

lemma apertureAvg_eq_offset_image {d:ℕ} (α s:ℝ) (u:BVSpace d→ℝ) (x:BVSpace d):
    apertureAvg α u s x=sSup ((fun v:BVSpace d=>ballAvg u (x+v) s) '' closedBall 0 (α*s)) :=by
  unfold apertureAvg
  congr 1
  ext w
  constructor
  · rintro ⟨z,hz,rfl⟩
    refine ⟨z-x,?_,?_⟩
    · simpa [mem_closedBall,dist_zero_right] using hz
    · change ballAvg u (x+(z-x)) s=ballAvg u z s
      rw [show x+(z-x)=z by abel]
  · rintro ⟨v,hv,rfl⟩
    refine ⟨x+v,?_,rfl⟩
    rw [show x+v-x=v by abel]
    simpa [mem_closedBall,dist_zero_right] using hv

lemma apertureAvg_continuous {d:ℕ} [Nonempty (Fin d)] {u:BVSpace d→ℝ} (hu:Integrable u volume)
    (α:ℝ) {s:ℝ} (hs:0< s):Continuous (apertureAvg α u s) :=by
  rw [show apertureAvg α u s=(fun x=>sSup ((fun v:BVSpace d=>ballAvg u (x+v) s) '' closedBall 0 (α*s))) from funext (apertureAvg_eq_offset_image α s u)]
  apply (isCompact_closedBall (0:BVSpace d) (α*s)).continuous_sSup
  exact (ballAvg_continuous hu hs).comp (continuous_fst.add continuous_snd)

lemma apertureAvg_le_of_all {d:ℕ} {u:BVSpace d→ℝ} (α:ℝ) {s:ℝ} (hs:0< s) (hα:0 ≤ α)
    (x:BVSpace d) {b:ℝ} (h:∀ z,dist z x ≤ α*s→ballAvg u z s ≤ b):apertureAvg α u s x ≤ b:=by
  unfold apertureAvg
  apply csSup_le
  · exact ⟨ballAvg u x s,x,by simpa using mul_nonneg hα hs.le,rfl⟩
  · rintro _ ⟨z,hz,rfl⟩
    exact h z (by rwa [dist_eq_norm])

lemma ballAvg_le_apertureAvg {d:ℕ} [Nonempty (Fin d)] {u:BVSpace d→ℝ} (hu:Integrable u volume)
    (α:ℝ) {s:ℝ} (hs:0< s) (x z:BVSpace d) (hz:dist z x ≤ α*s):
    ballAvg u z s ≤ apertureAvg α u s x:=by
  rw [apertureAvg_eq_offset_image]
  apply le_csSup ((isCompact_closedBall (0:BVSpace d) (α*s)).bddAbove_image (((ballAvg_continuous hu hs).comp (continuous_const.add continuous_id)).continuousOn))
  refine ⟨z-x,?_,?_⟩
  · simpa [mem_closedBall,dist_zero_right,←dist_eq_norm] using hz
  · change ballAvg u (x+(z-x)) s=ballAvg u z s
    rw [show x+(z-x)=z by abel]

end
end R136

end

/-! ## R136.BVBallRadiusContinuity -/

@[expose] public section
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical Convolution
noncomputable section
set_option maxHeartbeats 1400000

/-- Real averages of locally integrable functions are continuous in strictly
positive radii. All domination is local on a fixed ball containing the
nearby varying balls. -/
theorem realBallMean_radius_continuousOn {d:ℕ} [Nonempty (Fin d)] {u:BVSpace d→ℝ}
    (hu:LocallyIntegrable u volume) (c:BVSpace d):ContinuousOn (realBallMean u c) (Ioi 0):=by
  intro r hr
  have hr':0< r:=hr
  have H:ContinuousAt (fun s:ℝ=>∫ x in ball c s,u x) r:=by
    rw [ContinuousAt]
    simp_rw [←integral_indicator measurableSet_ball]
    apply tendsto_integral_filter_of_dominated_convergence
      (fun x=>‖(closedBall c (r+1)).indicator u x‖)
    · exact Eventually.of_forall fun s=>hu.aestronglyMeasurable.indicator measurableSet_ball
    · filter_upwards [Iio_mem_nhds (lt_add_one r)] with s hs
      apply Eventually.of_forall
      intro x
      by_cases h:x∈ball c s
      · have h':x∈closedBall c (r+1):=le_of_lt ((show dist x c< s from h).trans hs)
        rw [indicator_of_mem h,indicator_of_mem h']
      · rw [indicator_of_notMem h,norm_zero]
        exact norm_nonneg _
    · exact ((hu.integrableOn_isCompact (isCompact_closedBall c (r+1))).integrable_indicator measurableSet_closedBall).norm
    · have ha:∀ᵐ x ∂volume,x∉sphere c r:=by rw [ae_iff];simpa only [not_not,setOf_mem_eq] using sphere_volume_null c r
      filter_upwards [ha] with x hx
      have hx':dist x c≠r:=hx
      by_cases h:dist x c< r
      · apply tendsto_const_nhds.congr'
        filter_upwards [Ioi_mem_nhds h] with s hs
        rw [indicator_of_mem (show x∈ball c s from hs),indicator_of_mem (show x∈ball c r from h)]
      · have h':r< dist x c:=lt_of_le_of_ne (le_of_not_gt h) hx'.symm
        apply tendsto_const_nhds.congr'
        filter_upwards [Iio_mem_nhds h'] with s hs
        rw [indicator_of_notMem (show x∉ball c s from fun hh=>not_lt_of_ge hs.le (show dist x c< s from hh)),
          indicator_of_notMem (show x∉ball c r from h)]
  have HC:ContinuousAt ENNReal.toReal (volume (ball c r)):=ENNReal.continuousAt_toReal measure_ball_lt_top.ne
  have hV:ContinuousAt (fun s:ℝ=>(volume (ball c s)).toReal) r:=by
    change ContinuousAt (ENNReal.toReal ∘ (fun s:ℝ=>volume (ball c s))) r
    exact ContinuousAt.comp (f:=fun s:ℝ=>volume (ball c s)) HC (volume_ball_continuousAt c hr')
  have hn:(volume (ball c r)).toReal≠0:=ENNReal.toReal_ne_zero.mpr ⟨(measure_ball_pos volume c hr').ne',measure_ball_lt_top.ne⟩
  exact ((hV.inv₀ hn).mul H).continuousWithinAt

end
end R136

end

/-! ## R136.BVIndicatorMean -/

@[expose] public section
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1500000

def setIndicator {d:ℕ} (E:Set (BVSpace d)):BVSpace d→ℝ:=E.indicator (fun _=>1)
lemma setIndicator_bounds {d:ℕ} (E:Set (BVSpace d)) (x:BVSpace d):
    0 ≤ setIndicator E x ∧ setIndicator E x ≤ 1:=by
  unfold setIndicator
  by_cases hx:x∈E <;> simp [hx]
lemma setIndicator_localIntegrable {d:ℕ} {E:Set (BVSpace d)} (hE:MeasurableSet E):
    LocallyIntegrable (setIndicator E) volume:=
  (locallyIntegrable_const (1:ℝ)).mono ((measurable_const.indicator hE).aestronglyMeasurable)
    (Eventually.of_forall (fun x=>by rw [Real.norm_of_nonneg (setIndicator_bounds E x).1,norm_one];exact (setIndicator_bounds E x).2))

lemma setIndicator_mean_bounds {d:ℕ} {E:Set (BVSpace d)} (hE:MeasurableSet E) (x:BVSpace d)
    {r:ℝ} (hr:0< r):0≤ realBallMean (setIndicator E) x r ∧ realBallMean (setIndicator E) x r ≤ 1:=by
  let μ:=volume.restrict (ball x r)
  let V:ℝ:= (volume (ball x r)).toReal
  have hV:0< V:=ENNReal.toReal_pos (measure_ball_pos volume x hr).ne' measure_ball_lt_top.ne
  haveI:IsFiniteMeasure μ:=⟨by unfold μ;rw [Measure.restrict_apply_univ];exact measure_ball_lt_top⟩
  have hI:Integrable (setIndicator E) μ:=localIntegrable_ball (setIndicator_localIntegrable hE) x r
  have hUpper:∫ y,setIndicator E y ∂μ ≤ V:=by
    calc
      _ ≤ ∫ _y:BVSpace d,(1:ℝ) ∂μ:=integral_mono hI (integrable_const _) (fun y=>(setIndicator_bounds E y).2)
      _=V:=by rw [integral_const,smul_eq_mul,mul_one,Measure.real_def,Measure.restrict_apply_univ]
  have hLower:0≤∫ y,setIndicator E y ∂μ:=integral_nonneg (fun y=>(setIndicator_bounds E y).1)
  unfold realBallMean
  change 0≤ V⁻¹*(∫ y,setIndicator E y ∂μ) ∧ V⁻¹*(∫ y,setIndicator E y ∂μ)≤1
  exact ⟨mul_nonneg (inv_nonneg.mpr hV.le) hLower,(mul_le_mul_of_nonneg_left hUpper (inv_nonneg.mpr hV.le)).trans_eq (inv_mul_cancel₀ hV.ne')⟩

lemma setIndicator_dev_identity {d:ℕ} {E:Set (BVSpace d)} (hE:MeasurableSet E) (x:BVSpace d)
    {r:ℝ} (hr:0< r):
    let p:=realBallMean (setIndicator E) x r
    (∫⁻ y in ball x r,ENNReal.ofReal |setIndicator E y-p|)=ENNReal.ofReal
      (2*p*(1-p)*(volume (ball x r)).toReal):=by
  let p:=realBallMean (setIndicator E) x r
  let μ:=volume.restrict (ball x r)
  let V:ℝ:=(volume (ball x r)).toReal
  have hV:0< V:=ENNReal.toReal_pos (measure_ball_pos volume x hr).ne' measure_ball_lt_top.ne
  haveI:IsFiniteMeasure μ:=⟨by unfold μ;rw [Measure.restrict_apply_univ];exact measure_ball_lt_top⟩
  have hp0:0≤ p:=(setIndicator_mean_bounds hE x hr).1
  have hp1:p≤1:=(setIndicator_mean_bounds hE x hr).2
  have hI:Integrable (setIndicator E) μ:=localIntegrable_ball (setIndicator_localIntegrable hE) x r
  have hE':Integrable (fun y=>|setIndicator E y-p|) μ:=(hI.sub (integrable_const _)).abs
  change (∫⁻ y,ENNReal.ofReal |setIndicator E y-p| ∂μ)=ENNReal.ofReal (2*p*(1-p)*V)
  rw [←ofReal_integral_eq_lintegral_ofReal hE' (Eventually.of_forall fun _=>abs_nonneg _)]
  congr 1
  have hLin(y:BVSpace d):|setIndicator E y-p|=p+(1-2*p)*setIndicator E y:=by
    unfold setIndicator
    by_cases hy:y∈E
    · rw [indicator_of_mem hy,abs_of_nonneg (by linarith:0≤(1:ℝ)-p)]
      ring
    · rw [indicator_of_notMem hy,_root_.zero_sub,abs_neg,abs_of_nonneg hp0]
      ring
  simp_rw [hLin]
  rw [integral_add (integrable_const _) (hI.const_mul _),integral_const,smul_eq_mul,Measure.real_def,Measure.restrict_apply_univ,integral_const_mul]
  have hInt:∫ y,setIndicator E y ∂μ=p*V:=by
    unfold p realBallMean
    change (∫ y,setIndicator E y ∂μ)=V⁻¹*(∫ y,setIndicator E y ∂μ)*V
    field_simp [hV.ne']
  rw [hInt]
  ring

/-- A quantitative density-midpoint forces positive codimension-one
variation density at the doubled ball, using true BV Poincaré. -/
theorem setIndicator_density_midpoint {n:ℕ} {E:Set (BVSpace (n+1))} (hE:MeasurableSet E)
    (G:PolarGradient univ (setIndicator E)) (x:BVSpace (n+1))
    {r δ:ℝ} (hr:0< r) (hδ:0<δ)
    (hmid:δ≤ realBallMean (setIndicator E) x r*(1-realBallMean (setIndicator E) x r)):
    ENNReal.ofReal (δ*(unitVolume (n+1)).toReal/((2:ℝ)^(n+1)*2^n))*(ENNReal.ofReal (2*r))^n ≤
      G.mass (ball x (2*r)):=by
  letI:IsFiniteMeasure G.mass:=⟨G.finite⟩
  let p:=realBallMean (setIndicator E) x r
  let V:ℝ:=(unitVolume (n+1)).toReal
  have hV:0< V:=ENNReal.toReal_pos (unitVolume_pos _).ne' (unitVolume_ne_top _)
  have H:=bv_poincare_ball (setIndicator_localIntegrable hE) G x hr (show r<2*r by linarith)
  rw [setIndicator_dev_identity hE x hr] at H
  have htop:(2:ℝ≥0∞)^(n+1)*ENNReal.ofReal (2*r)*G.mass (ball x (2*r))<⊤:=
    ENNReal.mul_lt_top (ENNReal.mul_lt_top (ENNReal.pow_lt_top (by norm_num)) ENNReal.ofReal_lt_top) (measure_lt_top _ _)
  have Hreal:=ENNReal.toReal_mono htop.ne H
  rw [ENNReal.toReal_ofReal (by
      exact mul_nonneg (mul_nonneg (mul_nonneg zero_le_two (setIndicator_mean_bounds hE x hr).1)
        (sub_nonneg.mpr (setIndicator_mean_bounds hE x hr).2)) ENNReal.toReal_nonneg),
    ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_ofNat,volume_ball_scale x hr,ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity)] at Hreal
  change 2*p*(1-p)*(r^(n+1)*V)≤(2:ℝ)^(n+1)*(2*r)*(G.mass (ball x (2*r))).toReal at Hreal
  have H1:δ*V*r^n ≤ (2:ℝ)^(n+1)*(G.mass (ball x (2*r))).toReal:=by
    apply le_of_mul_le_mul_left ?_ (show 0<2*r by positivity)
    have HH:=mul_le_mul_of_nonneg_right hmid (show 0 ≤ (2*r)*(V*r^n) by positivity)
    rw [pow_succ] at Hreal
    nlinarith [HH]
  have H2:(δ*V/((2:ℝ)^(n+1)*2^n))*(2*r)^n≤(G.mass (ball x (2*r))).toReal:=by
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity:0<((2:ℝ)^(n+1)*2^n)),mul_pow]
    calc
      _ = δ*V*r^n*2^n:=by ring
      _ ≤ (2:ℝ)^(n+1)*(G.mass (ball x (2*r))).toReal*2^n:=
        mul_le_mul_of_nonneg_right H1 (by positivity)
      _ = _ := by ring
  rw [←ENNReal.ofReal_pow (by positivity),←ENNReal.ofReal_mul (by positivity)]
  exact (ENNReal.ofReal_le_ofReal H2).trans ENNReal.ofReal_toReal_le

end
end R136

end

/-! ## R136.DensityEndpoint -/

@[expose] public section
namespace R136
open Set Metric Filter Real
open scoped Topology Classical
noncomputable section
set_option maxHeartbeats 1200000

/-- A continuous [0,1]-valued function of a positive radius with variance
vanishing at zero has exactly one limiting endpoint. -/
theorem continuous_density_endpoint {p:ℝ→ℝ} (hp:ContinuousOn p (Ioi 0))
    (hB:∀ r:ℝ,0 < r → 0≤ p r ∧ p r≤1)
    (hVar:Tendsto (fun r=>p r*(1-p r)) (𝓝[>] (0:ℝ)) (𝓝 0)):
    Tendsto p (𝓝[>] (0:ℝ)) (𝓝 0) ∨ Tendsto p (𝓝[>] (0:ℝ)) (𝓝 1):=by
  have hE:∀ᶠ r:ℝ in 𝓝[>] (0:ℝ),p r*(1-p r)<1/16:=hVar.eventually (Iio_mem_nhds (by norm_num))
  rw [eventually_nhdsWithin_iff] at hE
  obtain ⟨R,hR,hsmall⟩:=Metric.mem_nhds_iff.mp hE
  have hsmall'(r:ℝ) (hr:0< r) (hrR:r< R):p r < 1/4 ∨ 3/4 < p r:=by
    have H:=hsmall (show r∈ball 0 R from by simpa [Real.dist_eq,abs_of_pos hr] using hrR) hr
    by_contra hh
    push_neg at hh
    have H1:0≤ p r-1/4:=sub_nonneg.mpr hh.1
    have H2:0≤3/4-p r:=sub_nonneg.mpr hh.2
    nlinarith [mul_nonneg H1 H2]
  let r0:=R/2
  have h0:0< r0:=by unfold r0;positivity
  have h0R:r0< R:=by unfold r0;linarith
  rcases hsmall' r0 h0 h0R with hl|hu
  · left
    have Hside:∀ r:ℝ,0 < r → r < R → p r < 1/4:=by
      intro r hr hrR
      rcases hsmall' r hr hrR with h|h
      · exact h
      · exfalso
        have Hc:ContinuousOn p (Ioo 0 R):=hp.mono (fun x hx=>hx.1)
        have HH:=isPreconnected_Ioo.intermediate_value (show r0∈Ioo 0 R from ⟨h0,h0R⟩)
          (show r∈Ioo 0 R from ⟨hr,hrR⟩) Hc
        obtain ⟨s,hs,hps⟩:=HH (show (1/2:ℝ)∈Icc (p r0) (p r) from ⟨by linarith,by linarith⟩)
        rcases hsmall' s hs.1 hs.2 with h'|h' <;> linarith
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (h:=fun r=>2*(p r*(1-p r)))
      (by simpa using (tendsto_const_nhds (x:=(2:ℝ))).mul hVar)
    · filter_upwards [self_mem_nhdsWithin] with r hr
      exact (hB r hr).1
    · filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hR)] with r hr hrR
      have H:=Hside r hr hrR
      nlinarith [mul_nonneg (hB r hr).1 (show 0≤1/2-p r by linarith)]
  · right
    have Hside:∀ r:ℝ,0 < r → r < R → 3/4 < p r:=by
      intro r hr hrR
      rcases hsmall' r hr hrR with h|h
      · exfalso
        have Hc:ContinuousOn p (Ioo 0 R):=hp.mono (fun x hx=>hx.1)
        have HH:=isPreconnected_Ioo.intermediate_value (show r∈Ioo 0 R from ⟨hr,hrR⟩)
          (show r0∈Ioo 0 R from ⟨h0,h0R⟩) Hc
        obtain ⟨s,hs,hps⟩:=HH (show (1/2:ℝ)∈Icc (p r) (p r0) from ⟨by linarith,by linarith⟩)
        rcases hsmall' s hs.1 hs.2 with h'|h' <;> linarith
      · exact h
    have H:Tendsto (fun r=>1-p r) (𝓝[>] (0:ℝ)) (𝓝 0):=by
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (h:=fun r=>2*(p r*(1-p r)))
        (by simpa using (tendsto_const_nhds (x:=(2:ℝ))).mul hVar)
      · filter_upwards [self_mem_nhdsWithin] with r hr
        exact sub_nonneg.mpr (hB r hr).2
      · filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hR)] with r hr hrR
        have H:=Hside r hr hrR
        nlinarith [mul_nonneg (sub_nonneg.mpr (hB r hr).2) (show 0≤ p r-1/2 by linarith)]
    simpa using (tendsto_const_nhds (x:=(1:ℝ))).sub H

end
end R136

end
/-! ## R136.BVIndicatorApprox -/

@[expose] public section
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical Convolution
noncomputable section
set_option maxHeartbeats 1900000

lemma posBallAvg_real_local {d:ℕ} {u:BVSpace d→ℝ} (hu:LocallyIntegrable u volume)
    (hn:∀ x,0≤ u x) (x:BVSpace d) {r:ℝ} (hr:0< r):
    posBallAvg (fun y=>ENNReal.ofReal (u y)) x r=ENNReal.ofReal (realBallMean u x r):=by
  let μ:=volume.restrict (ball x r)
  let V:=volume (ball x r)
  have hV0:V≠0:=(measure_ball_pos volume x hr).ne'
  have hVt:V≠⊤:=measure_ball_lt_top.ne
  have hv:0< V.toReal:=ENNReal.toReal_pos hV0 hVt
  have hI:Integrable u μ:=localIntegrable_ball hu x r
  unfold posBallAvg realBallMean
  change (∫⁻ y,ENNReal.ofReal (u y) ∂μ)/V=ENNReal.ofReal (V.toReal⁻¹*(∫ y,u y ∂μ))
  rw [←ofReal_integral_eq_lintegral_ofReal hI (Eventually.of_forall hn),
    ENNReal.ofReal_mul (inv_nonneg.mpr hv.le),ENNReal.ofReal_inv_of_pos hv,ENNReal.ofReal_toReal hVt,div_eq_mul_inv,mul_comm]

lemma setIndicator_complement_mean {d:ℕ} {E:Set (BVSpace d)} (hE:MeasurableSet E)
    (x:BVSpace d) {r:ℝ} (hr:0< r):
    realBallMean (fun y=>1-setIndicator E y) x r=1-realBallMean (setIndicator E) x r:=by
  let μ:=volume.restrict (ball x r)
  let V:ℝ:=(volume (ball x r)).toReal
  have hV:0< V:=ENNReal.toReal_pos (measure_ball_pos volume x hr).ne' measure_ball_lt_top.ne
  letI:IsFiniteMeasure μ:=⟨by unfold μ;rw [Measure.restrict_apply_univ];exact measure_ball_lt_top⟩
  have hI:Integrable (setIndicator E) μ:=localIntegrable_ball (setIndicator_localIntegrable hE) x r
  unfold realBallMean
  change V⁻¹*(∫ y,1-setIndicator E y ∂μ)=1-V⁻¹*(∫ y,setIndicator E y ∂μ)
  rw [integral_sub (integrable_const _) hI,integral_const,smul_eq_mul,Measure.real_def,Measure.restrict_apply_univ,mul_one]
  field_simp [hV.ne']
  rfl

lemma setIndicator_strong_of_endpoint {d:ℕ} {E:Set (BVSpace d)} (hE:MeasurableSet E)
    (x:BVSpace d)
    (H:Tendsto (realBallMean (setIndicator E) x) (𝓝[>] (0:ℝ)) (𝓝 0) ∨
      Tendsto (realBallMean (setIndicator E) x) (𝓝[>] (0:ℝ)) (𝓝 1)):
    strongApproxValue (setIndicator E) x 0 ∨ strongApproxValue (setIndicator E) x 1:=by
  have hu:=setIndicator_localIntegrable hE
  rcases H with H|H
  · left
    unfold strongApproxValue
    have hEq:∀ᶠ r:ℝ in 𝓝[>] (0:ℝ),posBallAvg (fun y=>ENNReal.ofReal |setIndicator E y-0|) x r=
      ENNReal.ofReal (realBallMean (setIndicator E) x r):=by
      filter_upwards [self_mem_nhdsWithin] with r hr
      simp_rw [_root_.sub_zero,abs_of_nonneg (setIndicator_bounds E _).1]
      exact posBallAvg_real_local hu (fun y=>(setIndicator_bounds E y).1) x hr
    have HT:Tendsto (fun r=>ENNReal.ofReal (realBallMean (setIndicator E) x r)) (𝓝[>] (0:ℝ)) (𝓝 0):=by
      simpa [Function.comp_def] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp H
    exact HT.congr' (hEq.mono fun _ h=>h.symm)
  · right
    unfold strongApproxValue
    have hu':LocallyIntegrable (fun y=>1-setIndicator E y) volume:=(locallyIntegrable_const (1:ℝ)).sub hu
    have hn(y:BVSpace d):0≤1-setIndicator E y:=sub_nonneg.mpr (setIndicator_bounds E y).2
    have hEq:∀ᶠ r:ℝ in 𝓝[>] (0:ℝ),posBallAvg (fun y=>ENNReal.ofReal |setIndicator E y-1|) x r=
      ENNReal.ofReal (1-realBallMean (setIndicator E) x r):=by
      filter_upwards [self_mem_nhdsWithin] with r hr
      simp_rw [abs_of_nonpos (sub_nonpos.mpr (setIndicator_bounds E _).2),neg_sub]
      rw [posBallAvg_real_local hu' hn x hr,setIndicator_complement_mean hE x hr]
    have HT:Tendsto (fun r=>1-realBallMean (setIndicator E) x r) (𝓝[>] (0:ℝ)) (𝓝 0):=by
      simpa using (tendsto_const_nhds (x:=(1:ℝ))).sub H
    have HH:Tendsto (fun r=>ENNReal.ofReal (1-realBallMean (setIndicator E) x r)) (𝓝[>] (0:ℝ)) (𝓝 0):=by
      simpa [Function.comp_def] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp HT
    exact HH.congr' (hEq.mono fun _ h=>h.symm)

/-- All failure points of genuine finite-perimeter indicator approximate
continuity lie in a countable union of finite H^n-measure sets.
This uses real BV Poincare and positive upper-density Vitali covers; no
rectifiability or geometric structure theorem is hidden in the statement. -/
theorem actualPerimeter_indicator_bad_cover {n:ℕ} {E:Set (BVSpace (n+1))} (hE:MeasurableSet E)
    (G:PolarGradient univ (setIndicator E)):
    ∃ A:ℕ→Set (BVSpace (n+1)),(∀ k,μH[(n:ℝ)] (A k)<⊤) ∧
      ∀ x∉⋃k,A k,strongApproxValue (setIndicator E) x 0 ∨ strongApproxValue (setIndicator E) x 1:=by
  letI:IsFiniteMeasure G.mass:=⟨G.finite⟩
  let V:ℝ:=(unitVolume (n+1)).toReal
  have hV:0< V:=ENNReal.toReal_pos (unitVolume_pos _).ne' (unitVolume_ne_top _)
  let a(k:ℕ):ℝ:=1/((k:ℝ)+1)
  let c(k:ℕ):ℝ≥0∞:=ENNReal.ofReal (a k*V/((2:ℝ)^(n+1)*2^n))
  let A(k:ℕ):Set (BVSpace (n+1)):=codimUpperDensitySet G.mass (c k) n
  have hk(k:ℕ):0< c k:=ENNReal.ofReal_pos.mpr (by unfold a;positivity)
  refine ⟨A,fun k=> (codimUpperDensitySet_hausdorff_le G.mass (hk k) ENNReal.ofReal_ne_top n).trans_lt
    (ENNReal.div_lt_top (ENNReal.mul_lt_top (ENNReal.pow_lt_top (by norm_num)) G.finite).ne (hk k).ne'),?_⟩
  intro x hx
  let p:=realBallMean (setIndicator E) x
  have hVar:Tendsto (fun r=>p r*(1-p r)) (𝓝[>] (0:ℝ)) (𝓝 0):=by
    refine tendsto_order.mpr ⟨?_,?_⟩
    · intro b hb
      filter_upwards [self_mem_nhdsWithin] with r hr
      exact hb.trans_le (mul_nonneg (setIndicator_mean_bounds hE x hr).1 (sub_nonneg.mpr (setIndicator_mean_bounds hE x hr).2))
    · intro b hb
      obtain ⟨k,hk'⟩:=exists_nat_one_div_lt hb
      have hk'' : a k < b:=hk'
      have hxk:x∉A k:=fun h=>hx (mem_iUnion.mpr ⟨k,h⟩)
      change ¬(∀ ε:ℝ,0<ε→∃r:ℝ,0< r ∧ r≤ε ∧ c k*(ENNReal.ofReal r)^n≤ G.mass (ball x r)) at hxk
      push_neg at hxk
      obtain ⟨ε,hε,hNo⟩:=hxk
      filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show 0<ε/2 by positivity))] with r hr hrε
      have hmid:p r*(1-p r)< a k:=by
        by_contra hn
        have hn':a k≤ p r*(1-p r):=le_of_not_gt hn
        have H:=setIndicator_density_midpoint hE G x hr (show 0< a k by unfold a;positivity) hn'
        exact (not_le_of_gt (hNo (2*r) (mul_pos (by norm_num) (show 0< r from hr)) (by linarith [show r<ε/2 from hrε]))) H
      exact hmid.trans hk''
  apply setIndicator_strong_of_endpoint hE x
  exact continuous_density_endpoint (realBallMean_radius_continuousOn (setIndicator_localIntegrable hE) x)
    (fun r hr=>setIndicator_mean_bounds hE x hr) hVar

end
end R136

end

/-! ## R136.BVDenseSuperlevels -/

@[expose] public section
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1700000

abbrev RationalInterval:= {q:ℚ×ℚ // q.1< q.2}

lemma actualBV_goodLevel_in_interval {d:ℕ} {u:BVSpace d→ℝ}
    (hu:LocallyIntegrable u volume) (G:PolarGradient univ u) {a b:ℝ} (hab:a< b):
    ∃ t:ℝ,a< t ∧ t< b ∧ Nonempty (PolarGradient univ (superlevelIndicator u t)):=by
  let I:=Ioo a b
  have hI:0< volume I:=by unfold I;rw [Real.volume_Ioo];exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)
  letI:NeBot (ae (volume.restrict I)):=ae_restrict_neBot.mpr hI.ne'
  obtain ⟨t,ht,hG⟩:=((ae_restrict_mem (μ:=volume) (s:=I) measurableSet_Ioo).and
    (ae_restrict_of_ae (actualBV_superlevel_perimeter_ae hu G))).exists
  exact ⟨t,ht.1,ht.2,hG⟩

/-- For every measure annihilating sets of finite codimension-one Hausdorff
measure, a countable dense system of genuine superlevel indicators has strong
approximate density zero or one almost everywhere. -/
theorem actualBV_dense_good_levels_ae {n:ℕ} {u:BVSpace (n+1)→ℝ}
    (hm:Measurable u) (hu:LocallyIntegrable u volume) (G:PolarGradient univ u)
    (ν:Measure (BVSpace (n+1))) (hν:∀ A:Set (BVSpace (n+1)),μH[(n:ℝ)] A<⊤→ν A=0):
    ∃ t:RationalInterval→ℝ,
      (∀ a b:ℝ,a< b→∃ i:RationalInterval,a< t i ∧ t i< b) ∧
      ∀ᵐ x ∂ν,∀ i:RationalInterval,
        strongApproxValue (superlevelIndicator u (t i)) x 0 ∨
        strongApproxValue (superlevelIndicator u (t i)) x 1:=by
  have H(i:RationalInterval):∃ t:ℝ,(i.1.1:ℝ)< t ∧ t<(i.1.2:ℝ) ∧
      Nonempty (PolarGradient univ (superlevelIndicator u t)):=
    actualBV_goodLevel_in_interval hu G (by exact_mod_cast i.2)
  choose t ht1 ht2 hG using H
  refine ⟨t,?_,?_⟩
  · intro a b hab
    obtain ⟨q,hq1,hq2⟩:=exists_rat_btwn hab
    obtain ⟨r,hr1,hr2⟩:=exists_rat_btwn hq2
    let i:RationalInterval:=⟨(q,r),by exact_mod_cast hr1⟩
    exact ⟨i,hq1.trans (ht1 i),(ht2 i).trans hr2⟩
  have hi(i:RationalInterval):∀ᵐ x ∂ν,
      strongApproxValue (superlevelIndicator u (t i)) x 0∨strongApproxValue (superlevelIndicator u (t i)) x 1:=by
    let E:Set (BVSpace (n+1)):={x|t i< u x}
    have hE:MeasurableSet E:=measurableSet_lt measurable_const hm
    have he:superlevelIndicator u (t i)=setIndicator E:=by
      funext x
      unfold superlevelIndicator setIndicator E
      by_cases hx:t i< u x <;> simp [hx]
    obtain ⟨Gi⟩:=hG i
    rw [he] at Gi
    obtain ⟨A,hA,hc⟩:=actualPerimeter_indicator_bad_cover hE Gi
    have hNull:ν (⋃k,A k)=0:=measure_iUnion_null (fun k=>hν _ (hA k))
    have H:∀ᵐ x ∂ν,x∉⋃k,A k:=by
      rw [ae_iff]
      have ee:{x|¬x∉⋃k,A k}=⋃k,A k:=by ext x;simp only [mem_setOf_eq,not_not]
      rw [ee]
      exact hNull
    filter_upwards [H] with x hx
    rw [he]
    exact hc x hx
  exact ae_all_iff.mpr hi

end
end R136

end

/-! ## R136.BVApproxValueOrder -/

@[expose] public section
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1600000

lemma posAvg_const {d:ℕ} (x:BVSpace d) {r:ℝ} (hr:0< r) (c:ℝ≥0∞):
    posBallAvg (fun _=>c) x r=c:=by
  unfold posBallAvg
  rw [lintegral_const,Measure.restrict_apply_univ]
  exact ENNReal.mul_div_cancel_right (measure_ball_pos volume x hr).ne' measure_ball_lt_top.ne

lemma posAvg_add {d:ℕ} {f g:BVSpace d→ℝ≥0∞} (hf:AEMeasurable f volume) (x:BVSpace d) (r:ℝ):
    posBallAvg (fun y=>f y+g y) x r=posBallAvg f x r+posBallAvg g x r:=by
  unfold posBallAvg
  rw [lintegral_add_left' hf.restrict,ENNReal.add_div]

lemma posAvg_mul_const {d:ℕ} {f:BVSpace d→ℝ≥0∞} (hf:AEMeasurable f volume)
    (x:BVSpace d) (r:ℝ) (C:ℝ≥0∞):
    posBallAvg (fun y=>C*f y) x r=C*posBallAvg f x r:=by
  unfold posBallAvg
  rw [lintegral_const_mul'' _ hf.restrict,mul_div_assoc]

/-- Ordering of true strong approximate values from pointwise ordering of
locally integrable functions, independent of a BV structure theorem. -/
theorem strongApproxValue_order {d:ℕ} {u w:BVSpace d→ℝ} (hu:LocallyIntegrable u volume)
    {x:BVSpace d} {L M:ℝ} (huw:∀ y,u y≤ w y) (hL:strongApproxValue u x L) (hM:strongApproxValue w x M):
    L≤ M:=by
  by_contra h
  have hlt:0< L-M:=sub_pos.mpr (lt_of_not_ge h)
  have H(r:ℝ) (hr:0< r):ENNReal.ofReal (L-M)≤
      posBallAvg (fun y=>ENNReal.ofReal |u y-L|) x r+
      posBallAvg (fun y=>ENNReal.ofReal |w y-M|) x r:=by
    have hm : AEMeasurable (fun y => ENNReal.ofReal |u y-L|) volume := by
      have H : AEMeasurable (fun y => ENNReal.ofReal |(u - (fun _ : BVSpace d => L)) y|) volume :=
        (hu.aestronglyMeasurable.aemeasurable.sub aemeasurable_const).abs.ennreal_ofReal
      exact H.congr (Eventually.of_forall (fun y => by simp only [Pi.sub_apply]))
    rw [←posAvg_add hm,←posAvg_const x hr (ENNReal.ofReal (L-M))]
    unfold posBallAvg
    apply mul_le_mul_left
    apply lintegral_mono
    intro y
    change ENNReal.ofReal (L-M)≤ ENNReal.ofReal |u y-L|+ENNReal.ofReal |w y-M|
    rw [←ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (by linarith [neg_abs_le (u y-L),le_abs_self (w y-M),huw y])
  have hT:Tendsto (fun r=>posBallAvg (fun y=>ENNReal.ofReal |u y-L|) x r+
      posBallAvg (fun y=>ENNReal.ofReal |w y-M|) x r) (𝓝[>] (0:ℝ)) (𝓝 0):=by
    simpa using hL.add hM
  have HC:ENNReal.ofReal (L-M)≤0:=ge_of_tendsto hT ((show ∀ᶠ r:ℝ in 𝓝[>] (0:ℝ),0< r from self_mem_nhdsWithin).mono H)
  exact (not_le_of_gt (ENNReal.ofReal_pos.mpr hlt)) HC

lemma strongApproxValue_const {d:ℕ} (x:BVSpace d) (c:ℝ):
    strongApproxValue (fun _=>c) x c:=by
  unfold strongApproxValue
  apply tendsto_const_nhds.congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  simp_rw [_root_.sub_self,abs_zero,ENNReal.ofReal_zero]
  exact (posAvg_const x hr 0).symm

end
end R136

end

/-! ## R136.BVBoundedApproxReconstruct -/

@[expose] public section
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 2000000

lemma local_abs_sub_integrable {d:ℕ} {u:BVSpace d→ℝ} (hu:LocallyIntegrable u volume) (L:ℝ):
    LocallyIntegrable (fun y=>|u y-L|) volume:=by
  have he : (fun y => |u y-L|) = (fun y => |((u - (fun _ : BVSpace d => L)) : BVSpace d → ℝ) y|) := by funext y; rw [Pi.sub_apply]
  rw [he]
  simpa only [Real.norm_eq_abs] using locallyIntegrableOn_univ.mp ((hu.sub (locallyIntegrable_const L)).locallyIntegrableOn univ).norm

lemma realBallMean_nonnegative {d:ℕ} {u:BVSpace d→ℝ} (hu:∀y,0≤ u y) (x:BVSpace d) (r:ℝ):
    0≤ realBallMean u x r:=mul_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg) (integral_nonneg hu)

lemma strong_real_mean_error_tendsto {d:ℕ} {u:BVSpace d→ℝ} (hu:LocallyIntegrable u volume) {x:BVSpace d} {L:ℝ}
    (h:strongApproxValue u x L):
    Tendsto (realBallMean (fun y=>|u y-L|) x) (𝓝[>] (0:ℝ)) (𝓝 0):=by
  have HI:=local_abs_sub_integrable hu L
  have H:∀ᶠ r:ℝ in 𝓝[>] (0:ℝ),(posBallAvg (fun y=>ENNReal.ofReal |u y-L|) x r).toReal=
      realBallMean (fun y=>|u y-L|) x r:=by
    filter_upwards [self_mem_nhdsWithin] with r hr
    rw [posBallAvg_real_local HI (fun _=>abs_nonneg _) x hr,ENNReal.toReal_ofReal (realBallMean_nonnegative (fun _=>abs_nonneg _) x r)]
  have HT: Tendsto (fun r=>(posBallAvg (fun y=>ENNReal.ofReal |u y-L|) x r).toReal) (𝓝[>] (0:ℝ)) (𝓝 0):=by
    simpa [Function.comp_def] using (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp h
  exact HT.congr' H

lemma strong_of_real_mean_error_tendsto {d:ℕ} {u:BVSpace d→ℝ} (hu:LocallyIntegrable u volume) {x:BVSpace d} {L:ℝ}
    (h:Tendsto (realBallMean (fun y=>|u y-L|) x) (𝓝[>] (0:ℝ)) (𝓝 0)):
    strongApproxValue u x L:=by
  have HI:=local_abs_sub_integrable hu L
  have H:∀ᶠ r:ℝ in 𝓝[>] (0:ℝ),ENNReal.ofReal (realBallMean (fun y=>|u y-L|) x r)=
      posBallAvg (fun y=>ENNReal.ofReal |u y-L|) x r:=by
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact (posBallAvg_real_local HI (fun _=>abs_nonneg _) x hr).symm
  have HT:Tendsto (fun r=>ENNReal.ofReal (realBallMean (fun y=>|u y-L|) x r)) (𝓝[>] (0:ℝ)) (𝓝 0):=by
    simpa [Function.comp_def] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp h
  exact HT.congr' H

lemma realBallMean_affine_bound {d:ℕ} {a b z:BVSpace d→ℝ}
    (ha:LocallyIntegrable a volume) (hb:LocallyIntegrable b volume) (hz:LocallyIntegrable z volume)
    (c M:ℝ) (h:∀y,z y≤ c+M*(a y+b y)) (x:BVSpace d) {r:ℝ} (hr:0< r):
    realBallMean z x r≤ c+M*(realBallMean a x r+realBallMean b x r):=by
  let μ:=volume.restrict (ball x r)
  let V:ℝ:=(volume (ball x r)).toReal
  have hV:0< V:=ENNReal.toReal_pos (measure_ball_pos volume x hr).ne' measure_ball_lt_top.ne
  letI:IsFiniteMeasure μ:=⟨by unfold μ;rw [Measure.restrict_apply_univ];exact measure_ball_lt_top⟩
  have hIa:Integrable a μ:=localIntegrable_ball ha x r
  have hIb:Integrable b μ:=localIntegrable_ball hb x r
  have hIz:Integrable z μ:=localIntegrable_ball hz x r
  have H:∫ y,z y ∂μ ≤ ∫ y,c+M*(a y+b y) ∂μ:=
    integral_mono hIz ((integrable_const _).add ((hIa.add hIb).const_mul _)) h
  unfold realBallMean
  change V⁻¹*(∫ y,z y ∂μ)≤ c+M*(V⁻¹*(∫ y,a y ∂μ)+V⁻¹*(∫ y,b y ∂μ))
  refine (mul_le_mul_of_nonneg_left H (inv_nonneg.mpr hV.le)).trans_eq ?_
  change V⁻¹*(∫ y,c+M*(a+b) y ∂μ)=_
  rw [integral_add (integrable_const _) ((hIa.add hIb).const_mul _),integral_const,smul_eq_mul,Measure.real_def,Measure.restrict_apply_univ,
    integral_const_mul]
  change V⁻¹*(V*c+M*(∫ y,a y+b y ∂μ))=_
  rw [integral_add hIa hIb]
  change V⁻¹*(V*c+M*((∫ y,a y ∂μ)+(∫ y,b y ∂μ)))=_
  field_simp [hV.ne'] <;> ring

/-- Countably dense superlevel strong density zero/one reconstructs a finite
strong approximate value for every bounded, locally integrable real function. -/
theorem strong_approx_of_dense_bounded_levels {d:ℕ} {u:BVSpace d→ℝ} (hu:LocallyIntegrable u volume)
    {M:ℝ} (hM:0≤ M) (hb:∀y,|u y|≤ M) (x:BVSpace d)
    {ι:Type*} (t:ι→ℝ) (hDense:∀ a b:ℝ,a< b→∃ i:ι,a< t i ∧ t i< b)
    (hLevel:∀ i:ι,strongApproxValue (superlevelIndicator u (t i)) x 0 ∨
      strongApproxValue (superlevelIndicator u (t i)) x 1):
    ∃ L:ℝ,strongApproxValue u x L:=by
  let S:Set ℝ:={s|∃i:ι,t i=s ∧ strongApproxValue (superlevelIndicator u (t i)) x 1}
  have hbelow(i:ι) (hi:t i< -M):t i∈S:=by
    refine ⟨i,rfl,?_⟩
    have H:superlevelIndicator u (t i)=fun _=>1:=by
      funext y
      unfold superlevelIndicator
      rw [if_pos (hi.trans_le (abs_le.mp (hb y)).1)]
    rw [H]
    exact strongApproxValue_const x 1
  have hS:S.Nonempty:=by
    obtain ⟨i,hi1,hi2⟩:=hDense (-M-2) (-M-1) (by linarith)
    exact ⟨t i,hbelow i (hi2.trans (by linarith))⟩
  have hUpper:∀s∈S,s≤ M:=by
    rintro s ⟨i,his,hi⟩
    by_contra hn
    have H:superlevelIndicator u (t i)=fun _=>0:=by
      funext y
      unfold superlevelIndicator
      rw [if_neg (not_lt_of_ge ((abs_le.mp (hb y)).2.trans (by linarith)))]
    rw [H] at hi
    have HC:=strongApproxValue_order (locallyIntegrable_const (0:ℝ)) (fun _=>le_rfl)
      hi (strongApproxValue_const x 0)
    norm_num at HC
  have hSM:BddAbove S:=⟨M,hUpper⟩
  let L:=sSup S
  have hLM:L≤ M:=csSup_le hS hUpper
  have hLM':-M≤ L:=by
    by_contra hn
    have hlt:L< -M:=lt_of_not_ge hn
    obtain ⟨i,hi1,hi2⟩:=hDense L (-M) hlt
    exact (not_lt_of_ge (le_csSup hSM (hbelow i hi2))) hi1
  refine ⟨L,strong_of_real_mean_error_tendsto hu ?_⟩
  refine tendsto_order.mpr ⟨?_,?_⟩
  · intro a ha
    exact Eventually.of_forall (fun r=>ha.trans_le (realBallMean_nonnegative (fun _=>abs_nonneg _) x r))
  · intro b hb'
    let ε:ℝ:=b/2
    have hε:0<ε:=by unfold ε;positivity
    obtain ⟨s,hs,hsL⟩:=exists_lt_of_lt_csSup hS (sub_lt_self L hε)
    obtain ⟨i,his,hI⟩:=hs
    obtain ⟨j,hjL,hj⟩:=hDense L (L+ε) (lt_add_of_pos_right L hε)
    have hJ:strongApproxValue (superlevelIndicator u (t j)) x 0:=by
      rcases hLevel j with h|h
      · exact h
      · exact (not_lt_of_ge (le_csSup hSM (show t j∈S from ⟨j,rfl,h⟩)) hjL).elim
    let e1:=fun y=>|superlevelIndicator u (t i) y-1|
    let e2:=fun y=>|superlevelIndicator u (t j) y-0|
    have h1:=strong_real_mean_error_tendsto (superlevelIndicator_locallyIntegrable hu (t i)) hI
    have h2:=strong_real_mean_error_tendsto (superlevelIndicator_locallyIntegrable hu (t j)) hJ
    have hBox(y:BVSpace d):|u y-L|≤ε+2*M*(e1 y+e2 y):=by
      by_cases hi:t i< u y
      · by_cases hj':t j< u y
        · have H1:0≤ e1 y:=abs_nonneg _
          have H2:e2 y=1:=by simp [e2,superlevelIndicator,hj']
          have H3:|u y-L|≤2*M:=by
            rw [abs_le]
            constructor <;> linarith [(abs_le.mp (hb y)).1,(abs_le.mp (hb y)).2]
          rw [H2]
          nlinarith [mul_nonneg hM H1]
        · have H1:|u y-L|≤ε:=by
            rw [abs_le]
            constructor <;> linarith [le_of_not_gt hj']
          exact H1.trans (le_add_of_nonneg_right (by unfold e1 e2;positivity))
      · have H1:e1 y=1:=by simp [e1,superlevelIndicator,hi]
        have H2:0≤ e2 y:=abs_nonneg _
        have H3:|u y-L|≤2*M:=by
          rw [abs_le]
          constructor <;> linarith [(abs_le.mp (hb y)).1,(abs_le.mp (hb y)).2]
        rw [H1]
        nlinarith [mul_nonneg hM H2]
    have HT:Tendsto (fun r=>ε+2*M*(realBallMean e1 x r+realBallMean e2 x r)) (𝓝[>] (0:ℝ)) (𝓝 ε):=by
      simpa only [add_zero,mul_zero] using (tendsto_const_nhds (x:=ε)).add
        ((tendsto_const_nhds (x:=2*M)).mul (h1.add h2))
    filter_upwards [HT.eventually (Iio_mem_nhds (show ε< b by unfold ε;linarith)),self_mem_nhdsWithin] with r hr hr0
    exact (realBallMean_affine_bound (local_abs_sub_integrable (superlevelIndicator_locallyIntegrable hu _) 1)
      (local_abs_sub_integrable (superlevelIndicator_locallyIntegrable hu _) 0) (local_abs_sub_integrable hu L)
      ε (2*M) hBox x hr0).trans_lt hr

end
end R136

end

/-! ## R136.BVInfiniteApproxNull -/

@[expose] public section
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1900000

def approxPlusInfinity {d:ℕ} (u:BVSpace d→ℝ):Set (BVSpace d):=
  {x|∀ t:ℝ,strongApproxValue (superlevelIndicator u t) x 1}

lemma indicator_mean_tends_one {d:ℕ} {E:Set (BVSpace d)} (hE:MeasurableSet E) (x:BVSpace d)
    (h:strongApproxValue (setIndicator E) x 1):
    Tendsto (realBallMean (setIndicator E) x) (𝓝[>] (0:ℝ)) (𝓝 1):=by
  have HT:=strong_real_mean_error_tendsto (setIndicator_localIntegrable hE) h
  have hEq:(fun y:BVSpace d=>|setIndicator E y-1|)=(fun y=>1-setIndicator E y):=by
    funext y
    rw [abs_of_nonpos (sub_nonpos.mpr (setIndicator_bounds E y).2),neg_sub]
  rw [hEq] at HT
  have hT:Tendsto (fun r=>1-realBallMean (setIndicator E) x r) (𝓝[>] (0:ℝ)) (𝓝 0):=
    HT.congr' ((show ∀ᶠ r:ℝ in 𝓝[>] (0:ℝ),0< r from self_mem_nhdsWithin).mono
      (fun r hr=>setIndicator_complement_mean hE x hr))
  simpa using (tendsto_const_nhds (x:=(1:ℝ))).sub hT

lemma superlevel_mean_large_radius_bound {d:ℕ} {u:BVSpace d→ℝ} (hm:Measurable u) (hu:Integrable u volume)
    (x:BVSpace d) {r t:ℝ} (hr:0< r) (ht:0< t):
    realBallMean (setIndicator {y|t< u y}) x r ≤ (∫ y,‖u y‖)/(t*(volume (ball x r)).toReal):=by
  let E:Set (BVSpace d):={y|t< u y}
  let μ:=volume.restrict (ball x r)
  let V:ℝ:=(volume (ball x r)).toReal
  have hE:MeasurableSet E:=measurableSet_lt measurable_const hm
  have hV:0< V:=ENNReal.toReal_pos (measure_ball_pos volume x hr).ne' measure_ball_lt_top.ne
  have hI:Integrable (setIndicator E) μ:=localIntegrable_ball (setIndicator_localIntegrable hE) x r
  have hPt(y:BVSpace d):setIndicator E y≤‖u y‖/t:=by
    unfold setIndicator E
    by_cases hy:t< u y
    · rw [indicator_of_mem (show y∈{z|t< u z} from hy)]
      exact (le_div_iff₀ ht).mpr (by rw [one_mul,Real.norm_eq_abs];exact hy.le.trans (le_abs_self _))
    · rw [indicator_of_notMem (show y∉{z|t< u z} from hy)]
      exact div_nonneg (norm_nonneg _) ht.le
  have hU:∫ y,setIndicator E y ∂μ ≤ (∫ y,‖u y‖)/t:=by
    calc
      _ ≤ ∫ y,‖u y‖/t ∂μ:=integral_mono hI (hu.norm.integrableOn.div_const _) hPt
      _ = (∫ y,‖u y‖ ∂μ)/t:=integral_div _ _
      _ ≤ _:=div_le_div_of_nonneg_right (setIntegral_le_integral hu.norm (Eventually.of_forall fun _=>norm_nonneg _)) ht.le
  unfold realBallMean
  change V⁻¹*(∫ y,setIndicator E y ∂μ)≤(∫ y,‖u y‖)/(t*V)
  exact (mul_le_mul_of_nonneg_left hU (inv_nonneg.mpr hV.le)).trans_eq (by rw [div_eq_mul_inv,div_eq_mul_inv,mul_inv_rev];ring)

/-- The set where an integrable BV function has strong approximate +∞
value has zero codimension-one Hausdorff measure. High level sets of
vanishing actual perimeter force a half-density ball of vanishing radius;
the varying-measure Vitali budget then vanishes. -/
theorem actualBV_plusInfinity_hausdorff_null {n:ℕ} {u:BVSpace (n+1)→ℝ} (hm:Measurable u)
    (hu:Integrable u volume) (G:PolarGradient univ u):
    μH[(n:ℝ)] (approxPlusInfinity u)=0:=by
  let r(k:ℕ):ℝ:=1/((k:ℝ)+1)
  have hr(k:ℕ):0< r k:=by unfold r;positivity
  let V(k:ℕ):ℝ:=(volume (ball (0:BVSpace (n+1)) (r k))).toReal
  have hV(k:ℕ):0< V k:=ENNReal.toReal_pos (measure_ball_pos volume _ (hr k)).ne' measure_ball_lt_top.ne
  let R(k:ℕ):ℝ:=1+4*(∫ x,‖u x‖)/V k
  have hR(k:ℕ):0< R k:=by unfold R;positivity
  choose t ht H hH using (fun k:ℕ=>actualBV_high_level_small_perimeter hu.locallyIntegrable G (R k) (hr k))
  let E(k:ℕ):Set (BVSpace (n+1)):={y|t k< u y}
  have hE(k:ℕ):MeasurableSet (E k):=measurableSet_lt measurable_const hm
  have he(k:ℕ):superlevelIndicator u (t k)=setIndicator (E k):=by
    funext y
    unfold superlevelIndicator E setIndicator
    by_cases h:t k< u y <;> simp [h]
  let P(k:ℕ):PolarGradient univ (setIndicator (E k)):=he k ▸ H k
  have hPm(k:ℕ):(P k).mass univ≤ ENNReal.ofReal (6*((n+1:ℕ):ℝ)*r k):=by
    change (he k ▸ H k : PolarGradient univ (setIndicator (E k))).mass univ≤_
    generalize he k = h
    cases h
    exact hH k
  have hMt:Tendsto (fun k=>(P k).mass univ) atTop (𝓝 0):=by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (h:=fun k=>ENNReal.ofReal (6*((n+1:ℕ):ℝ)*r k)) ?_ (fun _=>zero_le) hPm
    have HT:Tendsto (fun k=>6*((n+1:ℕ):ℝ)*r k) atTop (𝓝 0):=by
      simpa [r] using (tendsto_const_nhds (x:=6*((n+1:ℕ):ℝ))).mul tendsto_one_div_add_atTop_nhds_zero_nat
    simpa [Function.comp_def] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp HT
  let c:ℝ≥0∞:=ENNReal.ofReal ((1/4:ℝ)*(unitVolume (n+1)).toReal/(2^(n+1)*2^n))
  have hVol:0<(unitVolume (n+1)).toReal:=ENNReal.toReal_pos (unitVolume_pos (n+1)).ne' (unitVolume_ne_top (n+1))
  have hc:0< c:=ENNReal.ofReal_pos.mpr (by positivity)
  apply hausdorff_null_of_vanishing_density_budget (fun k=>(P k).mass) hMt (fun k=>2*r k)
    (fun k=>mul_pos (by norm_num) (hr k))
    (by simpa [r] using (tendsto_const_nhds (x:=(2:ℝ))).mul tendsto_one_div_add_atTop_nhds_zero_nat)
    (approxPlusInfinity u) hc ENNReal.ofReal_ne_top n
  intro k x hx
  let p:=realBallMean (setIndicator (E k)) x
  have hp:Tendsto p (𝓝[>] (0:ℝ)) (𝓝 1):=by
    apply indicator_mean_tends_one (hE k)
    rw [←he]
    exact hx (t k)
  have hpR:p (r k)≤1/4:=by
    have h1:=superlevel_mean_large_radius_bound hm hu x (hr k) ((hR k).trans (ht k))
    rw [volume_ball_scale x (hr k),←volume_ball_scale (0:BVSpace (n+1)) (hr k)] at h1
    change p (r k)≤(∫ y,‖u y‖)/(t k*V k) at h1
    refine h1.trans ((div_le_iff₀ (mul_pos ((hR k).trans (ht k)) (hV k))).mpr ?_)
    have Ht:=ht k
    unfold R at Ht
    have HH:=mul_lt_mul_of_pos_right Ht (hV k)
    rw [add_mul,one_mul,div_mul_cancel₀ _ (hV k).ne'] at HH
    nlinarith [hV k]
  have hEv:∀ᶠ s:ℝ in 𝓝[>] (0:ℝ),0< s ∧ s< r k ∧ 1/2< p s:=by
    exact (show ∀ᶠ s:ℝ in 𝓝[>] (0:ℝ),0< s from self_mem_nhdsWithin).and
      ((show ∀ᶠ s:ℝ in 𝓝[>] (0:ℝ),s< r k from mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (hr k))).and (hp.eventually (Ioi_mem_nhds (by norm_num))))
  obtain ⟨s,hs,hsR,hps⟩:=hEv.exists
  have hpC:ContinuousOn p (Icc s (r k)):=
    (realBallMean_radius_continuousOn (setIndicator_localIntegrable (hE k)) x).mono (fun y hy=>hs.trans_le hy.1)
  obtain ⟨a,ha,hpa⟩:=intermediate_value_Icc' hsR.le hpC
    (show (1/2:ℝ)∈Icc (p (r k)) (p s) from ⟨by linarith, hps.le⟩)
  have ha0:0< a:=hs.trans_le ha.1
  have haR:a≤ r k:=ha.2
  refine ⟨2*a,mul_pos (by norm_num) ha0,mul_le_mul_of_nonneg_left haR (by norm_num),?_⟩
  have hm: (1/4:ℝ)≤ p a*(1-p a):=by rw [hpa];norm_num
  exact setIndicator_density_midpoint (hE k) (P k) x ha0 (by norm_num) hm

end
end R136

end

/-! ## R136.BVMeanOscillationDiffuse -/

@[expose] public section
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1700000

def ballMeanOscillation {d:ℕ} (u:BVSpace d→ℝ) (x:BVSpace d) (r:ℝ):ℝ:=
  realBallMean (fun y=>|u y-realBallMean u x r|) x r

lemma ballMeanOscillation_nonneg {d:ℕ} (u:BVSpace d→ℝ) (x:BVSpace d) (r:ℝ):
    0≤ ballMeanOscillation u x r:=
  mul_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg) (integral_nonneg fun _=>abs_nonneg _)

/-- A nonvanishing mean oscillation forces positive codimension-one
variation density via the actual local BV Poincare inequality. -/
lemma ballMeanOscillation_density {n:ℕ} {u:BVSpace (n+1)→ℝ} (hu:LocallyIntegrable u volume)
    (G:PolarGradient univ u) (x:BVSpace (n+1)) {r δ:ℝ} (hr:0< r) (hδ:0<δ)
    (hmid:δ≤ ballMeanOscillation u x r):
    ENNReal.ofReal (δ*(unitVolume (n+1)).toReal/((2:ℝ)^(n+2)*2^n))*(ENNReal.ofReal (2*r))^n≤
      G.mass (ball x (2*r)):=by
  letI:IsFiniteMeasure G.mass:=⟨G.finite⟩
  let O:=ballMeanOscillation u x r
  let V:ℝ:=(unitVolume (n+1)).toReal
  let B:ℝ:=(volume (ball x r)).toReal
  have hB:0< B:=ENNReal.toReal_pos (measure_ball_pos volume x hr).ne' measure_ball_lt_top.ne
  have hV:0< V:=ENNReal.toReal_pos (unitVolume_pos _).ne' (unitVolume_ne_top _)
  have hBV:B=r^(n+1)*V:=by
    unfold B V
    rw [volume_ball_scale x hr,ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity)]
  have hI:IntegrableOn (fun y=>|u y-realBallMean u x r|) (ball x r) volume:=
    ((localIntegrable_ball hu x r).sub (locallyIntegrable_const _ |>.integrableOn_isCompact (isCompact_closedBall x r) |>.mono_set ball_subset_closedBall)).abs
  have hO:(∫ y in ball x r,|u y-realBallMean u x r|)=O*B:=by
    unfold O ballMeanOscillation realBallMean
    change (∫ y in ball x r,|u y-realBallMean u x r|)=B⁻¹*(∫ y in ball x r,|u y-realBallMean u x r|)*B
    field_simp [hB.ne']
  have H:=bv_poincare_ball hu G x hr (show r<2*r by linarith)
  rw [←ofReal_integral_eq_lintegral_ofReal hI (Eventually.of_forall fun _=>abs_nonneg _),hO] at H
  have htop:(2:ℝ≥0∞)^(n+1)*ENNReal.ofReal (2*r)*G.mass (ball x (2*r))<⊤:=
    ENNReal.mul_lt_top (ENNReal.mul_lt_top (ENNReal.pow_lt_top (by norm_num)) ENNReal.ofReal_lt_top) (measure_lt_top _ _)
  have Hreal:=ENNReal.toReal_mono htop.ne H
  rw [ENNReal.toReal_ofReal (mul_nonneg (ballMeanOscillation_nonneg u x r) hB.le),
    ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_ofNat,hBV] at Hreal
  have H1:δ*V*r^n ≤ (2:ℝ)^(n+2)*(G.mass (ball x (2*r))).toReal:=by
    apply le_of_mul_le_mul_left ?_ hr
    have HH:=mul_le_mul_of_nonneg_right hmid (show 0 ≤ r^(n+1)*V by positivity)
    rw [pow_succ] at Hreal HH
    rw [show (2:ℝ)^(n+2)=2^(n+1)*2 by rw [pow_succ]]
    nlinarith [HH]
  have H2:(δ*V/((2:ℝ)^(n+2)*2^n))*(2*r)^n≤(G.mass (ball x (2*r))).toReal:=by
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity:0<((2:ℝ)^(n+2)*2^n)),mul_pow]
    calc
      _ = δ*V*r^n*2^n:=by ring
      _ ≤ (2:ℝ)^(n+2)*(G.mass (ball x (2*r))).toReal*2^n:=
        mul_le_mul_of_nonneg_right H1 (by positivity)
      _ = _ := by ring
  rw [←ENNReal.ofReal_pow (by positivity),←ENNReal.ofReal_mul (by positivity)]
  exact (ENNReal.ofReal_le_ofReal H2).trans ENNReal.ofReal_toReal_le

theorem actualBV_mean_oscillation_diffuse_ae {n:ℕ} {u:BVSpace (n+1)→ℝ} (hu:LocallyIntegrable u volume)
    (G:PolarGradient univ u) (ν:Measure (BVSpace (n+1)))
    (hν:∀ A:Set (BVSpace (n+1)),μH[(n:ℝ)] A<⊤→ν A=0):
    ∀ᵐ x ∂ν,Tendsto (ballMeanOscillation u x) (𝓝[>] (0:ℝ)) (𝓝 0):=by
  letI:IsFiniteMeasure G.mass:=⟨G.finite⟩
  let V:ℝ:=(unitVolume (n+1)).toReal
  have hV:0< V:=ENNReal.toReal_pos (unitVolume_pos _).ne' (unitVolume_ne_top _)
  let a(k:ℕ):ℝ:=1/((k:ℝ)+1)
  let c(k:ℕ):ℝ≥0∞:=ENNReal.ofReal (a k*V/((2:ℝ)^(n+2)*2^n))
  let A(k:ℕ):Set (BVSpace (n+1)):=codimUpperDensitySet G.mass (c k) n
  have hk(k:ℕ):0< c k:=ENNReal.ofReal_pos.mpr (by unfold a;positivity)
  have hA(k:ℕ):μH[(n:ℝ)] (A k)<⊤:=(codimUpperDensitySet_hausdorff_le G.mass (hk k) ENNReal.ofReal_ne_top n).trans_lt
    (ENNReal.div_lt_top (ENNReal.mul_lt_top (ENNReal.pow_lt_top (by norm_num)) G.finite).ne (hk k).ne')
  have hN:ν (⋃k,A k)=0:=measure_iUnion_null (fun k=>hν _ (hA k))
  have hAE:∀ᵐ x ∂ν,x∉⋃k,A k:=by
    rw [ae_iff]
    have ee:{x|¬x∉⋃k,A k}=⋃k,A k:=by ext x;simp only [mem_setOf_eq,not_not]
    rw [ee]
    exact hN
  filter_upwards [hAE] with x hx
  refine tendsto_order.mpr ⟨?_,?_⟩
  · intro b hb
    exact Eventually.of_forall (fun r=>hb.trans_le (ballMeanOscillation_nonneg u x r))
  · intro b hb
    obtain ⟨k,hk'⟩:=exists_nat_one_div_lt hb
    have hk'' : a k < b:=hk'
    have hxk:x∉A k:=fun h=>hx (mem_iUnion.mpr ⟨k,h⟩)
    change ¬(∀ ε:ℝ,0<ε→∃r:ℝ,0< r ∧ r≤ε ∧ c k*(ENNReal.ofReal r)^n≤ G.mass (ball x r)) at hxk
    push_neg at hxk
    obtain ⟨ε,hε,hNo⟩:=hxk
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show 0<ε/2 by positivity))] with r hr hrε
    have hmid:ballMeanOscillation u x r< a k:=by
      by_contra hn
      have hn':a k≤ ballMeanOscillation u x r:=le_of_not_gt hn
      have H:=ballMeanOscillation_density hu G x hr (show 0< a k by unfold a;positivity) hn'
      exact (not_le_of_gt (hNo (2*r) (mul_pos (by norm_num) (show 0< r from hr)) (by linarith [show r<ε/2 from hrε]))) H
    exact hmid.trans hk''

end
end R136

end

/-! ## R136.BVFiniteApproxReconstruct -/

@[expose] public section
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 2200000

lemma strong_indicator_one_of_le {d:ℕ} {f g:BVSpace d→ℝ} {x:BVSpace d}
    (hfg:∀ y,f y≤ g y) (hf:∀ y,f y≤1) (hg:∀ y,g y≤1)
    (h:strongApproxValue f x 1):strongApproxValue g x 1:=by
  unfold strongApproxValue at *
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h (Eventually.of_forall fun _=>zero_le)
  apply Eventually.of_forall
  intro r
  unfold posBallAvg
  apply mul_le_mul_left
  apply lintegral_mono
  intro y
  change ENNReal.ofReal |g y-1|≤ ENNReal.ofReal |f y-1|
  rw [abs_of_nonpos (sub_nonpos.mpr (hg y)),abs_of_nonpos (sub_nonpos.mpr (hf y))]
  exact ENNReal.ofReal_le_ofReal (by linarith [hfg y])

lemma superlevel_bounds {d:ℕ} (u:BVSpace d→ℝ) (t:ℝ) (y:BVSpace d):
    0≤ superlevelIndicator u t y ∧ superlevelIndicator u t y≤1:=by
  unfold superlevelIndicator
  split_ifs <;> norm_num

lemma superlevel_mono {d:ℕ} (u:BVSpace d→ℝ) {s t:ℝ} (hst:s≤ t) (y:BVSpace d):
    superlevelIndicator u t y≤ superlevelIndicator u s y:=by
  unfold superlevelIndicator
  split_ifs with h1 h2 h2 <;> try norm_num
  exact (h2 (hst.trans_lt h1)).elim

lemma superlevel_complement_strong_one {d:ℕ} {u:BVSpace d→ℝ} {t:ℝ} {x:BVSpace d}
    (h:strongApproxValue (superlevelIndicator u t) x 0):
    strongApproxValue (fun y=>1-superlevelIndicator u t y) x 1:=by
  unfold strongApproxValue at *
  convert h using 2
  congr 1
  funext y
  rw [show 1-superlevelIndicator u t y-1= -superlevelIndicator u t y by ring,abs_neg,_root_.sub_zero]

lemma superlevel_neg_dominates_complement {d:ℕ} (u:BVSpace d→ℝ) {s t:ℝ} (h:s< -t) (y:BVSpace d):
    1-superlevelIndicator u s y≤ superlevelIndicator (fun z=> -u z) t y:=by
  unfold superlevelIndicator
  split_ifs with h1 h2 h2 <;> try norm_num
  change ¬t < -u y at h2
  linarith

lemma realBallMean_const {d:ℕ} (x:BVSpace d) {r:ℝ} (hr:0< r) (c:ℝ):
    realBallMean (fun _=>c) x r=c:=by
  unfold realBallMean
  rw [integral_const,smul_eq_mul,Measure.real_def,Measure.restrict_apply_univ,←mul_assoc,
    inv_mul_cancel₀ (ENNReal.toReal_ne_zero.mpr ⟨(measure_ball_pos volume x hr).ne',measure_ball_lt_top.ne⟩),one_mul]

lemma realBallMean_scaled_sum {d:ℕ} {f g:BVSpace d→ℝ}
    (hf:LocallyIntegrable f volume) (hg:LocallyIntegrable g volume)
    (x:BVSpace d) (r:ℝ) (C:ℝ):
    realBallMean (fun y=>C*(f y+g y)) x r=C*(realBallMean f x r+realBallMean g x r):=by
  unfold realBallMean
  rw [integral_const_mul,integral_add (localIntegrable_ball hf x r) (localIntegrable_ball hg x r)]
  ring

/-- Dense threshold limits, exclusion of the two extended infinite values,
and actual mean oscillation vanishing reconstruct a finite strong value for
an arbitrary (not necessarily bounded) locally integrable function. -/
theorem strong_approx_of_dense_finite_levels {d:ℕ} {u:BVSpace d→ℝ}
    (hu:LocallyIntegrable u volume) (x:BVSpace d)
    (hPlus:x∉approxPlusInfinity u) (hMinus:x∉approxPlusInfinity (fun y=> -u y))
    (hOsc:Tendsto (ballMeanOscillation u x) (𝓝[>] (0:ℝ)) (𝓝 0))
    {ι:Type*} (t:ι→ℝ) (hDense:∀ a b:ℝ,a< b→∃ i:ι,a< t i ∧ t i< b)
    (hLevel:∀i:ι,strongApproxValue (superlevelIndicator u (t i)) x 0∨strongApproxValue (superlevelIndicator u (t i)) x 1):
    ∃ L:ℝ,strongApproxValue u x L:=by
  let S:Set ℝ:={s|∃i:ι,t i=s ∧ strongApproxValue (superlevelIndicator u (t i)) x 1}
  have hS:S.Nonempty:=by
    by_contra hn
    apply hMinus
    intro a
    obtain ⟨i,hi1,hi2⟩:=hDense (-a-1) (-a) (by linarith)
    have Hi:strongApproxValue (superlevelIndicator u (t i)) x 0:=by
      rcases hLevel i with h|h
      · exact h
      · exact (hn ⟨t i,i,rfl,h⟩).elim
    exact strong_indicator_one_of_le (superlevel_neg_dominates_complement u hi2)
      (fun y=>sub_le_self _ (superlevel_bounds u (t i) y).1)
      (fun y=>(superlevel_bounds (fun z=> -u z) a y).2) (superlevel_complement_strong_one Hi)
  have hSM:BddAbove S:=by
    by_contra hn
    apply hPlus
    intro a
    obtain ⟨b,hb,hba⟩:=not_bddAbove_iff.mp hn a
    obtain ⟨i,his,hI⟩:=hb
    exact strong_indicator_one_of_le (superlevel_mono u (show a≤ t i by linarith))
      (fun y=>(superlevel_bounds u (t i) y).2) (fun y=>(superlevel_bounds u a y).2) hI
  let L:=sSup S
  refine ⟨L,strong_of_real_mean_error_tendsto hu ?_⟩
  refine tendsto_order.mpr ⟨?_,?_⟩
  · intro b hb
    exact Eventually.of_forall (fun r=>hb.trans_le (realBallMean_nonnegative (fun _=>abs_nonneg _) x r))
  · intro b hb
    let ε:ℝ:=b/8
    have hε:0<ε:=by unfold ε;positivity
    obtain ⟨s,hs,hsL⟩:=exists_lt_of_lt_csSup hS (sub_lt_self L hε)
    obtain ⟨i,his,hI⟩:=hs
    obtain ⟨j,hjL,hj⟩:=hDense L (L+ε) (lt_add_of_pos_right L hε)
    have hJ:strongApproxValue (superlevelIndicator u (t j)) x 0:=by
      rcases hLevel j with h|h
      · exact h
      · exact (not_lt_of_ge (le_csSup hSM (show t j∈S from ⟨j,rfl,h⟩)) hjL).elim
    let e1:=fun y=>|superlevelIndicator u (t i) y-1|
    let e2:=fun y=>|superlevelIndicator u (t j) y-0|
    have h1:=strong_real_mean_error_tendsto (superlevelIndicator_locallyIntegrable hu (t i)) hI
    have h2:=strong_real_mean_error_tendsto (superlevelIndicator_locallyIntegrable hu (t j)) hJ
    have he1:LocallyIntegrable e1 volume:=local_abs_sub_integrable (superlevelIndicator_locallyIntegrable hu _) _
    have he2:LocallyIntegrable e2 volume:=local_abs_sub_integrable (superlevelIndicator_locallyIntegrable hu _) _
    have Hb:Tendsto (fun r=>realBallMean e1 x r+realBallMean e2 x r) (𝓝[>] (0:ℝ)) (𝓝 0):=by simpa only [add_zero] using h1.add h2
    filter_upwards [Hb.eventually (Iio_mem_nhds (by norm_num: (0:ℝ)<1/2)),
      hOsc.eventually (Iio_mem_nhds hε),self_mem_nhdsWithin] with r hrBad hrOsc hr
    let p:=realBallMean u x r
    let P:=|p-L|
    let a:=fun y=>|u y-p|
    let e:=fun y=>P*(e1 y+e2 y)
    have ha:LocallyIntegrable a volume:=local_abs_sub_integrable hu p
    have he:LocallyIntegrable e volume:=(he1.add he2).smul P
    have hbox(y:BVSpace d):P≤ ε+1*(a y+e y):=by
      have hP:0≤ P:=abs_nonneg _
      by_cases hi:t i< u y
      · by_cases hj':t j< u y
        · have Hb1:e2 y=1:=by simp [e2,superlevelIndicator,hj']
          unfold e
          rw [Hb1,one_mul]
          nlinarith [mul_nonneg hP (abs_nonneg (superlevelIndicator u (t i) y-1)),show 0≤ a y from abs_nonneg _]
        · have HH:|u y-L|≤ε:=by
            rw [abs_le]
            constructor <;> linarith [le_of_not_gt hj']
          have Ht:P≤ a y+|u y-L|:=by
            unfold P a
            calc
              |p-L|=|(p-u y)+(u y-L)|:=congrArg abs (by ring)
              _≤|p-u y|+|u y-L|:=abs_add_le _ _
              _=|u y-p|+|u y-L|:=by rw [abs_sub_comm p]
          have he0:0≤ e y:=by unfold e e1 e2;positivity
          linarith
      · have Hb1:e1 y=1:=by simp [e1,superlevelIndicator,hi]
        unfold e
        rw [Hb1,one_mul]
        nlinarith [mul_nonneg hP (abs_nonneg (superlevelIndicator u (t j) y-0)),show 0≤ a y from abs_nonneg _]
    have Hmean:=realBallMean_affine_bound ha he (locallyIntegrable_const P) ε 1 hbox x hr
    rw [realBallMean_const x hr,one_mul] at Hmean
    change P≤ε+(ballMeanOscillation u x r+realBallMean (fun y=>P*(e1 y+e2 y)) x r) at Hmean
    rw [realBallMean_scaled_sum he1 he2 x r P] at Hmean
    have hPbound:P< b/2:=by
      have Hbad:0≤ P*(1/2-(realBallMean e1 x r+realBallMean e2 x r)):=mul_nonneg (abs_nonneg _) (sub_nonneg.mpr hrBad.le)
      unfold ε at hrOsc Hmean
      nlinarith
    have Htri(y:BVSpace d):|u y-L|≤ P+1*(a y+0):=by
      unfold a P
      calc
        |u y-L|=|(u y-p)+(p-L)|:=congrArg abs (by ring)
        _≤|u y-p|+|p-L|:=abs_add_le _ _
        _=_:=by ring
    have Hmean2:=realBallMean_affine_bound ha (locallyIntegrable_const 0) (local_abs_sub_integrable hu L) P 1 Htri x hr
    rw [realBallMean_const x hr 0,add_zero,one_mul] at Hmean2
    unfold ε at hrOsc
    exact Hmean2.trans_lt (by change P+ballMeanOscillation u x r< b;linarith)

end
end R136

end

