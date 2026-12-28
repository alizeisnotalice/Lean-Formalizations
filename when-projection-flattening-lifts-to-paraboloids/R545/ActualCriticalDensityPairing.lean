module
public import R545.ActualExtensionTestTTstar
public import R545.ActualPositiveDensityL2
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section
namespace R545.Actual
open MeasureTheory Set Metric R543.Actual R543.GroupedConvolution Filter
open scoped ENNReal NNReal Classical BigOperators Pointwise Topology RealInnerProductSpace FourierTransform ComplexConjugate
noncomputable section
set_option maxHeartbeats 9000000

def densityGraphPhase {d:ℕ}(p:EVec d×ℝ)(x:EVec d):ℂ :=
  chirpPhase x p.1 * quadraticChirp (-p.2) x

def densityGraphFourier {d:ℕ}(f:EVec d → ℝ)(p:EVec d×ℝ):ℂ :=
  fourierMeasure ((actualPositiveDensity f).map (paraboloidMap (d:=d))) (graphProductMap d p)

theorem densityGraphPhase_measurable (d:ℕ) :
    Measurable (fun z:(EVec d×ℝ)×EVec d=>densityGraphPhase z.1 z.2) := by
  unfold densityGraphPhase chirpPhase quadraticChirp
  fun_prop

theorem densityGraphPhase_norm {d:ℕ}(p:EVec d×ℝ)(x:EVec d):‖densityGraphPhase p x‖=1 := by
  rw [densityGraphPhase,norm_mul,chirpPhase_norm,quadraticChirp_norm,one_mul]

theorem densityGraphFourier_integral {d:ℕ}(f:EVec d → ℝ)(hf:Measurable f)(h0:∀x,0≤f x)
    (p:EVec d×ℝ) :
    densityGraphFourier f p=∫x,(f x:ℂ)*densityGraphPhase p x := by
  unfold densityGraphFourier fourierMeasure
  rw [charFun_apply,integral_map (paraboloidMap_continuous d).measurable.aemeasurable (by fun_prop)]
  unfold actualPositiveDensity
  rw [integral_withDensity_eq_integral_toReal_smul hf.ennreal_ofReal (Eventually.of_forall fun _=>ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards with x
  rw [ENNReal.toReal_ofReal (h0 x)]
  unfold densityGraphPhase chirpPhase quadraticChirp
  rw [←Complex.exp_add,real_inner_smul_right,paraboloidMap,graphMap,graphProductMap,graphAppend_inner_both]
  have he:Complex.ofReal (-2*Real.pi*⟪x,p.1⟫)*Complex.I+
      Complex.ofReal (2*Real.pi*(-p.2)*‖x‖^2)*Complex.I=
        Complex.ofReal (-(2*Real.pi)*(⟪x,p.1⟫+‖x‖^2*p.2))*Complex.I := by
    push_cast
    ring
  rw [he]
  simp [Algebra.smul_def, mul_comm]

theorem densityGraphFourier_measurable {d:ℕ}(f:EVec d → ℝ)(hf:Integrable f)(h0:∀x,0≤f x) :
    Measurable (densityGraphFourier f) := by
  letI := actualPositiveDensity_finite f hf h0
  unfold densityGraphFourier fourierMeasure
  exact continuous_charFun.measurable.comp
    ((by fun_prop : Measurable (fun x:EVec (d+1)=>-(2*Real.pi) • x)).comp
      (graphProductMap_preserving d).measurable)

theorem densityGraphFourier_norm_le {d:ℕ}(f:EVec d → ℝ)(hf:Measurable f)(h0:∀x,0≤f x)
    (hI:Integrable f)(p:EVec d×ℝ):‖densityGraphFourier f p‖≤∫x,f x := by
  rw [densityGraphFourier_integral f hf h0]
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  simp_rw [norm_mul,Complex.norm_of_nonneg (h0 _),densityGraphPhase_norm,mul_one]

theorem densityGraphPhase_row_conj {d:ℕ}(G:EVec d×ℝ→ℂ)(t:ℝ)(x:EVec d) :
    (∫ξ,conj (densityGraphPhase (ξ,t) x)*G (ξ,t))=actualExtensionTestRow G t x := by
  unfold densityGraphPhase chirpPhase quadraticChirp actualExtensionTestRow
  simp_rw [map_mul,←Complex.exp_conj,map_mul,Complex.conj_ofReal,Complex.conj_I]
  rw [Real.fourier_eq',←integral_const_mul]
  apply integral_congr_ae
  filter_upwards with ξ
  have h1:Complex.ofReal (-2*Real.pi*⟪x,ξ⟫)*(-Complex.I)=
      Complex.ofReal (-2*Real.pi*⟪ξ,-x⟫)*Complex.I := by
    rw [inner_neg_right,real_inner_comm x ξ]
    push_cast
    ring
  have h2:Complex.ofReal (2*Real.pi*(-t)*‖x‖^2)*(-Complex.I)=
      Complex.ofReal (2*Real.pi*t*‖x‖^2)*Complex.I := by push_cast;ring
  rw [h1,h2]
  ring

theorem densityGraphPhase_test_integrable {d:ℕ}{R A:ℝ}(hA:0≤A)
    (G:EVec d×ℝ→ℂ)(hG:Measurable G)(hB:∀p,‖G p‖≤A)
    (hSupp:∀p∉graphFrequencyBox d R,G p=0)(x:EVec d):
    Integrable (fun p=>conj (densityGraphPhase p x)*G p) (volume.prod volume) := by
  apply (actual_box_test_integrable hA G hG hB hSupp).mono
  · exact ((Complex.continuous_conj.measurable.comp ((densityGraphPhase_measurable d).comp (measurable_id.prodMk measurable_const))).mul hG).aestronglyMeasurable
  · exact Eventually.of_forall fun p=>by simp [norm_mul,densityGraphPhase_norm]

theorem densityGraphPhase_extension {d:ℕ}{R A:ℝ}(hA:0≤A)
    (G:EVec d×ℝ→ℂ)(hG:Measurable G)(hB:∀p,‖G p‖≤A)
    (hSupp:∀p∉graphFrequencyBox d R,G p=0)(x:EVec d):
    (∫p,conj (densityGraphPhase p x)*G p ∂volume.prod volume)=actualExtensionTest G x := by
  rw [integral_prod_symm _ (densityGraphPhase_test_integrable hA G hG hB hSupp x)]
  simp_rw [densityGraphPhase_row_conj]
  rfl

/-- True graph Fourier/test duality for all bounded measurable tests supported in the actual frequency box. -/
theorem densityGraphFourier_dual_pairing {d:ℕ}{R A:ℝ}(hA:0≤A)
    (f:EVec d → ℝ)(hf:Measurable f)(h0:∀x,0≤f x)(hI:Integrable f)
    (G:EVec d×ℝ→ℂ)(hG:Measurable G)(hB:∀p,‖G p‖≤A)
    (hSupp:∀p∉graphFrequencyBox d R,G p=0):
    (∫p,densityGraphFourier f p*conj (G p) ∂volume.prod volume)=
      ∫x,(f x:ℂ)*conj (actualExtensionTest G x) := by
  let H := fun z:(EVec d×ℝ)×EVec d=>(f z.2:ℂ)*densityGraphPhase z.1 z.2*conj (G z.1)
  have hH:Integrable H ((volume.prod volume).prod volume) := by
    apply ((actual_box_test_integrable hA G hG hB hSupp).norm.mul_prod hI).mono
    · exact (((Complex.continuous_ofReal.measurable.comp (hf.comp measurable_snd)).mul (densityGraphPhase_measurable d)).mul (Complex.continuous_conj.measurable.comp (hG.comp measurable_fst))).aestronglyMeasurable
    · filter_upwards with z
      simp [H,norm_mul,densityGraphPhase_norm,Complex.norm_of_nonneg (h0 _),Real.norm_of_nonneg (h0 _),mul_comm]
  calc
    _ = ∫p, (∫x,H (p,x)) ∂volume.prod volume := by
      apply integral_congr_ae
      filter_upwards with p
      rw [densityGraphFourier_integral f hf h0,←integral_mul_const]
    _ = ∫z,H z ∂(volume.prod volume).prod volume := (integral_prod H hH).symm
    _ = ∫x,∫p,H (p,x) ∂volume.prod volume := integral_prod_symm H hH
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with x
      unfold H
      simp only [mul_assoc]
      rw [integral_const_mul,←densityGraphPhase_extension hA G hG hB hSupp x]
      congr 1
      rw [←integral_conj]
      apply integral_congr_ae
      filter_upwards with p
      simp [map_mul]

end
end R545.Actual
