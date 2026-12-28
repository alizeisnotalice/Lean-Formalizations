module
public import R545.ActualWeightedANC
public import R545.ActualFoldANC
public import R543.ActualANCTranslation

@[expose] public section
namespace R545.Actual
open MeasureTheory Set Metric R543.Actual R543.GroupedConvolution
open scoped ENNReal NNReal Classical BigOperators Pointwise Topology RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 7000000

def foldWeightedLaw {d:ℕ}(μ:Measure (EVec d))(z:EVec d):Measure (EVec d):=
  (translatedMeasure (exponentialLocal μ z) z).map (foldVector (d:=d))

def foldWeightedMass {d:ℕ}(μ:Measure (EVec d))(z:EVec d):ℝ≥0∞:=
  exponentialLocal μ z univ

def foldNormalizedLaw {d:ℕ}(μ:Measure (EVec d))(z:EVec d):Measure (EVec d):=
  (foldWeightedMass μ z)⁻¹ • foldWeightedLaw μ z

theorem exponentialLocal_le {d:ℕ}(μ:Measure (EVec d))(z:EVec d):exponentialLocal μ z≤μ:=by
  apply Measure.le_iff.mpr
  intro S hS
  rw[exponentialLocal,withDensity_apply _ hS]
  exact (lintegral_mono (fun x=>exponentialWeight_le_one z x)).trans_eq
    (by simp [Measure.restrict_apply MeasurableSet.univ])

theorem foldWeightedMass_pos {d:ℕ}(μ:Measure (EVec d))[IsProbabilityMeasure μ](z:EVec d):
    0<foldWeightedMass μ z:=by
  unfold foldWeightedMass exponentialLocal
  rw[withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
  by_contra! h
  have he:(∫⁻ x,exponentialWeight z x ∂μ)=0:=le_antisymm h bot_le
  rw[lintegral_eq_zero_iff (exponentialWeight_measurable z)] at he
  obtain ⟨x,hx⟩:=he.exists
  exact (exponentialWeight_pos z x).ne' hx

theorem foldWeightedMass_fin {d:ℕ}(μ:Measure (EVec d))[IsProbabilityMeasure μ](z:EVec d):
    foldWeightedMass μ z≠∞:=ne_of_lt ((show foldWeightedMass μ z≤1 from
      (exponentialLocal_le μ z univ).trans_eq measure_univ).trans_lt ENNReal.one_lt_top)

theorem foldWeightedLaw_mass {d:ℕ}(μ:Measure (EVec d))(z:EVec d):
    foldWeightedLaw μ z univ=foldWeightedMass μ z:=by
  rw[foldWeightedLaw,Measure.map_apply (foldVector_lipschitz d).continuous.measurable MeasurableSet.univ,
    preimage_univ,translatedMeasure,Measure.map_apply (by fun_prop) MeasurableSet.univ,preimage_univ]
  rfl

theorem foldNormalizedLaw_probability {d:ℕ}(μ:Measure (EVec d))[IsProbabilityMeasure μ](z:EVec d):
    IsProbabilityMeasure (foldNormalizedLaw μ z):=by
  constructor
  rw[foldNormalizedLaw,Measure.smul_apply,smul_eq_mul,foldWeightedLaw_mass,ENNReal.inv_mul_cancel]
  · exact (foldWeightedMass_pos μ z).ne'
  · exact foldWeightedMass_fin μ z

theorem foldWeightedLaw_scaled {d:ℕ}(μ:Measure (EVec d))[IsProbabilityMeasure μ](z:EVec d):
    foldWeightedMass μ z • foldNormalizedLaw μ z=foldWeightedLaw μ z:=by
  rw[foldNormalizedLaw,smul_smul,ENNReal.mul_inv_cancel (foldWeightedMass_pos μ z).ne' (foldWeightedMass_fin μ z),one_smul]

theorem unitCube_closed {d:ℕ}:IsClosed (unitCube (d:=d)):=by
  rw[show unitCube (d:=d)=(⋂i:Fin d,{x:EVec d|x i∈Icc (0:ℝ) 1}) from by ext x;simp[unitCube]]
  exact isClosed_iInter fun i=>isClosed_Icc.preimage (PiLp.continuous_apply _ _ i)
theorem unitCube_norm_bound {d:ℕ}(x:EVec d)(hx:x∈unitCube):‖x‖≤Real.sqrt d:=by
  apply (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
  rw[Real.sq_sqrt (by positivity),EuclideanSpace.real_norm_sq_eq]
  calc
    _ ≤ ∑_:Fin d,(1:ℝ):=Finset.sum_le_sum fun i _=>by
      have hh:=hx i
      nlinarith [mul_nonneg hh.1 (sub_nonneg.mpr hh.2)]
    _ = _:=by simp

theorem unitCube_compact (d:ℕ):IsCompact (unitCube (d:=d)):=by
  apply isCompact_of_isClosed_isBounded unitCube_closed
  exact isBounded_closedBall.subset fun x hx=>mem_closedBall.mpr (by rw[dist_zero_right];exact unitCube_norm_bound x hx)

theorem foldNormalizedLaw_supported {d:ℕ}(μ:Measure (EVec d))(z:EVec d):
    foldNormalizedLaw μ z (unitCube (d:=d))ᶜ=0:=by
  rw[foldNormalizedLaw,Measure.smul_apply,smul_eq_mul,foldWeightedLaw,
    Measure.map_apply (foldVector_lipschitz d).continuous.measurable unitCube_closed.measurableSet.compl]
  rw[show foldVector (d:=d)⁻¹'(unitCube (d:=d))ᶜ=∅ from Set.eq_empty_iff_forall_notMem.mpr
    (fun x hx=>hx (foldVector_range x)),measure_empty,mul_zero]

theorem wideANC_smul {d:ℕ}(μ:Measure (EVec d))(s:ℝ≥0∞){c r₀:ℝ}(φ:ℝ → ℝ)
    (h:wideEuclideanANC μ c r₀ φ):
    wideEuclideanANC (s•μ) c r₀ φ:=by
  intro x r hr hr₀ t ht ht1 e he a
  simp only[Measure.smul_apply,smul_eq_mul]
  calc
    _ ≤ s*(ENNReal.ofReal (φ t)*μ (ball x (c*r))):=mul_le_mul_right (h x r hr hr₀ t ht ht1 e he a) _
    _ = _:=by ac_rfl

def foldedLocalModulus (d:ℕ)(c r₀:ℝ)(φ:ℝ → ℝ)(t:ℝ):ℝ:=
  (2:ℝ)^d*max 0 (Real.exp ((1+c)*r₀)*max 0 (φ t))

theorem foldedLocalModulus_small (d:ℕ)(c r₀:ℝ)(φ:ℝ → ℝ)(hφ:ancModulus φ):
    ancModulus (foldedLocalModulus d c r₀ φ):=by
  intro ε hε
  let A:ℝ:=(2:ℝ)^d*Real.exp ((1+c)*r₀)
  have hA:0<A:=by dsimp[A];positivity
  obtain ⟨s,hs,h⟩:=hφ (ε/A) (by positivity)
  refine ⟨s,hs,fun t ht hts=>?_⟩
  have hp: max 0 (φ t)≤ε/A:=max_le (by positivity) (h t ht hts)
  unfold foldedLocalModulus
  rw[max_eq_right (by positivity)]
  calc
    _ = A*max 0 (φ t):=by dsimp[A];ring
    _ ≤ A*(ε/A):=mul_le_mul_of_nonneg_left hp hA.le
    _ = ε:=by field_simp[hA.ne']

theorem actual_foldNormalized_ANC {d:ℕ}(μ:Measure (EVec d))[IsProbabilityMeasure μ]
    {c r₀:ℝ}(hc:1≤c)(φ:ℝ → ℝ)(hANC:supportedEuclideanANC μ c r₀ φ)(z:EVec d):
    supportedEuclideanANC (foldNormalizedLaw μ z) (2*c+3)
      (min (r₀/2) (1/(2*c+1))) (foldedLocalModulus d (2*c+1) (r₀/2) (fun t=>φ (t/2))):=by
  have hwide:=wideEuclideanANC_of_supported μ hc φ hANC
  -- The supported-to-wide step adjusts radius and affine width; use exactly
  -- that transformed modulus for exponential localization and folding.
  have hw:=actual_exponential_ANC μ z (by linarith:0≤2*c+1) (fun t=>φ (t/2)) hwide
  have htr:=wideEuclideanANC_translation (exponentialLocal μ z) z (2*c+1) (r₀/2) _ hw
  have hf:=actual_fold_ANC (translatedMeasure (exponentialLocal μ z) z) (by linarith:1≤2*c+1) _ htr
  intro x _
  simpa[foldNormalizedLaw,foldWeightedLaw,foldedLocalModulus,show 2*c+1+2=2*c+3 by ring] using
    (wideANC_smul _ (foldWeightedMass μ z)⁻¹ _ hf x)

end
end R545.Actual
