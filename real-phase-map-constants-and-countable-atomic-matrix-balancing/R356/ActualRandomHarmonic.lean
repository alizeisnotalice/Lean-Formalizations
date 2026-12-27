module

public import R356.ActualSphereNet
public import R248.ActualSphereGaussianProduct

/-! ## R356.ActualGaussianCoefficients -/

@[expose] public section
namespace R356.Actual
open R248.Actual MeasureTheory Set Filter Finset Metric ProbabilityTheory
open scoped Topology ENNReal RealInnerProductSpace InnerProductSpace
noncomputable section
set_option maxHeartbeats 2500000

lemma measurePreserving_density {X Y:Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {f:X→Y} {μ:Measure X} {ν:Measure Y} (h:MeasurePreserving f μ ν)
    {g:Y→ℝ≥0∞} (hg:Measurable g):
    MeasurePreserving f (μ.withDensity (g ∘ f)) (ν.withDensity g):=by
  refine ⟨h.measurable,?_⟩
  ext s hs
  rw [Measure.map_apply h.measurable hs,withDensity_apply _ (h.measurable hs),withDensity_apply _ hs,
    ←lintegral_indicator (h.measurable hs),←lintegral_indicator hs]
  rw [←h.lintegral_comp (hg.indicator hs)]
  apply lintegral_congr
  intro x
  by_cases hx:f x∈s <;> simp [hx]

def gaussCoeff (n:ℕ):Measure (Space n):=
  volume.withDensity (fun x=>ENNReal.ofReal (sphereGauss n x))

lemma gaussCoeff_density_nonneg (n:ℕ) (x:Space n):0 ≤ sphereGauss n x:=sphereGaussCoord_nonneg _ _
lemma gaussCoeff_density_measurable (n:ℕ):Measurable (sphereGauss n):=
  (sphereGaussCoord_measurable n).comp ((MeasurableEquiv.toLp 2 ((Fin n) → ℝ)).symm).measurable

lemma gaussCoeff_probability (n:ℕ):IsProbabilityMeasure (gaussCoeff n):=by
  refine ⟨?_⟩
  rw [gaussCoeff,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ←ofReal_integral_eq_lintegral_ofReal (sphereGauss_integrable n)
      (Eventually.of_forall (gaussCoeff_density_nonneg n)),sphereGauss_mass,ENNReal.ofReal_one]

lemma gaussCoeff_rotation (n:ℕ) (U:Space n≃ₗᵢ[ℝ]Space n):
    MeasurePreserving U (gaussCoeff n) (gaussCoeff n):=by
  have h:=measurePreserving_density (orthogonal_preserves_volume U)
    ((gaussCoeff_density_measurable n).ennreal_ofReal)
  have he:(fun x=>ENNReal.ofReal (sphereGauss n x)) ∘ U=(fun x=>ENNReal.ofReal (sphereGauss n x)):=by
    funext x;simp [Function.comp_apply,sphereGauss_eq_radial,U.norm_map]
  rw [he] at h
  exact h

lemma gaussCoeff_coord_product (n:ℕ):
    MeasurePreserving ((MeasurableEquiv.toLp 2 ((Fin n) → ℝ)).symm) (gaussCoeff n) (sphereNormalPi n):=by
  rw [←sphereGaussCoordProb_eq_pi]
  let E:=(MeasurableEquiv.toLp 2 ((Fin n) → ℝ)).symm
  have hM:MeasurePreserving E (volume:Measure (Space n)) (volume:Measure (R245.HeatSpace n)):=
    EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin n)
  have hD:Measurable (fun x:R245.HeatSpace n=>ENNReal.ofReal (sphereGaussCoord n x)):=(sphereGaussCoord_measurable n).ennreal_ofReal
  have H:=measurePreserving_density hM hD
  change MeasurePreserving E ((volume:Measure (Space n)).withDensity (fun x=>ENNReal.ofReal (sphereGaussCoord n (E x))))
    (sphereGaussCoordProb n)
  exact H

lemma normalPi_coordinate (n:ℕ) (i:Fin n):
    MeasurePreserving (fun x:R245.HeatSpace n=>x i) (sphereNormalPi n) sphereNormal:=by
  classical
  letI:IsProbabilityMeasure sphereNormal:=by unfold sphereNormal;infer_instance
  refine ⟨measurable_pi_apply i,?_⟩
  ext s hs
  rw [Measure.map_apply (measurable_pi_apply i) hs,sphereNormalPi]
  have hE:(fun x:R245.HeatSpace n=>x i) ⁻¹' s=Set.pi univ (Function.update (fun _=>univ) i s):=by
    ext x;constructor
    · intro hx j hj
      by_cases h:j=i
      · subst j;simpa using hx
      · simp [Function.update_of_ne h]
    · intro hx
      simpa using hx i (mem_univ _)
  rw [hE,Measure.pi_pi]
  rw [←Finset.mul_prod_erase _ _ (mem_univ i)]
  have he:∏ x∈univ.erase i,sphereNormal (Function.update (fun _=>univ) i s x)=1:=by
    apply prod_eq_one
    intro x hx
    rw [Function.update_of_ne (ne_of_mem_erase hx),measure_univ]
  rw [Function.update_self,he,mul_one]

lemma gaussCoeff_coordinate (n:ℕ) (i:Fin n):
    MeasurePreserving (fun x:Space n=>x i) (gaussCoeff n) sphereNormal:=
  (normalPi_coordinate n i).comp (gaussCoeff_coord_product n)

/-- Every actual unit projection of a genuine standard Euclidean Gaussian
has exactly the one-dimensional standard normal law. -/
theorem gaussCoeff_unit_projection {n:ℕ} (hn:0<n) (v:Space n) (hv:‖v‖=1):
    MeasurePreserving (fun x=>⟪v,x⟫_ℝ) (gaussCoeff n) sphereNormal:=by
  let i:Fin n:=⟨0,hn⟩
  let u:UnitSphere n:=⟨v,mem_sphere_zero_iff_norm.mpr hv⟩
  obtain ⟨U,hU⟩:=sphere_axis_to_point i u
  have he:(fun x:Space n=>⟪v,x⟫_ℝ)=(fun x:Space n=>x i) ∘ U.symm:=by
    funext x
    change ⟪v,x⟫_ℝ=(U.symm x) i
    calc
      _=⟪U (sphereAxis i),U (U.symm x)⟫_ℝ:=by rw [U.apply_symm_apply,show U (sphereAxis i)=v from hU]
      _=⟪sphereAxis i,U.symm x⟫_ℝ:=U.inner_map_map _ _
      _=_:=by rw [real_inner_comm,sphereAxis_inner]
  rw [he]
  exact (gaussCoeff_coordinate n i).comp (gaussCoeff_rotation n U.symm)

def gaussianAbsMean:ℝ:=∫ x:ℝ,|x| ∂sphereNormal

lemma gaussianAbsMean_pos:0<gaussianAbsMean:=by
  have hI:Integrable (fun x:ℝ=>|x|) sphereNormal:=by
    simpa [Real.norm_eq_abs] using (sphereNormal_integrable_pow 1).norm
  have hN:0≤gaussianAbsMean:=integral_nonneg (fun x=>abs_nonneg x)
  by_contra h
  have hZ:gaussianAbsMean=0:=le_antisymm (le_of_not_gt h) hN
  have hAE:∀ᵐ x:ℝ ∂sphereNormal,|x|=0:=
    (integral_eq_zero_iff_of_nonneg (fun x=>abs_nonneg x) hI).mp hZ
  have hSq: (∫ x:ℝ,x^2 ∂sphereNormal)=0:=by
    calc
      _=∫ x:ℝ,(0:ℝ) ∂sphereNormal:=integral_congr_ae (hAE.mono (fun x hx=>by rw [abs_eq_zero.mp hx,zero_pow (by norm_num:2≠0)]))
      _=0:=integral_zero _ _
  rw [sphereNormal_second] at hSq
  norm_num at hSq

lemma gaussian_projection_abs {n:ℕ} (hn:0<n) {v:Space n} (hv:‖v‖=1):
    (∫ x,|⟪v,x⟫_ℝ| ∂gaussCoeff n)=gaussianAbsMean:=by
  have h:=gaussCoeff_unit_projection hn v hv
  calc
    _=∫ y:ℝ,|y| ∂(Measure.map (fun x:Space n=>⟪v,x⟫_ℝ) (gaussCoeff n)):=
      (integral_map h.measurable.aemeasurable (f:=fun y:ℝ=>|y|) continuous_abs.aestronglyMeasurable).symm
    _=_:=by rw [h.map_eq,gaussianAbsMean]

lemma gaussian_projection_second {n:ℕ} (hn:0<n) {v:Space n} (hv:‖v‖=1):
    (∫ x,⟪v,x⟫_ℝ^2 ∂gaussCoeff n)=1:=by
  have h:=gaussCoeff_unit_projection hn v hv
  calc
    _=∫ y:ℝ,y^2 ∂(Measure.map (fun x:Space n=>⟪v,x⟫_ℝ) (gaussCoeff n)):=
      (integral_map h.measurable.aemeasurable (f:=fun y:ℝ=>y^2) ((continuous_id.pow 2).aestronglyMeasurable)).symm
    _=_:=by rw [h.map_eq,sphereNormal_second]

lemma gaussian_projection_mgf {n:ℕ} (hn:0<n) {v:Space n} (hv:‖v‖=1) (t:ℝ):
    (∫ x,Real.exp (t*⟪v,x⟫_ℝ) ∂gaussCoeff n)=Real.exp (t^2/2):=by
  have hP:=gaussCoeff_unit_projection hn v hv
  have hLaw : HasLaw (fun x : Space n=>⟪v,x⟫_ℝ) (gaussianReal 0 1) (gaussCoeff n) :=
    ⟨hP.measurable.aemeasurable, by simpa only [sphereNormal] using hP.map_eq⟩
  have h:=mgf_gaussianReal hLaw t
  simpa [mgf] using h

end
end R356.Actual

end

/-! ## R356.ActualRandomHarmonic -/

@[expose] public section
namespace R356.Actual
open R248.Actual MeasureTheory Set Filter Finset Metric
open scoped Topology ENNReal InnerProductSpace RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 2200000
local instance randSphereProb (d:ℕ) [Fact (0<d)]:IsProbabilityMeasure (sphereProb d):=sphereProb_probability Fact.out
local instance randGaussProb (n:ℕ):IsProbabilityMeasure (gaussCoeff n):=gaussCoeff_probability n

lemma gaussCoeff_norm_sq_integrable (n:ℕ):Integrable (fun x:Space n=>‖x‖^2) (gaussCoeff n):=by
  have h (i:Fin n):Integrable (fun x:Space n=>(x i)^2) (gaussCoeff n):=by
    exact (gaussCoeff_coordinate n i).integrable_comp (sphereNormal_integrable_pow 2).aestronglyMeasurable |>.mpr (sphereNormal_integrable_pow 2)
  have he (x:Space n):‖x‖^2=∑ i:Fin n,(x i)^2:=by
    rw [EuclideanSpace.norm_eq,Real.sq_sqrt (sum_nonneg (fun _ _=>sq_nonneg _))]
    simp [Real.norm_eq_abs,sq_abs]
  simp_rw [he]
  exact integrable_finsetSum _ (fun i _=>h i)

lemma gaussCoeff_norm_integrable (n:ℕ):Integrable (fun x:Space n=>‖x‖) (gaussCoeff n):=by
  letI:=gaussCoeff_probability n
  apply ((integrable_const (1:ℝ)).add (gaussCoeff_norm_sq_integrable n)).mono' continuous_norm.aestronglyMeasurable
  filter_upwards with x
  rw [Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)]
  change ‖x‖≤1+‖x‖^2
  nlinarith [sq_nonneg (‖x‖-1)]

def randomHarmonic {d k n:ℕ} [Fact (0<d)] (b:OrthonormalBasis (Fin n) ℝ (sphereHarmonicImage d k))
    (g:Space n) (x:Space d):ℝ:=
  ⟪polyVector (harmY b) x,g⟫_ℝ

lemma randomHarmonic_eq_sum {d k n:ℕ} [Fact (0<d)] (b:OrthonormalBasis (Fin n) ℝ (sphereHarmonicImage d k))
    (g:Space n) (x:Space d):
    randomHarmonic b g x=∑ i:Fin n,g i*harmY b i x:=by
  unfold randomHarmonic
  rw [PiLp.inner_apply]
  apply sum_congr rfl
  intro i _
  simp [polyVector_apply,real_inner_comm,mul_comm]

lemma randomHarmonic_harmonic {d k n:ℕ} [Fact (0<d)] (b:OrthonormalBasis (Fin n) ℝ (sphereHarmonicImage d k))
    (g:Space n):SphereHarmonic k (randomHarmonic b g):=by
  let c:ℝ:=(Real.sqrt (Fintype.card (Fin n):ℝ))⁻¹
  let v:=∑ i:Fin n,(g i*c) • b i
  have he:randomHarmonic b g=fun x=>harmEval d k x v:=by
    funext x
    rw [randomHarmonic_eq_sum]
    unfold v
    rw [map_sum]
    simp only [map_smul,smul_eq_mul,harmY,c]
    apply sum_congr rfl;intro i _;ring
  rw [he]
  exact harmEval_harmonic v

lemma randomHarmonic_cont_pair {d k n:ℕ} [Fact (0<d)] (b:OrthonormalBasis (Fin n) ℝ (sphereHarmonicImage d k)):
    Continuous (fun p:Space n×UnitSphere d=>randomHarmonic b p.1 p.2.1):=
  ((polyVector_continuous (fun i=>(harmY_harmonic b i).1.smooth.continuous)).comp
    (continuous_subtype_val.comp continuous_snd)).inner continuous_fst

lemma randomHarmonic_bound {d k n:ℕ} [Fact (0<d)] (hd:2≤d) (b:OrthonormalBasis (Fin n) ℝ (sphereHarmonicImage d k))
    (g:Space n) (u:UnitSphere d):
    |randomHarmonic b g u.1|≤‖g‖:=by
  unfold randomHarmonic
  calc
    _≤‖polyVector (harmY b) u.1‖*‖g‖:=abs_real_inner_le_norm _ _
    _=_:=by rw [actual_normalized_vector_norm hd b u,one_mul]

def randomL1 {d k n:ℕ} [Fact (0<d)] (b:OrthonormalBasis (Fin n) ℝ (sphereHarmonicImage d k))
    (g:Space n):ℝ:=∫ u:UnitSphere d,|randomHarmonic b g u.1| ∂sphereProb d

def randomL2sq {d k n:ℕ} [Fact (0<d)] (b:OrthonormalBasis (Fin n) ℝ (sphereHarmonicImage d k))
    (g:Space n):ℝ:=∫ u:UnitSphere d,(randomHarmonic b g u.1)^2 ∂sphereProb d

lemma randomL1_measurable {d k n:ℕ} [Fact (0<d)] (b:OrthonormalBasis (Fin n) ℝ (sphereHarmonicImage d k)):
    Measurable (randomL1 b):=((randomHarmonic_cont_pair b).abs.stronglyMeasurable.integral_prod_right').measurable

lemma randomL1_nonneg {d k n:ℕ} [Fact (0<d)] (b:OrthonormalBasis (Fin n) ℝ (sphereHarmonicImage d k))
    (g:Space n):0≤randomL1 b g:=integral_nonneg (fun _=>abs_nonneg _)

lemma randomL1_prod_integrable {d k n:ℕ} [Fact (0<d)] (hd:2≤d)
    (b:OrthonormalBasis (Fin n) ℝ (sphereHarmonicImage d k)):
    Integrable (fun p:Space n×UnitSphere d=>|randomHarmonic b p.1 p.2.1|) ((gaussCoeff n).prod (sphereProb d)):=by
  letI:=gaussCoeff_probability n
  letI : IsProbabilityMeasure (sphereProb d) := sphereProb_probability (d:=d) Fact.out
  letI : IsFiniteMeasure (sphereProb d) := ⟨by rw [sphereProb_univ (d:=d) Fact.out]; exact ENNReal.one_lt_top⟩
  letI : SigmaFinite (sphereProb d) := IsFiniteMeasure.toSigmaFinite _
  letI : SFinite (sphereProb d) := by infer_instance
  have hI:Integrable (fun p:Space n×UnitSphere d=>‖p.1‖*(1:ℝ)) ((gaussCoeff n).prod (sphereProb d)):=
    (gaussCoeff_norm_integrable n).mul_prod (integrable_const _)
  exact hI.mono' (randomHarmonic_cont_pair b).abs.aestronglyMeasurable (Eventually.of_forall (fun p=>by
    change ‖|randomHarmonic b p.1 p.2.1|‖≤‖p.1‖*1
    rw [Real.norm_eq_abs,abs_abs,mul_one]
    exact randomHarmonic_bound hd b _ _))

lemma randomL2_prod_integrable {d k n:ℕ} [Fact (0<d)] (hd:2≤d)
    (b:OrthonormalBasis (Fin n) ℝ (sphereHarmonicImage d k)):
    Integrable (fun p:Space n×UnitSphere d=>randomHarmonic b p.1 p.2.1^2) ((gaussCoeff n).prod (sphereProb d)):=by
  letI:=gaussCoeff_probability n
  letI : IsProbabilityMeasure (sphereProb d) := sphereProb_probability (d:=d) Fact.out
  letI : IsFiniteMeasure (sphereProb d) := ⟨by rw [sphereProb_univ (d:=d) Fact.out]; exact ENNReal.one_lt_top⟩
  letI : SigmaFinite (sphereProb d) := IsFiniteMeasure.toSigmaFinite _
  letI : SFinite (sphereProb d) := by infer_instance
  have hI:Integrable (fun p:Space n×UnitSphere d=>‖p.1‖^2*(1:ℝ)) ((gaussCoeff n).prod (sphereProb d)):=
    (gaussCoeff_norm_sq_integrable n).mul_prod (integrable_const _)
  exact hI.mono' ((randomHarmonic_cont_pair b).pow 2).aestronglyMeasurable (Eventually.of_forall (fun p=>by
    change ‖randomHarmonic b p.1 p.2.1^2‖≤‖p.1‖^2*1
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),mul_one,←sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (randomHarmonic_bound hd b _ _) _))

lemma randomL1_expectation {d k n:ℕ} [Fact (0<d)] (hd:2≤d)
    (b:OrthonormalBasis (Fin n) ℝ (sphereHarmonicImage d k)):
    (∫ g,randomL1 b g ∂gaussCoeff n)=gaussianAbsMean:=by
  letI:=gaussCoeff_probability n
  letI : IsProbabilityMeasure (sphereProb d) := sphereProb_probability (d:=d) Fact.out
  letI : IsFiniteMeasure (sphereProb d) := ⟨by rw [sphereProb_univ (d:=d) Fact.out]; exact ENNReal.one_lt_top⟩
  letI : SigmaFinite (sphereProb d) := IsFiniteMeasure.toSigmaFinite _
  letI : SFinite (sphereProb d) := by infer_instance
  have hn:0<n:=by simpa using harmBasis_card_pos hd b
  unfold randomL1
  rw [integral_integral_swap (μ:=gaussCoeff n) (ν:=sphereProb d) (f:=fun g:Space n=>fun u:UnitSphere d=>|randomHarmonic b g u.1|) (randomL1_prod_integrable hd b)]
  have he (u:UnitSphere d):(∫ g,|randomHarmonic b g u.1| ∂gaussCoeff n)=gaussianAbsMean:=
    gaussian_projection_abs hn (actual_normalized_vector_norm hd b u)
  simp_rw [he]
  simp [Measure.real, sphereProb_univ (d:=d) Fact.out]

lemma randomL2_expectation {d k n:ℕ} [Fact (0<d)] (hd:2≤d)
    (b:OrthonormalBasis (Fin n) ℝ (sphereHarmonicImage d k)):
    (∫ g,randomL2sq b g ∂gaussCoeff n)=1:=by
  letI:=gaussCoeff_probability n
  letI : IsProbabilityMeasure (sphereProb d) := sphereProb_probability (d:=d) Fact.out
  letI : IsFiniteMeasure (sphereProb d) := ⟨by rw [sphereProb_univ (d:=d) Fact.out]; exact ENNReal.one_lt_top⟩
  letI : SigmaFinite (sphereProb d) := IsFiniteMeasure.toSigmaFinite _
  letI : SFinite (sphereProb d) := by infer_instance
  have hn:0<n:=by simpa using harmBasis_card_pos hd b
  unfold randomL2sq
  rw [integral_integral_swap (μ:=gaussCoeff n) (ν:=sphereProb d) (f:=fun g:Space n=>fun u:UnitSphere d=>(randomHarmonic b g u.1)^2) (randomL2_prod_integrable hd b)]
  have he (u:UnitSphere d):(∫ g,(randomHarmonic b g u.1)^2 ∂gaussCoeff n)=1:=
    gaussian_projection_second hn (actual_normalized_vector_norm hd b u)
  simp_rw [he]
  simp [Measure.real,sphereProb_univ (d:=d) Fact.out]

end
end R356.Actual

end
