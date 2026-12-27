module

public import R356.ActualSphereNet
public import R248.ActualSphereGaussianProduct
public import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution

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

lemma gaussCoeff_density_nonneg (n:ℕ) (x:Space n):0≤ sphereGauss n x:=sphereGaussCoord_nonneg _ _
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
  have hP := gaussCoeff_unit_projection hn v hv
  have hLaw : HasLaw (fun x : Space n => ⟪v,x⟫_ℝ) (gaussianReal 0 1) (gaussCoeff n) :=
    ⟨hP.measurable.aemeasurable,hP.map_eq⟩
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

/-! ## R356.ActualGaussianTail -/

@[expose] public section
namespace R356.Actual
open R248.Actual MeasureTheory Set Filter Finset Metric ProbabilityTheory
open scoped Topology ENNReal InnerProductSpace RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 2100000

lemma gaussian_projection_positive_tail {n:ℕ} (hn:0<n) {v:Space n} (hv:‖v‖=1)
    {s:ℝ} (hs:0<s):
    (gaussCoeff n).real {g:Space n|s<⟪v,g⟫_ℝ}≤Real.exp (-(s^2)/2):=by
  letI:=gaussCoeff_probability n
  let f:=fun g:Space n=>Real.exp (-s^2)*Real.exp (s*⟪v,g⟫_ℝ)
  have hMap:=gaussCoeff_unit_projection hn v hv
  have hC : Continuous (fun x:ℝ=>Real.exp (s*x)):=Real.continuous_exp.comp (continuous_const.mul continuous_id)
  have hI0:Integrable (fun g:Space n=>Real.exp (s*⟪v,g⟫_ℝ)) (gaussCoeff n):=
    (hMap.integrable_comp (hC.aestronglyMeasurable)).mpr
      (by unfold sphereNormal;exact integrable_exp_mul_gaussianReal s)
  have hI:Integrable f (gaussCoeff n):=hI0.const_mul _
  have hN:∀ g,0≤f g:=fun _=>by unfold f;positivity
  have hB:∀ g∈{g:Space n|s<⟪v,g⟫_ℝ},1≤f g:=by
    intro g hg
    unfold f
    rw [←Real.exp_add,←Real.exp_zero,Real.exp_le_exp]
    have h:s<⟪v,g⟫_ℝ:=hg
    nlinarith [mul_pos hs (sub_pos.mpr h)]
  have H:=hI.measure_le_integral (Eventually.of_forall hN) hB
  have hE:(∫ g,f g ∂gaussCoeff n)=Real.exp (-(s^2)/2):=by
    unfold f
    rw [integral_const_mul,gaussian_projection_mgf hn hv,←Real.exp_add]
    congr 1;ring
  rw [hE] at H
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top H).trans_eq (ENNReal.toReal_ofReal (Real.exp_pos _).le)

theorem gaussian_projection_abs_tail {n:ℕ} (hn:0<n) {v:Space n} (hv:‖v‖=1)
    {s:ℝ} (hs:0<s):
    (gaussCoeff n).real {g:Space n|s < |⟪v,g⟫_ℝ|}≤2*Real.exp (-(s^2)/2):=by
  letI:=gaussCoeff_probability n
  have hE:{g:Space n|s < |⟪v,g⟫_ℝ|}={g|s<⟪v,g⟫_ℝ} ∪ {g|s<⟪-v,g⟫_ℝ}:=by
    ext g
    simp only [mem_setOf_eq,mem_union,inner_neg_left]
    by_cases h0:0≤⟪v,g⟫_ℝ
    · rw [abs_of_nonneg h0]
      constructor
      · exact Or.inl
      · intro h;rcases h with h|h <;> linarith
    · rw [abs_of_neg (lt_of_not_ge h0)]
      constructor
      · exact Or.inr
      · intro h;rcases h with h|h <;> linarith
  rw [hE]
  have hP:=gaussian_projection_positive_tail hn hv hs
  have hN:=gaussian_projection_positive_tail hn (v:=-v) (by simp [hv]) hs
  exact (measureReal_union_le _ _).trans (by linarith)

end
end R356.Actual

end

/-! ## R356.ActualScalarUpper -/

@[expose] public section
namespace R356.Actual
open R248.Actual MeasureTheory Set Filter Finset Metric
open scoped Topology RealInnerProductSpace InnerProductSpace ENNReal
noncomputable section
set_option maxHeartbeats 6000000

def sphereSup {d:ℕ} (P:Space d→ℝ):ℝ:=
  sSup (range (fun u:UnitSphere d=>|P u.1|))

lemma sphereSup_spec {d:ℕ} (hd:0<d) {P:Space d→ℝ} (hP:Continuous P):
    (∀ u:UnitSphere d,|P u.1|≤ sphereSup P)∧∃ u:UnitSphere d,|P u.1|=sphereSup P:=by
  letI:CompactSpace (UnitSphere d):=isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  let v:UnitSphere d:=⟨sphereAxis ⟨0,hd⟩,mem_sphere_zero_iff_norm.mpr (sphereAxis_norm _)⟩
  have hC:Continuous (fun u:UnitSphere d=>|P u.1|):=(hP.comp continuous_subtype_val).abs
  obtain ⟨u,hu,hMax⟩:=(isCompact_univ : IsCompact (univ:Set (UnitSphere d))).exists_isMaxOn ⟨v,mem_univ _⟩ hC.continuousOn
  have hBound:∀ t:UnitSphere d,|P t.1|≤|P u.1|:=fun t=>hMax (mem_univ t)
  have hE:sphereSup P=|P u.1|:=by
    apply IsGreatest.csSup_eq
    refine ⟨⟨u,rfl⟩,?_⟩
    intro z hz
    obtain ⟨t,ht⟩:=hz
    rw [←ht]
    exact hBound t
  exact ⟨fun t=>hE ▸ hBound t,⟨u,hE.symm⟩⟩

lemma sphereSup_nonneg {d:ℕ} (hd:0<d) {P:Space d→ℝ} (hP:Continuous P):
    0≤ sphereSup P:=by
  obtain ⟨u,hu⟩:=(sphereSup_spec hd hP).2
  rw [←hu]
  positivity

lemma sphereSup_scale {d:ℕ} (hd:0<d) {P:Space d→ℝ} (hP:Continuous P) (a:ℝ):
    sphereSup (fun x=>a*P x)=|a| * sphereSup P:=by
  obtain ⟨u,hu⟩:=(sphereSup_spec hd hP).2
  have hMul:Continuous (fun x=>a*P x):=continuous_const.mul hP
  have H:=sphereSup_spec hd hMul
  apply le_antisymm
  · obtain ⟨v,hv⟩:=H.2
    rw [←hv,abs_mul]
    exact mul_le_mul_of_nonneg_left ((sphereSup_spec hd hP).1 v) (abs_nonneg _)
  · rw [←hu,←abs_mul]
    exact H.1 u

lemma probability_sphere_integrable {d:ℕ} (hd:0<d) {f:UnitSphere d→ℝ} (hf:Continuous f):
    Integrable f (sphereProb d):=sphereProb_integrable_cont hd hf

lemma sphere_l1_sq_le_l2 {d:ℕ} (hd:0<d) {f:UnitSphere d→ℝ} (hf:Continuous f):
    (∫ u,|f u| ∂sphereProb d)^2≤∫ u,(f u)^2 ∂sphereProb d:=by
  letI:=sphereProb_probability hd
  let m:=∫ u,|f u| ∂sphereProb d
  have hI:=probability_sphere_integrable hd hf.abs
  have hI2:=probability_sphere_integrable hd (hf.pow 2)
  have h:=integral_nonneg (μ:=sphereProb d) (fun u:UnitSphere d=>sq_nonneg (|f u|-m))
  have hE:(fun u:UnitSphere d=>(|f u|-m)^2)=fun u=>f u^2-2*m*|f u|+m^2:=by
    funext u
    nlinarith [sq_abs (f u)]
  rw [hE] at h
  let f2:=fun u:UnitSphere d=>f u^2
  let f1:=fun u:UnitSphere d=>2*m*|f u|
  have h2 : Integrable f2 (sphereProb d) := hI2
  have h1 : Integrable f1 (sphereProb d) := hI.const_mul (2*m)
  have hc : Integrable (fun _ : UnitSphere d => m^2) (sphereProb d) := integrable_const _
  change 0≤∫ u,((f2-f1)+(fun _ : UnitSphere d => m^2)) u ∂sphereProb d at h
  rw [integral_add' (h2.sub h1) hc, integral_sub' h2 h1] at h
  change 0 ≤ (∫ u, f u^2 ∂sphereProb d) - (∫ u,2*m*|f u| ∂sphereProb d) +
      (∫ _ : UnitSphere d,m^2 ∂sphereProb d) at h
  rw [integral_const_mul,integral_const,
    Measure.real,sphereProb_univ hd,ENNReal.toReal_one,one_smul] at h
  change m^2≤_
  linarith

theorem scalar_class_l1_upper {d k:ℕ} (hd:2≤d) (hk:0<k) {P:Space d→ℝ} (hP:SphereHarmonic k P):
    ∫ u:UnitSphere d,|P u.1| ∂sphereProb d≤
      (Real.sqrt 2*polynomialGradConst k)*sphereSup P/Real.sqrt (d:ℝ):=by
  have hd0:0<d:=by omega
  let A:=sphereSup P
  have hA:0≤A:=sphereSup_nonneg hd0 hP.1.smooth.continuous
  have hB:= (sphereSup_spec hd0 hP.1.smooth.continuous).1
  have hG (u:UnitSphere d):‖sphereTangentGradient P u‖^2≤(polynomialGradConst k*A)^2:=by
    rw [←real_inner_self_eq_norm_sq,sphereTangentGradient_pair hP hP,real_inner_self_eq_norm_sq]
    have h:=harmonic_gradient_bound hk hP.1 hA hB (x:=u.1) (by rw [sphere_unit_norm])
    have hSq:=pow_le_pow_left₀ (norm_nonneg _) h 2
    nlinarith [mul_nonneg (sq_nonneg (k:ℝ)) (sq_nonneg (P u.1))]
  have hEnergy:=sphereHarmonic_tangent_energy hd hP hP
  simp only [real_inner_self_eq_norm_sq,←pow_two] at hEnergy
  rw [sphereSurface_integral_eq hd0,sphereSurface_integral_eq hd0] at hEnergy
  have hArea:0<R248.Actual.sphereArea d:=R248.Actual.sphereArea_pos hd0
  have hEg:(∫ u:UnitSphere d,‖sphereTangentGradient P u‖^2 ∂sphereProb d)=
      (k:ℝ)*((k:ℝ)+(d:ℝ)-2)*(∫ u:UnitSphere d,(P u.1)^2 ∂sphereProb d):=by
    apply (mul_left_cancel₀ hArea.ne')
    calc _=_:=hEnergy
      _=_:=by ring
  have hCont:Continuous (fun u:UnitSphere d=>‖sphereTangentGradient P u‖^2):=by
    unfold sphereTangentGradient
    have hG:Continuous (fun u:UnitSphere d=>sphereGradient P u.1):= (sphereHarmonic_gradient_cont hP).comp continuous_subtype_val
    have hu : Continuous (fun u : UnitSphere d => (u.val : Space d)) :=
      continuous_subtype_val
    have hInner : Continuous (fun u : UnitSphere d => ⟪sphereGradient P u.val,u.val⟫_ℝ) :=
      Continuous.inner (𝕜 := ℝ) hG hu
    have hProd : Continuous (fun u : UnitSphere d => ⟪sphereGradient P u.val,u.val⟫_ℝ • u.val) :=
      continuous_smul.comp (hInner.prodMk hu)
    have hDiff : Continuous (fun u : UnitSphere d =>
        sphereGradient P u.val - ⟪sphereGradient P u.val,u.val⟫_ℝ • u.val) := hG.sub hProd
    exact hDiff.norm.pow 2
  letI:=sphereProb_probability hd0
  have hI:=probability_sphere_integrable hd0 hCont
  have hInt:(∫ u:UnitSphere d,‖sphereTangentGradient P u‖^2 ∂sphereProb d)≤(polynomialGradConst k*A)^2:=by
    have H:=integral_mono hI (integrable_const _) hG
    simpa [Measure.real,sphereProb_univ hd0] using H
  rw [hEg] at hInt
  let L:=∫ u:UnitSphere d,|P u.1| ∂sphereProb d
  have hLSq:L^2≤∫ u:UnitSphere d,(P u.1)^2 ∂sphereProb d:=
    sphere_l1_sq_le_l2 hd0 (hP.1.smooth.continuous.comp continuous_subtype_val)
  have hkR:1≤(k:ℝ):=by exact_mod_cast hk
  have hdR:2≤(d:ℝ):=by exact_mod_cast hd
  have hK: (d:ℝ)/2≤(k:ℝ)*((k:ℝ)+(d:ℝ)-2):=by nlinarith [mul_nonneg (sub_nonneg.mpr hkR) (show 0≤ (k:ℝ)+(d:ℝ)-2 by linarith)]
  have hL:(d:ℝ)/2*L^2≤(polynomialGradConst k*A)^2:=calc
    _≤(k:ℝ)*((k:ℝ)+(d:ℝ)-2)*L^2:=mul_le_mul_of_nonneg_right hK (sq_nonneg _)
    _≤_ :=(mul_le_mul_of_nonneg_left hLSq (by linarith)).trans hInt
  have hR:0<Real.sqrt (d:ℝ):=Real.sqrt_pos.mpr (by positivity)
  have h0:0≤L:=integral_nonneg fun _=>abs_nonneg _
  apply (le_div_iff₀ hR).mpr
  apply (sq_le_sq₀ (mul_nonneg h0 hR.le) (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (polynomialGradConst_pos k).le) hA)).mp
  rw [mul_pow,Real.sq_sqrt (show 0≤(d:ℝ) by positivity),mul_pow,mul_pow,Real.sq_sqrt (by norm_num:0≤(2:ℝ))]
  nlinarith

end
end R356.Actual

end

/-! ## R356.ActualGaussianGoodEvent -/

@[expose] public section
namespace R356.Actual
open R248.Actual MeasureTheory Set Filter Finset Metric
open scoped Topology ENNReal InnerProductSpace RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 2200000

def goodGaussian {d k n:ℕ} [Fact (0 < d)] (b:OrthonormalBasis (Fin n) ℝ (sphereHarmonicImage d k)):Set (Space n):=
  {g|gaussianAbsMean/2 ≤ randomL1 b g}

lemma goodGaussian_measurable {d k n:ℕ} [Fact (0 < d)] (b:OrthonormalBasis (Fin n) ℝ (sphereHarmonicImage d k)):
    MeasurableSet (goodGaussian b):=measurableSet_le measurable_const (randomL1_measurable b)

lemma goodGaussian_lower {d k n:ℕ} [Fact (0 < d)] (hd:2 ≤ d)
    (b:OrthonormalBasis (Fin n) ℝ (sphereHarmonicImage d k)):
    gaussianAbsMean^2/16≤(gaussCoeff n).real (goodGaussian b):=by
  letI:=gaussCoeff_probability n
  letI : IsProbabilityMeasure (sphereProb d) := sphereProb_probability (d:=d) Fact.out
  letI : IsFiniteMeasure (sphereProb d) := ⟨by rw [sphereProb_univ (d:=d) Fact.out];exact ENNReal.one_lt_top⟩
  letI : SigmaFinite (sphereProb d) := IsFiniteMeasure.toSigmaFinite _
  letI : SFinite (sphereProb d) := by infer_instance
  let X:=randomL1 b
  let m:=gaussianAbsMean
  let B:=4/m
  have hm:0 < m :=gaussianAbsMean_pos
  have hB:0 < B :=by unfold B;positivity
  have hXn (g:Space n):0 ≤ X g:=randomL1_nonneg b g
  have hI:Integrable X (gaussCoeff n):=(randomL1_prod_integrable hd b).integral_prod_left
  have hEY:Integrable (randomL2sq b) (gaussCoeff n):=(randomL2_prod_integrable hd b).integral_prod_left
  have hSq (g:Space n):X g^2 ≤ randomL2sq b g:=sphere_l1_sq_le_l2 Fact.out
    ((randomHarmonic_harmonic b g).1.smooth.continuous.comp continuous_subtype_val)
  have hX2:Integrable (fun g=> X g^2) (gaussCoeff n):=
    hEY.mono' ((randomL1_measurable b).pow_const 2).aestronglyMeasurable
      (Eventually.of_forall (fun g=> by rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)];exact hSq g))
  have hEX2:(∫ g,X g^2 ∂gaussCoeff n) ≤ 1:=
    (integral_mono hX2 hEY hSq).trans_eq (randomL2_expectation hd b)
  let S:=goodGaussian b
  have hPoint (g:Space n):X g ≤ m/2+B*S.indicator (fun _=> 1) g+X g^2/B:=by
    by_cases hS:g∈S
    · rw [indicator_of_mem hS,mul_one]
      have h:=sq_nonneg (X g-B/2)
      have h':0 ≤ X g^2-B*X g+B^2:=by nlinarith [sq_nonneg B]
      have h'' : X g-B ≤ X g^2/B:=(le_div_iff₀ hB).mpr (by nlinarith)
      linarith
    · rw [indicator_of_notMem hS,mul_zero,add_zero]
      have hn:X g < m/2:=lt_of_not_ge hS
      exact hn.le.trans (le_add_of_nonneg_right (by positivity))
  let J0:=fun _:Space n=>m/2
  let J1:=fun g:Space n=>B*S.indicator (fun _=>1) g
  let J2:=fun g:Space n=>X g^2/B
  have hJ0:Integrable J0 (gaussCoeff n):=integrable_const _
  have hJ1:Integrable J1 (gaussCoeff n):=((integrable_const (1:ℝ)).indicator (goodGaussian_measurable b)).const_mul B
  have hJ2:Integrable J2 (gaussCoeff n):=hX2.div_const B
  have H:=integral_mono hI ((hJ0.add hJ1).add hJ2) (show ∀ g,X g≤(J0+J1+J2) g from hPoint)
  change (∫ x,X x ∂gaussCoeff n)≤∫ x,(J0+J1) x+J2 x ∂gaussCoeff n at H
  rw [integral_add (hJ0.add hJ1) hJ2] at H
  change (∫ x,X x ∂gaussCoeff n)≤(∫ x,J0 x+J1 x ∂gaussCoeff n)+(∫ x,J2 x ∂gaussCoeff n) at H
  rw [integral_add hJ0 hJ1] at H
  unfold J0 J1 J2 at H
  rw [integral_const,integral_const_mul,integral_indicator (goodGaussian_measurable b),setIntegral_const] at H
  have hDiv:(∫ x,X x^2/B ∂gaussCoeff n)=(∫ x,X x^2 ∂gaussCoeff n)/B:=by
    simp_rw [div_eq_mul_inv,integral_mul_const]
  rw [hDiv] at H
  have hMean:(∫ g,X g ∂gaussCoeff n)=m:=randomL1_expectation hd b
  rw [hMean] at H
  simp only [Measure.real,measure_univ,ENNReal.toReal_one,one_smul,smul_eq_mul,mul_one,one_mul] at H
  have H':m ≤ m/2+B*(gaussCoeff n).real S+1/B:=H.trans (by
    apply add_le_add_right
    exact div_le_div_of_nonneg_right hEX2 hB.le)
  have hInv:1/B=m/4:=by unfold B;field_simp [hm.ne']
  rw [hInv] at H'
  have hL:m/4 ≤ B*(gaussCoeff n).real S:=by linarith
  -- finish using B=4/m
  have hEq:m^2/16*B=m/4:=by unfold B;field_simp [hm.ne'];ring
  apply (mul_le_mul_iff_of_pos_right hB).mp
  rw [hEq]
  simpa [mul_comm] using hL

end
end R356.Actual

end

/-! ## R356.ActualZonal -/

@[expose] public section
namespace R356.Actual
open R248.Actual MeasureTheory Set Filter Finset Metric
open scoped Topology RealInnerProductSpace InnerProductSpace ENNReal
noncomputable section
set_option maxHeartbeats 1900000

lemma harmonic_unit_lipschitz {d k:ℕ} (hk:0<k) {P:Space d→ℝ} (hP:SphereHom k P)
    {A:ℝ} (hA:0≤A) (hB:∀ u:UnitSphere d,|P u.1|≤A) {x y:Space d} (hx:‖x‖≤1) (hy:‖y‖≤1):
    |P y-P x|≤polynomialGradConst k*A*‖y-x‖:=by
  have hGrad (z:Space d) (hz:z∈closedBall (0:Space d) 1):
      ‖fderiv ℝ P z‖≤polynomialGradConst k*A:=by
    apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (polynomialGradConst_pos k).le hA)
    intro v
    rw [sphere_fderiv_inner,Real.norm_eq_abs]
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
      (harmonic_gradient_bound hk hP hA hB (by simpa [mem_closedBall,dist_zero_right] using hz)) (norm_nonneg _))
  have h:=Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜:=ℝ)
    (fun z _=>hP.smooth.differentiable (by simp) z) hGrad (convex_closedBall (0:Space d) 1)
    (by simpa [mem_closedBall,dist_zero_right] using hx) (by simpa [mem_closedBall,dist_zero_right] using hy)
  exact h

def zonalPoly {d k:ℕ} [Fact (0<d)] {ι:Type*} [Fintype ι]
    (b:OrthonormalBasis ι ℝ (sphereHarmonicImage d k)) (u:UnitSphere d) (x:Space d):ℝ:=
  ⟪polyVector (harmY b) u.1,polyVector (harmY b) x⟫_ℝ

lemma zonalPoly_eq_sum {d k:ℕ} [Fact (0<d)] {ι:Type*} [Fintype ι]
    (b:OrthonormalBasis ι ℝ (sphereHarmonicImage d k)) (u:UnitSphere d) (x:Space d):
    zonalPoly b u x=∑ i,harmY b i u.1*harmY b i x:=by
  unfold zonalPoly
  rw [PiLp.inner_apply]
  apply sum_congr rfl
  intro i _
  simp [polyVector_apply,real_inner_comm] ; ring

lemma zonalPoly_harmonic {d k:ℕ} [Fact (0<d)] {ι:Type*} [Fintype ι]
    (b:OrthonormalBasis ι ℝ (sphereHarmonicImage d k)) (u:UnitSphere d):
    SphereHarmonic k (zonalPoly b u):=by
  let c:= (Real.sqrt (Fintype.card ι:ℝ))⁻¹
  let g:=∑ i:ι,(harmY b i u.1*c) • b i
  have he:zonalPoly b u=fun x=>harmEval d k x g:=by
    funext x
    rw [zonalPoly_eq_sum]
    unfold g
    rw [map_sum]
    simp only [map_smul,smul_eq_mul,harmY,c]
    apply sum_congr rfl;intro i _;ring
  rw [he]
  exact harmEval_harmonic g

lemma zonalPoly_self {d k:ℕ} [Fact (0<d)] (hd:2≤d) {ι:Type*} [Fintype ι]
    (b:OrthonormalBasis ι ℝ (sphereHarmonicImage d k)) (u:UnitSphere d):
    zonalPoly b u u.1=1:=by
  rw [zonalPoly,real_inner_self_eq_norm_sq,actual_normalized_vector_norm hd b u,one_pow]

lemma zonalPoly_abs_le_one {d k:ℕ} [Fact (0<d)] (hd:2≤d) {ι:Type*} [Fintype ι]
    (b:OrthonormalBasis ι ℝ (sphereHarmonicImage d k)) (u v:UnitSphere d):
    |zonalPoly b u v.1|≤1:=by
  unfold zonalPoly
  calc
    _≤‖polyVector (harmY b) u.1‖*‖polyVector (harmY b) v.1‖:=abs_real_inner_le_norm _ _
    _=1:=by rw [actual_normalized_vector_norm hd b u,actual_normalized_vector_norm hd b v,one_mul]

def strongRadius (k:ℕ):ℝ:=max 3 (4*polynomialGradConst k)
lemma strongRadius_ge_three (k:ℕ):(3:ℝ)≤ strongRadius k:=le_max_left _ _
lemma strongRadius_pos (k:ℕ):0<strongRadius k:=(by norm_num : (0:ℝ)<3).trans_le (strongRadius_ge_three k)

lemma direction_chord_bound {d:ℕ} {r:ℝ} (hr:1<r) (u:UnitSphere d) {y:Space d} (hy:‖y‖≤1):
    ∃ v:UnitSphere d, r • u.1-y=‖r • u.1-y‖ • v.1 ∧ ‖v.1-u.1‖≤2/r:=by
  let z:=r • u.1-y
  have hR:0<r:=zero_lt_one.trans hr
  have hzpos:0<‖z‖:=by
    have h:=norm_add_le z y
    have he:z+y=r • u.1:=by unfold z;abel
    rw [he,norm_smul,Real.norm_eq_abs,abs_of_pos hR,sphere_unit_norm,mul_one] at h
    linarith
  let v:UnitSphere d:=⟨‖z‖⁻¹ • z,mem_sphere_zero_iff_norm.mpr (by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hzpos),inv_mul_cancel₀ hzpos.ne'])⟩
  have hz:z=‖z‖ • v.1:=by
    conv_rhs=> dsimp [v]
    rw [smul_smul,mul_inv_cancel₀ hzpos.ne',one_smul]
  refine ⟨v,hz,?_⟩
  have hv:‖v.1‖=1:=sphere_unit_norm v
  have he:r • (v.1-u.1)=(r-‖z‖) • v.1-y:=by
    rw [smul_sub,sub_smul,←hz]
    unfold z
    abel
  have hDiff:|r-‖z‖|≤‖y‖:=by
    have H:=abs_norm_sub_norm_le (r • u.1) z
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hR,sphere_unit_norm,mul_one] at H
    have he:r • u.1-z=y:=by unfold z;abel
    rwa [he] at H
  have hD:‖r • (v.1-u.1)‖≤2:=calc
    _=‖(r-‖z‖) • v.1-y‖:=by rw [he]
    _≤‖(r-‖z‖) • v.1‖+‖y‖:=norm_sub_le _ _
    _≤2:=by rw [norm_smul,Real.norm_eq_abs,hv,mul_one];linarith
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos hR] at hD
  exact (le_div_iff₀ hR).mpr (by linarith)

theorem zonal_positive_ball {d k:ℕ} [Fact (0<d)] (hd:2≤d) (hk:0<k)
    {ι:Type*} [Fintype ι] (b:OrthonormalBasis ι ℝ (sphereHarmonicImage d k))
    {r:ℝ} (hr:strongRadius k≤r) (u:UnitSphere d) {y:Space d} (hy:‖y‖≤1):
    ∃ v:UnitSphere d,r • u.1-y=‖r • u.1-y‖ • v.1 ∧ 1/2≤zonalPoly b u v.1:=by
  have hR:1<r:=(by norm_num : (1:ℝ)<3).trans_le ((strongRadius_ge_three k).trans hr)
  obtain ⟨v,he,hDist⟩:=direction_chord_bound hR u hy
  refine ⟨v,he,?_⟩
  have hL:=harmonic_unit_lipschitz hk (zonalPoly_harmonic b u).1 (by norm_num)
    (zonalPoly_abs_le_one hd b u) (by rw [sphere_unit_norm]) (by rw [sphere_unit_norm]) (x:=u.1) (y:=v.1)
  rw [zonalPoly_self hd b u,mul_one] at hL
  have hG:4*polynomialGradConst k≤r:=(le_max_right _ _).trans hr
  have hG2:polynomialGradConst k*(2/r)≤1/2:=by
    rw [←mul_div_assoc,div_le_iff₀ (zero_lt_one.trans hR)]
    linarith
  have H:|zonalPoly b u v.1-1|≤1/2:=hL.trans
    ((mul_le_mul_of_nonneg_left hDist (polynomialGradConst_pos k).le).trans hG2)
  have h:=abs_le.mp H
  linarith

end
end R356.Actual

end

/-! ## R356.ActualScalarLower -/

@[expose] public section
namespace R356.Actual
open R248.Actual MeasureTheory Set Filter Finset Metric
open scoped Topology ENNReal InnerProductSpace RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 2400000

def badGaussian {d k n:ℕ} [Fact (0 < d)] (b:OrthonormalBasis (Fin n) ℝ (sphereHarmonicImage d k))
    (A:Finset (UnitSphere d)) (s:ℝ):Set (Space n):=
  ⋃ u∈A,{g|s < |randomHarmonic b g u.1|}

lemma badGaussian_measure {d k n:ℕ} [Fact (0 < d)] (hd:2 ≤ d)
    (b:OrthonormalBasis (Fin n) ℝ (sphereHarmonicImage d k))
    (A:Finset (UnitSphere d)) {s:ℝ} (hs:0 < s):
    (gaussCoeff n).real (badGaussian b A s) ≤ 2*(A.card:ℝ)*Real.exp (-s^2/2):=by
  letI:=gaussCoeff_probability n
  have hn:0 < n:=by simpa using harmBasis_card_pos hd b
  unfold badGaussian
  calc
    _≤∑ u∈A,(gaussCoeff n).real {g|s < |randomHarmonic b g u.1|}:=measureReal_biUnion_finset_le _ _
    _≤∑ u∈A,2*Real.exp (-(s^2)/2):=sum_le_sum (fun u _=>
      gaussian_projection_abs_tail hn (actual_normalized_vector_norm hd b u) hs)
    _=_:=by simp;ring

lemma sup_le_net {d k n:ℕ} [Fact (0 < d)] (hk:0 < k)
    (b:OrthonormalBasis (Fin n) ℝ (sphereHarmonicImage d k))
    {A:Finset (UnitSphere d)}
    (hA:∀ u:UnitSphere d,∃ v∈A,dist u.1 v.1 < 1/(2*polynomialGradConst k))
    {g:Space n} {s:ℝ} (hg:g∉badGaussian b A s):
    sphereSup (randomHarmonic b g) ≤ 2*s:=by
  let P:=randomHarmonic b g
  have hP:=randomHarmonic_harmonic b g
  let U:=sphereSup P
  have hU:0 ≤ U:=sphereSup_nonneg Fact.out hP.1.smooth.continuous
  have hB:∀ u:UnitSphere d,|P u.1| ≤ U:=(sphereSup_spec Fact.out hP.1.smooth.continuous).1
  obtain ⟨u,hu⟩:=(sphereSup_spec Fact.out hP.1.smooth.continuous).2
  obtain ⟨v,hv,hDist⟩:=hA u
  have hvB:|P v.1| ≤ s:=by
    by_contra! h
    exact hg (mem_iUnion.mpr ⟨v,mem_iUnion.mpr ⟨hv,h⟩⟩)
  have hLap:=harmonic_unit_lipschitz hk hP.1 hU hB
    (x:=v.1) (y:=u.1) (by rw [sphere_unit_norm]) (by rw [sphere_unit_norm])
  have hD:‖u.1-v.1‖ ≤ 1/(2*polynomialGradConst k):=by rw [dist_eq_norm] at hDist; exact hDist.le
  have hL:|P u.1-P v.1| ≤ U/2:=hLap.trans (calc
    _ ≤ polynomialGradConst k*U*(1/(2*polynomialGradConst k)):=
      mul_le_mul_of_nonneg_left hD (mul_nonneg (polynomialGradConst_pos k).le hU)
    _=_:=by field_simp [(polynomialGradConst_pos k).ne'] <;> ring)
  have hT:|P u.1| ≤ |P u.1-P v.1|+|P v.1|:=by
    calc
      |P u.1| = |(P u.1-P v.1)+P v.1| := by rw [sub_add_cancel]
      _ ≤ |P u.1-P v.1|+|P v.1| := abs_add_le _ _
  change U ≤ 2*s
  change |P u.1|=U at hu
  linarith

lemma gaussian_net_constant (L m:ℝ) (hL:1 < L) (hm:0 < m):
    ∃ C:ℝ,0 < C ∧ ∀ d:ℕ,0 < d→2*L^d*Real.exp (-(C*Real.sqrt (d:ℝ))^2/2) < m^2/16:=by
  let Q:=1+64/m^2
  have hQ:1 < Q:=lt_add_of_pos_right _ (by positivity)
  let C:=Real.sqrt (2*(Real.log L+Real.log Q))
  have hlogs:0 < Real.log L+Real.log Q:=add_pos (Real.log_pos hL) (Real.log_pos hQ)
  have hC:0 < C :=Real.sqrt_pos.mpr (by positivity)
  refine ⟨C,hC,?_⟩
  intro d hd
  have hdR:1≤(d:ℝ):=by exact_mod_cast hd
  have hLpow:L^d=Real.exp ((d:ℝ)*Real.log L):=by
    rw [Real.exp_nat_mul,Real.exp_log (by linarith)]
  have hCsq:C^2=2*(Real.log L+Real.log Q):=Real.sq_sqrt (by positivity)
  rw [hLpow,mul_assoc,←Real.exp_add,mul_pow,hCsq,Real.sq_sqrt (by positivity)]
  have hE:(d:ℝ)*Real.log L+ -(2*(Real.log L+Real.log Q)*(d:ℝ))/2=-(d:ℝ)*Real.log Q:=by ring
  rw [hE]
  have hE2:Real.exp (-(d:ℝ)*Real.log Q) ≤ 1/Q:=by
    have hE:Real.exp (-Real.log Q)=1/Q:=by rw [Real.exp_neg,Real.exp_log (show 0<Q by linarith),one_div]
    rw [←hE]
    apply Real.exp_le_exp.mpr
    nlinarith [mul_nonneg (sub_nonneg.mpr hdR) (Real.log_pos hQ).le]
  apply (mul_le_mul_of_nonneg_left hE2 (by norm_num:0≤(2:ℝ))).trans_lt
  have hQ0:0 < Q:=by linarith
  rw [show 2*(1/Q)=2/Q by ring,div_lt_iff₀ hQ0]
  have hId:Q*(m^2)=m^2+64:=by unfold Q;field_simp [hm.ne']
  rw [show m^2/16*Q=(m^2+64)/16 by rw [←hId];ring]
  nlinarith [sq_nonneg m]

/-- True Gaussian/net lower witness, with constants uniform in the
dimension for fixed positive degree. -/
theorem scalar_class_l1_lower (k:ℕ) (hk:0 < k):
    ∃ c:ℝ,0 < c ∧ ∀ d:ℕ,2 ≤ d→∃ P:Space d→ℝ,SphereHarmonic k P ∧ sphereSup P=1 ∧
      c/Real.sqrt (d:ℝ)≤∫ u:UnitSphere d,|P u.1| ∂sphereProb d:=by
  classical
  let D:=polynomialGradConst k
  let δ:=1/(2*D)
  have hδ:0<δ:=by unfold δ D;exact one_div_pos.mpr (mul_pos (by norm_num) (polynomialGradConst_pos k))
  let L:=1+2/δ
  have hL:1 < L:=lt_add_of_pos_right _ (by positivity)
  let m:=gaussianAbsMean
  have hm:0 < m :=gaussianAbsMean_pos
  obtain ⟨C,hC,hCtail⟩:=gaussian_net_constant L m hL hm
  refine ⟨m/(4*C),by positivity,?_⟩
  intro d hd
  have hd0:0 < d:=by omega
  letI:Fact (0 < d):=⟨hd0⟩
  let n:=Module.finrank ℝ (sphereHarmonicImage d k)
  let b:=sphereDegreeBasis d k
  letI:=gaussCoeff_probability n
  obtain ⟨A,hAc,hAnet⟩:=sphere_exists_net hd0 hδ
  let s:=C*Real.sqrt (d:ℝ)
  have hs:0 < s :=by unfold s;positivity
  have hBad:(gaussCoeff n).real (badGaussian b A s) < m^2/16:=by
    apply (badGaussian_measure hd b A hs).trans_lt
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hAc (by norm_num:0≤(2:ℝ))) (Real.exp_pos _).le).trans_lt
      (hCtail d hd0)
  have hGood:m^2/16≤(gaussCoeff n).real (goodGaussian b):=goodGaussian_lower hd b
  have hNot:¬goodGaussian b⊆badGaussian b A s:=by
    intro he
    exact (not_lt_of_ge (hGood.trans (measureReal_mono he))) hBad
  rw [Set.not_subset] at hNot
  obtain ⟨g,hgGood,hgBad⟩:=hNot
  let Z:=randomHarmonic b g
  have hZ:=randomHarmonic_harmonic b g
  let U:=sphereSup Z
  have hU:0 ≤ U:=sphereSup_nonneg hd0 hZ.1.smooth.continuous
  have hUup:U ≤ 2*s:=sup_le_net hk b hAnet hgBad
  let X:=randomL1 b g
  have hX:m/2 ≤ X:=hgGood
  have hXU:X ≤ U:=by
    letI:=sphereProb_probability hd0
    have hI:=probability_sphere_integrable hd0 (hZ.1.smooth.continuous.comp continuous_subtype_val).abs
    have H:=integral_mono hI (integrable_const U) (sphereSup_spec hd0 hZ.1.smooth.continuous).1
    simpa [X,randomL1,Z,Measure.real,sphereProb_univ hd0] using H
  have hUpos:0 < U:=(half_pos hm).trans_le (hX.trans hXU)
  let P:=fun x=> U⁻¹*Z x
  refine ⟨P,sphereHarmonic_const_mul hZ _,?_,?_⟩
  · unfold P
    rw [sphereSup_scale hd0 hZ.1.smooth.continuous,abs_of_pos (inv_pos.mpr hUpos)]
    exact inv_mul_cancel₀ hUpos.ne'
  · have hInt:(∫ u:UnitSphere d,|P u.1| ∂sphereProb d)=X/U:=by
      simp only [P,abs_mul,abs_of_pos (inv_pos.mpr hUpos),integral_const_mul,X,randomL1,Z,div_eq_mul_inv]
      ring
    rw [hInt]
    have hS:0 < Real.sqrt (d:ℝ):=Real.sqrt_pos.mpr (by positivity)
    calc
      _= (m/2)/(2*s):=by unfold s;field_simp [hS.ne',hC.ne',hm.ne'];ring
      _≤(m/2)/U:=div_le_div_of_nonneg_left (half_pos hm).le hUpos hUup
      _ ≤ X/U:=div_le_div_of_nonneg_right hX hUpos.le

theorem paper_proposition_4_1 (k:ℕ) (hk:0 < k):
    ∃ c C:ℝ,0 < c ∧ 0 < C ∧ ∀ d:ℕ,max 2 k ≤ d→
      (∀ P:Space d→ℝ,SphereHarmonic k P→sphereSup P=1→
        (∫ u:UnitSphere d,|P u.1| ∂sphereProb d) ≤ C/Real.sqrt (d:ℝ)) ∧
      ∃ P:Space d→ℝ,SphereHarmonic k P ∧ sphereSup P=1 ∧
        c/Real.sqrt (d:ℝ)≤∫ u:UnitSphere d,|P u.1| ∂sphereProb d:=by
  obtain ⟨c,hc,hLower⟩:=scalar_class_l1_lower k hk
  refine ⟨c,Real.sqrt 2*polynomialGradConst k,hc,mul_pos (Real.sqrt_pos.mpr (by norm_num)) (polynomialGradConst_pos k),?_⟩
  intro d hd
  have hd2:2 ≤ d:=(le_max_left _ _).trans hd
  refine ⟨?_,hLower d hd2⟩
  intro P hP hS
  simpa [hS] using scalar_class_l1_upper hd2 hk hP

end
end R356.Actual

end

/-! ## R356.ActualGammaAsymptotic -/

@[expose] public section
namespace R356
open Real Filter Set
open scoped Topology
noncomputable section
set_option maxHeartbeats 2200000

def gammaRatio (k:ℕ) (z:ℝ):ℝ:=Gamma (z+(k:ℝ)/2)/(Gamma z*z^((k:ℝ)/2))

lemma gamma_midpoint_sq {x y:ℝ} (hx:0<x) (hy:0<y):
    Gamma ((x+y)/2)^2≤Gamma x*Gamma y:=by
  have H:=Gamma_mul_add_mul_le_rpow_Gamma_mul_rpow_Gamma hx hy
    (show (0:ℝ)<1/2 by norm_num) (show (0:ℝ)<1/2 by norm_num) (by norm_num)
  rw [show (1/2:ℝ)*x+1/2*y=(x+y)/2 by ring,←sqrt_eq_rpow,←sqrt_eq_rpow] at H
  have h2:=pow_le_pow_left₀ (Gamma_pos_of_pos (by positivity)).le H 2
  rwa [mul_pow,sq_sqrt (Gamma_pos_of_pos hx).le,sq_sqrt (Gamma_pos_of_pos hy).le] at h2

lemma gammaRatio_one_bounds {z:ℝ} (hz:0<z):
    Real.sqrt (z/(z+1/2))≤gammaRatio 1 z ∧ gammaRatio 1 z≤1:=by
  have h0:=Gamma_pos_of_pos hz
  have h1:=Gamma_pos_of_pos (by positivity:z+1/2>0)
  have hA:=gamma_midpoint_sq hz (show 0<z+1 by linarith)
  rw [show (z+(z+1))/2=z+1/2 by ring,Gamma_add_one hz.ne'] at hA
  have hB:=gamma_midpoint_sq (show 0<z+1/2 by positivity) (show 0<z+1/2+1 by positivity)
  rw [show (z+1/2+(z+1/2+1))/2=z+1 by ring,Gamma_add_one hz.ne',Gamma_add_one (show z+1/2≠0 by positivity)] at hB
  have hS:=Real.sqrt_pos.mpr hz
  have hC:0<Gamma z*Real.sqrt z:=mul_pos h0 hS
  have hSq: (Gamma z*Real.sqrt z)^2=Gamma z^2*z:=by rw [mul_pow,Real.sq_sqrt hz.le]
  have hR:0≤gammaRatio 1 z:=by unfold gammaRatio;positivity
  have hRat:gammaRatio 1 z=Gamma (z+1/2)/(Gamma z*Real.sqrt z):=by
    unfold gammaRatio;norm_num [←Real.sqrt_eq_rpow]
  have hLow: z/(z+1/2)≤(gammaRatio 1 z)^2:=by
    rw [hRat,div_pow,hSq]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith
  have hHigh:(gammaRatio 1 z)^2≤1:=by
    rw [hRat,div_pow,hSq,div_le_iff₀ (by positivity),one_mul]
    nlinarith
  constructor
  · apply (sq_le_sq₀ (Real.sqrt_nonneg _) hR).mp
    rwa [sq_sqrt (by positivity)]
  · nlinarith

lemma gammaRatio_one_tendsto:Tendsto (gammaRatio 1) atTop (𝓝 1):=by
  have hSmall:Tendsto (fun z:ℝ=>(1/2:ℝ)/z) atTop (𝓝 0):=by simpa [div_eq_mul_inv] using tendsto_inv_atTop_zero.const_mul (1/2:ℝ)
  have hL:Tendsto (fun z:ℝ=>Real.sqrt (z/(z+1/2))) atTop (𝓝 1):=by
    have h:=((tendsto_const_nhds : Tendsto (fun _:ℝ=>(1:ℝ)) atTop (𝓝 1)).div
      (hSmall.const_add 1) (by norm_num:1+0≠(0:ℝ)))
    have h' := Real.continuous_sqrt.continuousAt.tendsto.comp h
    simp only [add_zero,div_one,Real.sqrt_one] at h'
    apply h'.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with z hz
    dsimp [Function.comp_def]
    congr 1
    field_simp [hz.ne',show z+1/2≠0 by positivity] <;> ring
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hL tendsto_const_nhds
    ((eventually_gt_atTop (0:ℝ)).mono (fun z hz=>(gammaRatio_one_bounds hz).1))
    ((eventually_gt_atTop (0:ℝ)).mono (fun z hz=>(gammaRatio_one_bounds hz).2))

lemma gammaRatio_succ_succ (k:ℕ) {z:ℝ} (hz:0<z):
    gammaRatio (k+2) z=gammaRatio k z*(1+(k:ℝ)/2/z):=by
  unfold gammaRatio
  have he:z+((k+2:ℕ):ℝ)/2=(z+(k:ℝ)/2)+1:=by push_cast;ring
  rw [he,Gamma_add_one (by positivity : z+(k:ℝ)/2≠0),
    show ((k+2:ℕ):ℝ)/2=(k:ℝ)/2+1 by push_cast;ring,
    Real.rpow_add hz,Real.rpow_one]
  field_simp [hz.ne',(Gamma_pos_of_pos hz).ne',(rpow_pos_of_pos hz _).ne'] <;> ring

theorem gammaRatio_tendsto (k:ℕ):Tendsto (gammaRatio k) atTop (𝓝 1):=by
  induction k using Nat.twoStepInduction with
  | zero=>
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with z hz
    simp [gammaRatio,(Gamma_pos_of_pos hz).ne']
  | one=>exact gammaRatio_one_tendsto
  | more k ih ih' =>
    have hSmall:Tendsto (fun z:ℝ=>(k:ℝ)/2/z) atTop (𝓝 0):=by
      simpa [div_eq_mul_inv] using tendsto_inv_atTop_zero.const_mul ((k:ℝ)/2)
    have h:=ih.mul (hSmall.const_add 1)
    simp only [add_zero,mul_one] at h
    apply h.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with z hz
    exact (gammaRatio_succ_succ k hz).symm

/-- Exact fixed-degree asymptotic in the manuscript, expressed as the ratio
of the two explicit positive formulas tending to one. -/
theorem weakLowerBound_asymptotic (k:ℕ) (hk:0<k):
    Tendsto (fun d:ℕ=>weakLowerBound d k/(2^(1-(k:ℝ)/2)*(d:ℝ)^((k:ℝ)/2-1)/Gamma ((k:ℝ)/2)))
      atTop (𝓝 1):=by
  have hD:Tendsto (fun d:ℕ=>(d:ℝ)/2) atTop atTop:=tendsto_natCast_atTop_atTop.atTop_div_const (by norm_num)
  apply ((gammaRatio_tendsto k).comp hD).congr'
  filter_upwards [eventually_ge_atTop (1:ℕ)] with d hd
  have hdR:0<(d:ℝ):=by exact_mod_cast (show 0<d by omega)
  have hkR:0<(k:ℝ)/2:=by positivity
  change gammaRatio k ((d:ℝ)/2)=_
  unfold gammaRatio weakLowerBound
  rw [Real.div_rpow hdR.le (by norm_num),Real.rpow_sub hdR,Real.rpow_one,Real.rpow_sub (by norm_num:0<(2:ℝ))]
  field_simp [hdR.ne',(Gamma_pos_of_pos hkR).ne',(Gamma_pos_of_pos (show 0<(d:ℝ)/2 by positivity)).ne',
    (rpow_pos_of_pos hdR _).ne',(rpow_pos_of_pos (by norm_num:0<(2:ℝ)) _).ne']
  ring

-- Auxiliary axiom audit in scripts/auxiliary.json
end
end R356

end

/-! ## R356.ActualWeakKernel -/

@[expose] public section
namespace R356.Actual
open R248.Actual MeasureTheory Set Filter Finset Metric
open scoped Topology ENNReal
noncomputable section
set_option maxHeartbeats 2500000

lemma radial_threshold_measure {d:ℕ} (hd:0<d) {A:ℝ} (hA:0≤A):
    Measure.volumeIoiPow (d-1) {r:Set.Ioi (0:ℝ)|r.1^d<A}=ENNReal.ofReal (A/d):=by
  by_cases hz:A=0
  · subst A
    have he:{r:Set.Ioi (0:ℝ)|r.1^d<(0:ℝ)}=∅:=by
      ext r; simp only [mem_setOf_eq,mem_empty_iff_false,iff_false,not_lt]
      exact pow_nonneg r.2.out.le _
    rw [he,measure_empty,zero_div,ENNReal.ofReal_zero]
  · have hA':0<A:=lt_of_le_of_ne hA (Ne.symm hz)
    let a:Set.Ioi (0:ℝ):=⟨A^(1/(d:ℝ)),Real.rpow_pos_of_pos hA' _⟩
    have hdR:0<(d:ℝ):=by exact_mod_cast hd
    have ha:a.1^d=A:=by
      change (A^(1/(d:ℝ)))^d=A
      rw [←Real.rpow_natCast,←Real.rpow_mul hA]
      rw [one_div_mul_cancel hdR.ne',Real.rpow_one]
    have hE:{r:Set.Ioi (0:ℝ)|r.1^d<A}=Set.Iio a:=by
      ext r
      change r.1^d<A↔r.1<a.1
      rw [←ha]
      exact pow_lt_pow_iff_left₀ r.2.out.le a.2.out.le hd.ne'
    rw [hE,Measure.volumeIoiPow_apply_Iio,show d-1+1=d by omega,ha,Nat.cast_sub (by omega:1≤d)]; push_cast; ring_nf

/-- Exact polar distribution of the physical higher Riesz kernel length at
every positive level, for an arbitrary genuine homogeneous polynomial vector. -/
theorem higherKernel_level_measure {d k:ℕ} {ι:Type*} [Fintype ι] (hd:0<d) (hk:0<k)
    {P:ι→Space d→ℝ} (hP:∀ i,SphereHom k (P i)) {ell:ℝ} (hell:0<ell):
    volume {x:Space d|ell<‖higherKernel k P x‖}=
      ENNReal.ofReal (R356.weakLowerBound d k/ell*
        ∫ u:UnitSphere d,‖polyVector P u.1‖ ∂sphereProb d):=by
  let E:= {x:Space d|ell<‖higherKernel k P x‖}
  let μ:Measure (Space d):=volume
  let e:=homeomorphUnitSphereProd (Space d)
  let eS:UnitSphere d×Set.Ioi (0:ℝ)→Space d:=fun p=>p.2.1 • p.1.1
  have hM:Measurable (higherKernel k P):=higherKernel_measurable k (fun i=>(hP i).smooth.continuous)
  have hE:MeasurableSet E:=measurableSet_lt measurable_const hM.norm
  have hES:Measurable eS:=(continuous_subtype_val.comp continuous_snd).measurable.smul
    ((continuous_subtype_val.comp continuous_fst).measurable)
  have hp:=μ.measurePreserving_homeomorphUnitSphereProd
  rw [finrank_euclideanSpace_fin] at hp
  have hpre:e ⁻¹' (eS ⁻¹' E) = Subtype.val ⁻¹' E:=by
    ext x
    change eS (e x)∈E ↔ x.1∈E
    have he:eS (e x)=x.1:=congrArg Subtype.val (e.left_inv x)
    rw [he]
  have hMeasure:μ E= ((sphereSurface d).prod (Measure.volumeIoiPow (d-1))) (eS ⁻¹' E):=by
    change μ E=(μ.toSphere.prod (Measure.volumeIoiPow (d-1))) (eS ⁻¹' E)
    rw [←hp.measure_preimage (hES hE).nullMeasurableSet,hpre,
      (MeasurableEmbedding.subtype_coe (measurableSet_singleton _).compl).comap_apply]
    have he:Subtype.val '' (Subtype.val ⁻¹' E : Set ({(0:Space d)}ᶜ:Set (Space d)))=E\{0}:=by
      ext x; simp [Set.image_preimage_eq_inter_range,Set.diff_eq,Subtype.range_coe]
    haveI : Nonempty (Fin d):=Fin.pos_iff_nonempty.mp hd
    letI : NullSingletonClass μ:=by unfold μ; infer_instance
    rw [he,measure_diff_null (measure_singleton _)]
  change μ E=_
  rw [hMeasure,Measure.prod_apply (hES hE)]
  have hRad (u:UnitSphere d):(Measure.volumeIoiPow (d-1)) (Prod.mk u ⁻¹' (eS ⁻¹' E))=
      ENNReal.ofReal ((R356.kernelConst d k*‖polyVector P u.1‖/ell)/d):=by
    rw [←radial_threshold_measure hd (div_nonneg (mul_nonneg (R356.kernelConst_pos hd hk).le (norm_nonneg _)) hell.le)]
    congr 1
    ext r
    change ell<‖higherKernel k P (r.1 • u.1)‖↔r.1^d<R356.kernelConst d k*‖polyVector P u.1‖/ell
    rw [higherKernel_norm_polar hd hk hP r.2.out]
    rw [lt_div_iff₀ (pow_pos r.2.out _),lt_div_iff₀ hell,mul_comm ell]
  simp_rw [hRad]
  have hC:Continuous (fun u:UnitSphere d=>‖polyVector P u.1‖):=
    ((polyVector_continuous (fun i=>(hP i).smooth.continuous)).comp continuous_subtype_val).norm
  have hInt:Integrable (fun u:UnitSphere d=>R356.kernelConst d k*‖polyVector P u.1‖/ell/d) (sphereSurface d):=
    ((sphere_integrable_cont hC).const_mul _).div_const _ |>.div_const _
  rw [←ofReal_integral_eq_lintegral_ofReal hInt (Eventually.of_forall (fun u=>div_nonneg (div_nonneg (mul_nonneg (R356.kernelConst_pos hd hk).le (norm_nonneg _)) hell.le) (by positivity)))]
  rw [sphereSurface_integral_eq hd]
  have hFn:(fun u:UnitSphere d=>R356.kernelConst d k*‖polyVector P u.1‖/ell/d)=
      fun u=>(R356.kernelConst d k/ell/d)*‖polyVector P u.1‖:=by funext u;ring
  rw [hFn,integral_const_mul]
  congr 1
  rw [←actual_kernel_const_area hd hk]
  ring

-- Auxiliary axiom audit in scripts/auxiliary.json
end
end R356.Actual

end

/-! ## R356.ActualWeakOperator -/

@[expose] public section
namespace R356.Actual
open R248.Actual MeasureTheory Set Filter Finset Metric
open scoped Topology ENNReal Pointwise Convolution
noncomputable section
set_option maxHeartbeats 2800000

/-- The actual common-radius truncated convolution, in the input-variable
form of the usual integral of K(z)f(x-z) over ‖z‖>ε. -/
def higherTrunc {d:ℕ} {ι:Type*} [Fintype ι] (k:ℕ) (P:ι→Space d→ℝ)
    (f:Space d→ℝ) (ε:ℝ) (x:Space d):EuclideanSpace ℝ ι:=
  ∫ y,f y • (Set.Ioi ε).indicator (fun _=>higherKernel k P (x-y)) ‖x-y‖

def higherPV {d:ℕ} {ι:Type*} [Fintype ι] (k:ℕ) (P:ι→Space d→ℝ)
    (f:Space d→ℝ) (x:Space d):EuclideanSpace ℝ ι:=
  limUnder (𝓝[>] (0:ℝ)) (fun ε=>higherTrunc k P f ε x)

def higherV {d:ℕ} {ι:Type*} [Fintype ι] (k:ℕ) (P:ι→Space d→ℝ) (f:Space d→ℝ) (x:Space d):ℝ≥0∞:=
  ENNReal.ofReal ‖higherPV k P f x‖

def higherM {d:ℕ} {ι:Type*} [Fintype ι] (k:ℕ) (P:ι→Space d→ℝ) (f:Space d→ℝ) (x:Space d):ℝ≥0∞:=
  ⨆ ε:{r:ℝ // 0<r},ENNReal.ofReal ‖higherTrunc k P f ε.1 x‖

def higherSep {d:ℕ} {ι:Type*} [Fintype ι] (k:ℕ) (P:ι→Space d→ℝ) (f:Space d→ℝ) (x:Space d):ℝ≥0∞:=
  (∑ i:ι,(⨆ ε:{r:ℝ // 0<r},ENNReal.ofReal |(higherTrunc k P f ε.1 x) i|)^2)^(1/2:ℝ)

lemma higherM_ge_trunc {d:ℕ} {ι:Type*} [Fintype ι] (k:ℕ) (P:ι→Space d→ℝ)
    (f:Space d→ℝ) {ε:ℝ} (hε:0<ε) (x:Space d):
    ENNReal.ofReal ‖higherTrunc k P f ε x‖≤higherM k P f x:=
  le_iSup (fun ε:{r:ℝ // 0<r}=>ENNReal.ofReal ‖higherTrunc k P f ε.1 x‖) ⟨ε,hε⟩

theorem higherM_le_sep {d:ℕ} {ι:Type*} [Fintype ι] (k:ℕ) (P:ι→Space d→ℝ)
    (f:Space d→ℝ) (x:Space d):higherM k P f x≤higherSep k P f x:=by
  unfold higherM higherSep
  apply iSup_le
  intro ε
  have hE:ENNReal.ofReal ‖higherTrunc k P f ε.1 x‖=
      (∑ i:ι,(ENNReal.ofReal |higherTrunc k P f ε.1 x i|)^2)^(1/2:ℝ):=by
    rw [EuclideanSpace.norm_eq,Real.sqrt_eq_rpow,←ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num : (0:ℝ)≤1/2)]
    congr 1
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _=>sq_nonneg _)]
    apply sum_congr rfl;intro i _
    rw [Real.norm_eq_abs,ENNReal.ofReal_pow (abs_nonneg _)]
  rw [hE]
  apply ENNReal.rpow_le_rpow _ (by norm_num)
  apply sum_le_sum
  intro i _
  exact pow_le_pow_left' (le_iSup (fun ε:{r:ℝ //0<r}=>ENNReal.ofReal |higherTrunc k P f ε.1 x i|) ε) _

/-- The actual smooth normalized L¹ tests, not an arbitrary formal list. -/
structure WeakTest (d:ℕ) where
  f:Space d→ℝ
  smooth:ContDiff ℝ ((⊤:ℕ∞):WithTop ℕ∞) f
  compact:HasCompactSupport f
  mass:∫ x,|f x|=1

def weakNorm {d:ℕ} (T:(Space d→ℝ)→Space d→ℝ≥0∞):ℝ≥0∞:=
  ⨆ f:WeakTest d,⨆ ell:{ell:ℝ //0<ell},ENNReal.ofReal ell.1*volume {x|ENNReal.ofReal ell.1<T f.f x}

def lowerBump (d n:ℕ):ContDiffBump (0:Space d):=
  ⟨fluxEps n/2,fluxEps n,div_pos (fluxEps_pos n) (by norm_num),by linarith [fluxEps_pos n]⟩

def bumpTest (d n:ℕ):WeakTest d where
  f:=(lowerBump d n).normed volume
  smooth:= (lowerBump d n).contDiff_normed
  compact:= (lowerBump d n).hasCompactSupport_normed
  mass:=by simp_rw [abs_of_nonneg ((lowerBump d n).nonneg_normed (μ:=volume) _)];exact (lowerBump d n).integral_normed

def ordinaryBumpConvolution {d:ℕ} {ι:Type*} [Fintype ι] (k:ℕ) (P:ι→Space d→ℝ)
    (n:ℕ) (x:Space d):EuclideanSpace ℝ ι:=
  ∫ y,(bumpTest d n).f y • higherKernel k P (x-y)

lemma ordinaryBumpConvolution_measurable {d:ℕ} {ι:Type*} [Fintype ι] (k:ℕ) {P:ι→Space d→ℝ}
    (hP:∀ i,Continuous (P i)) (n:ℕ):Measurable (ordinaryBumpConvolution k P n):=by
  have h:StronglyMeasurable (fun p:Space d×Space d=>(bumpTest d n).f p.2 • higherKernel k P (p.1-p.2)):=
    ((((bumpTest d n).smooth.continuous.measurable.comp measurable_snd).smul
      ((higherKernel_measurable k hP).comp (measurable_fst.sub measurable_snd))).stronglyMeasurable)
  exact (h.integral_prod_right').measurable

lemma ordinaryBumpConvolution_tendsto {d:ℕ} {ι:Type*} [Fintype ι] (k:ℕ) {P:ι→Space d→ℝ}
    (hP:∀ i,Continuous (P i)) {x:Space d} (hx:x≠0):
    Tendsto (fun n=>ordinaryBumpConvolution k P n x) atTop (𝓝 (higherKernel k P x)):=by
  have h:=ContDiffBump.convolution_tendsto_right (μ:=volume) (φ:=lowerBump d)
    (g:=fun _=>higherKernel k P) (k:=fun _=>x) (x₀:=x) (z₀:=higherKernel k P x)
    (show Tendsto (fun i=>(lowerBump d i).rOut) atTop (𝓝 0) from fluxEps_tendsto) (Eventually.of_forall (fun _=>(higherKernel_measurable k hP).aestronglyMeasurable))
    ((higherKernel_continuousAt k hP hx).tendsto.comp tendsto_snd) tendsto_const_nhds
  exact h

lemma bump_trunc_eq_ordinary {d:ℕ} {ι:Type*} [Fintype ι] (k:ℕ) (P:ι→Space d→ℝ)
    {n:ℕ} {x:Space d} {ε:ℝ} (he:ε+fluxEps n<‖x‖):
    higherTrunc k P (bumpTest d n).f ε x=ordinaryBumpConvolution k P n x:=by
  unfold higherTrunc ordinaryBumpConvolution
  apply integral_congr_ae
  apply Eventually.of_forall
  intro y
  by_cases hy:y∈ball (0:Space d) (fluxEps n)
  · have hY:‖y‖<fluxEps n:=by simpa [mem_ball,dist_zero_right] using hy
    have hX:‖x‖≤‖x-y‖+‖y‖:=by
      simpa using norm_add_le (x-y) y
    have hxy:ε<‖x-y‖:=by linarith
    change (bumpTest d n).f y • (Set.Ioi ε).indicator (fun _=>higherKernel k P (x-y)) ‖x-y‖=_
    rw [indicator_of_mem (Set.mem_Ioi.mpr hxy)]
  · have hNZ:y∉Function.support (bumpTest d n).f:=by
      change y∉Function.support ((lowerBump d n).normed volume)
      rw [(lowerBump d n).support_normed_eq]
      simpa [lowerBump] using hy
    simp [Function.notMem_support.mp hNZ]

lemma bump_PV_eq_ordinary {d:ℕ} {ι:Type*} [Fintype ι] (k:ℕ) (P:ι→Space d→ℝ)
    {n:ℕ} {x:Space d} (hx:fluxEps n<‖x‖):
    higherPV k P (bumpTest d n).f x=ordinaryBumpConvolution k P n x:=by
  unfold higherPV
  have hEv:(fun ε:ℝ=>higherTrunc k P (bumpTest d n).f ε x)=ᶠ[𝓝[>] 0]
      (fun _=>ordinaryBumpConvolution k P n x):=by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (sub_pos.mpr hx))] with ε hε
    exact bump_trunc_eq_ordinary k P (by have h:ε<‖x‖-fluxEps n:=hε;linarith)
  exact (tendsto_const_nhds.congr' hEv.symm).limUnder_eq

/-- Simultaneous true weak endpoint receiver for the three physical operators.
No global boundedness or numerical estimate is assumed. -/
theorem weak_pointmass_lower {d k:ℕ} {ι:Type*} [Fintype ι] (hd:0<d) (hk:0<k)
    {P:ι→Space d→ℝ} (hP:∀ i,SphereHom k (P i))
    (T:(Space d→ℝ)→Space d→ℝ≥0∞)
    (hT:∀ n x,fluxEps n<‖x‖→ENNReal.ofReal ‖ordinaryBumpConvolution k P n x‖≤T (bumpTest d n).f x):
    ENNReal.ofReal (R356.weakLowerBound d k*
      ∫ u:UnitSphere d,‖polyVector P u.1‖ ∂sphereProb d)≤weakNorm T:=by
  let S:ℕ→Set (Space d):=fun n=>{x|fluxEps n<‖x‖ ∧ 1<‖ordinaryBumpConvolution k P n x‖}
  let A:ℕ→Set (Space d):=fun m=>⋂ n:ℕ,⋂ (_:m≤n),S n
  have hA:Monotone A:=by
    intro a b hab x h
    simp only [A,mem_iInter] at h ⊢
    exact fun n hbn=>h n (hab.trans hbn)
  have hBound:∀ n,volume (S n)≤weakNorm T:=by
    intro n
    have hSub:S n⊆{x|ENNReal.ofReal 1<T (bumpTest d n).f x}:=by
      intro x hx
      exact ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by norm_num:0≤(1:ℝ))).mpr hx.2).trans_le (hT n x hx.1)
    calc
      _≤volume {x|ENNReal.ofReal 1<T (bumpTest d n).f x}:=measure_mono hSub
      _=ENNReal.ofReal 1*volume {x|ENNReal.ofReal 1<T (bumpTest d n).f x}:=by simp
      _≤_:=le_trans (le_iSup (fun ell:{ell:ℝ //0<ell}=>ENNReal.ofReal ell.1*volume {x|ENNReal.ofReal ell.1<T (bumpTest d n).f x}) ⟨1,zero_lt_one⟩)
        (show (⨆ ell:{ell:ℝ //0<ell},ENNReal.ofReal ell.1*volume {x|ENNReal.ofReal ell.1<T (bumpTest d n).f x})≤weakNorm T from by unfold weakNorm;exact le_iSup (fun f:WeakTest d=>⨆ ell:{ell:ℝ //0<ell},ENNReal.ofReal ell.1*volume {x|ENNReal.ofReal ell.1<T f.f x}) (bumpTest d n))
  have hSub:{x:Space d|1<‖higherKernel k P x‖}⊆⋃ m,A m:=by
    intro x hx
    have hxNZ:x≠0:=by
      intro hx0
      subst x
      have hkD:d+k≠0:=by omega
      simp [higherKernel,zero_pow hkD] at hx
      linarith
    have hR:=fluxEps_tendsto.eventually_lt_const (norm_pos_iff.mpr hxNZ)
    have hC:∀ᶠ n:ℕ in atTop,1<‖ordinaryBumpConvolution k P n x‖:=
      (ordinaryBumpConvolution_tendsto k (fun i=>(hP i).smooth.continuous) hxNZ).norm.eventually_const_lt hx
    obtain ⟨m,hm⟩:=eventually_atTop.mp (hR.and hC)
    exact mem_iUnion.mpr ⟨m,by simp only [A,mem_iInter];intro n hn;exact hm n hn⟩
  calc
    _=volume {x:Space d|1<‖higherKernel k P x‖}:=by
      rw [higherKernel_level_measure hd hk hP (ell:=1) zero_lt_one,div_one]
    _≤volume (⋃ m,A m):=measure_mono hSub
    _=⨆ m,volume (A m):=hA.measure_iUnion
    _≤_:=iSup_le (fun m=> (measure_mono (show A m⊆S m from fun x hx=>(mem_iInter.mp (mem_iInter.mp hx m)) le_rfl)).trans (hBound m))

end
end R356.Actual

end

/-! ## R356.ActualWeakLower -/

@[expose] public section
namespace R356.Actual
open R248.Actual MeasureTheory Set Filter Finset Metric
open scoped Topology ENNReal
noncomputable section
set_option maxHeartbeats 1500000

theorem weakNorm_mono {d:ℕ} {S T:(Space d→ℝ)→Space d→ℝ≥0∞}
    (h:∀ f x,S f x≤T f x):weakNorm S≤weakNorm T:=by
  unfold weakNorm
  apply iSup_mono;intro f
  apply iSup_mono;intro ell
  apply mul_le_mul_right
  apply measure_mono
  intro x hx
  exact hx.trans_le (h f.f x)

lemma bump_ordinary_le_M {d:ℕ} {ι:Type*} [Fintype ι] (k:ℕ) (P:ι→Space d→ℝ)
    (n:ℕ) (x:Space d) (hx:fluxEps n<‖x‖):
    ENNReal.ofReal ‖ordinaryBumpConvolution k P n x‖≤higherM k P (bumpTest d n).f x:=by
  let ε:ℝ:=(‖x‖-fluxEps n)/2
  have hε:0<ε:=by unfold ε;linarith
  rw [←bump_trunc_eq_ordinary k P (n:=n) (x:=x) (ε:=ε) (by unfold ε;linarith)]
  exact higherM_ge_trunc k P _ hε x

/-- Literal lower-bound conclusion of Lemma 2.1 for every finite actual
homogeneous harmonic family and all three physical operators. -/
theorem paper_lemma_2_1_weak {d k:ℕ} (hd:0<d) (hk:0<k) {ι:Type*} [Fintype ι]
    {P:ι→Space d→ℝ} (hP:∀ i,SphereHarmonic k (P i)):
    let D:=ENNReal.ofReal (R356.weakLowerBound d k*
      ∫ u:UnitSphere d,‖polyVector P u.1‖ ∂sphereProb d)
    D≤weakNorm (higherV k P) ∧ D≤weakNorm (higherM k P) ∧ D≤weakNorm (higherSep k P):=by
  dsimp only
  have hV:=weak_pointmass_lower hd hk (fun i=>(hP i).1) (higherV k P) (fun n x hx=>by
    rw [higherV,bump_PV_eq_ordinary k P hx])
  have hM:=weak_pointmass_lower hd hk (fun i=>(hP i).1) (higherM k P) (bump_ordinary_le_M k P)
  exact ⟨hV,hM,hM.trans (weakNorm_mono (higherM_le_sep k P))⟩

/-- Genuine exact angular normalization yields the stated dimension-dependent
weak lower bound for every normalized basis. -/
theorem paper_theorem_1_1_weak {d k:ℕ} [Fact (0<d)] (hd:2≤d) (hk:0<k)
    {ι:Type*} [Fintype ι] (b:OrthonormalBasis ι ℝ (sphereHarmonicImage d k)):
    ENNReal.ofReal (R356.weakLowerBound d k)≤weakNorm (higherV k (harmY b)) ∧
    ENNReal.ofReal (R356.weakLowerBound d k)≤weakNorm (higherM k (harmY b)) ∧
    ENNReal.ofReal (R356.weakLowerBound d k)≤weakNorm (higherSep k (harmY b)):=by
  have h:=paper_lemma_2_1_weak Fact.out hk (harmY_harmonic b)
  dsimp only at h
  simp_rw [actual_normalized_vector_norm hd b] at h
  simpa [sphereProb_univ (d:=d) Fact.out,Measure.real] using h

-- Auxiliary axiom audit in scripts/auxiliary.json
-- Auxiliary axiom audit in scripts/auxiliary.json
end
end R356.Actual

end

/-! ## R356.ActualWeakOrdering -/

@[expose] public section
namespace R356.Actual
open R248.Actual MeasureTheory Set Filter Finset Metric
open scoped Topology ENNReal RealInnerProductSpace InnerProductSpace
noncomputable section
set_option maxHeartbeats 2500000

lemma realTest_complex_integrable {d:ℕ} (f:WeakTest d):
    Integrable (fun y=>(f.f y:ℂ)):=by
  exact Complex.ofRealCLM.integrable_comp (f.smooth.continuous.integrable_of_hasCompactSupport f.compact)

lemma realTest_complex_smooth {d:ℕ} (f:WeakTest d):
    ContDiff ℝ 1 (fun y=>(f.f y:ℂ)):=by
  exact Complex.ofRealCLM.contDiff.comp (f.smooth.of_le (by simp))

def realTruncIntegrand {d:ℕ} {ι:Type*} [Fintype ι] (k:ℕ) (P:ι→Space d→ℝ)
    (f:Space d→ℝ) (ε:ℝ) (x y:Space d):EuclideanSpace ℝ ι:=
  f y • (Ioi ε).indicator (fun _=> higherKernel k P (x-y)) ‖x-y‖

lemma realTruncIntegrand_coordinate {d:ℕ} {ι:Type*} [Fintype ι] (k:ℕ) (P:ι→Space d→ℝ)
    (f:Space d→ℝ) (ε:ℝ) (x y:Space d) (i:ι):
    realTruncIntegrand k P f ε x y i =
      (truncKernelScalar k (P i) ε (x-y)*(f y:ℂ)).re:=by
  unfold realTruncIntegrand truncKernelScalar
  by_cases h:ε<‖x-y‖
  · rw [indicator_of_mem (Set.mem_Ioi.mpr h),indicator_of_mem (show x-y∈{z:Space d|ε<‖z‖} from h)]
    change f y * higherKernel k P (x-y) i = (kernelScalar k (P i) (x-y)*(f y:ℂ)).re
    rw [kernelScalar,←Complex.ofReal_mul,Complex.ofReal_re,higherKernel_apply]
    ring
  · rw [indicator_of_notMem (fun he=> h (Set.mem_Ioi.mp he)),indicator_of_notMem (show x-y∉{z:Space d|ε<‖z‖} from h)]
    simp

lemma realTruncIntegrand_integrable {d k:ℕ} {ι:Type*} [Fintype ι] (hd:0 < d) (hk:0 < k)
    {P:ι→Space d→ℝ} (hP:∀ i,SphereHarmonic k (P i))
    (f:WeakTest d) {ε:ℝ} (hε:0<ε) (x:Space d):
    Integrable (realTruncIntegrand k P f.f ε x):=by
  classical
  have hI (i:ι):Integrable (fun y=>(realTruncIntegrand k P f.f ε x y) i):=by
    have hC:=physicalScalarTrunc_integrable hd hk (hP i).1 (realTest_complex_smooth f).continuous (realTest_complex_integrable f) hε x
    have hRe:Integrable (fun z=>(truncKernelScalar k (P i) ε z*(f.f (x-z):ℂ)).re):=
      Complex.reCLM.integrable_comp hC
    have hSub:=hRe.comp_sub_left x
    convert hSub using 1
    funext y
    rw [realTruncIntegrand_coordinate,show x-(x-y)=y by abel]
  have hSum:realTruncIntegrand k P f.f ε x =
      fun y=>∑ i:ι,(realTruncIntegrand k P f.f ε x y i) • EuclideanSpace.single i (1:ℝ):=by
    funext y
    apply PiLp.ext;intro i
    change _=(EuclideanSpace.proj (𝕜:=ℝ) i) (∑ j:ι,realTruncIntegrand k P f.f ε x y j • EuclideanSpace.single j (1:ℝ))
    rw [map_sum]
    simp [PiLp.single_apply,Pi.single_apply,EuclideanSpace.proj]
  rw [hSum]
  exact integrable_finsetSum _ (fun i _=>(hI i).smul_const _)

lemma higherTrunc_coordinate {d k:ℕ} {ι:Type*} [Fintype ι] (hd:0 < d) (hk:0 < k)
    {P:ι→Space d→ℝ} (hP:∀ i,SphereHarmonic k (P i))
    (f:WeakTest d) {ε:ℝ} (hε:0<ε) (x:Space d) (i:ι):
    higherTrunc k P f.f ε x i= (physicalScalarTrunc k (P i) (fun y=>(f.f y:ℂ)) ε x).re:=by
  have hInt:=realTruncIntegrand_integrable hd hk hP f hε x
  change (EuclideanSpace.proj i) (∫ y,realTruncIntegrand k P f.f ε x y) =_
  rw [←(EuclideanSpace.proj (𝕜:=ℝ) i).integral_comp_comm hInt]
  change (∫ y,realTruncIntegrand k P f.f ε x y i)=_
  simp_rw [realTruncIntegrand_coordinate]
  unfold physicalScalarTrunc
  have hC:=physicalScalarTrunc_integrable hd hk (hP i).1 (realTest_complex_smooth f).continuous (realTest_complex_integrable f) hε x
  change _=Complex.reCLM (∫ z,truncKernelScalar k (P i) ε z*(f.f (x-z):ℂ))
  rw [←Complex.reCLM.integral_comp_comm hC]
  let G:=fun z:Space d=>(truncKernelScalar k (P i) ε z*(f.f (x-z):ℂ)).re
  change (∫ y,(truncKernelScalar k (P i) ε (x-y)*(f.f y:ℂ)).re)=∫ z,G z
  rw [←integral_sub_left_eq_self G volume x]
  simp [G]

def trueVectorPV {d:ℕ} {ι:Type*} [Fintype ι] (k:ℕ) (P:ι→Space d→ℝ) (f:Space d→ℝ) (x:Space d):EuclideanSpace ℝ ι:=
  (WithLp.equiv 2 (ι→ℝ)).symm (fun i=>(physicalScalarPV k (P i) (fun y=>(f y:ℂ)) x).re)

theorem higherPV_tendsto {d k:ℕ} {ι:Type*} [Fintype ι] (hd:0 < d) (hk:0 < k)
    {P:ι→Space d→ℝ} (hP:∀ i,SphereHarmonic k (P i)) (f:WeakTest d) (x:Space d):
    Tendsto (fun ε:ℝ=> higherTrunc k P f.f ε x) (𝓝[>] 0) (𝓝 (trueVectorPV k P f.f x)):=by
  let H:=fun ε:ℝ=> fun i:ι=> higherTrunc k P f.f ε x i
  let Y:=fun i:ι=>(physicalScalarPV k (P i) (fun y=>(f.f y:ℂ)) x).re
  have hCoord (i:ι):Tendsto (fun ε:ℝ=> H ε i) (𝓝[>] 0) (𝓝 (Y i)):=by
    have hPVi:=physicalScalarPV_tendsto hd hk (hP i) (realTest_complex_smooth f) (realTest_complex_integrable f) x
    have hL:=Complex.reCLM.continuous.continuousAt.tendsto.comp hPVi
    apply hL.congr'
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact (higherTrunc_coordinate hd hk hP f hε x i).symm
  have hPi:Tendsto H (𝓝[>] 0) (𝓝 Y):=tendsto_pi_nhds.mpr hCoord
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _:ι=>ℝ)).symm.continuous.continuousAt.tendsto.comp hPi

lemma higherPV_eq_true {d k:ℕ} {ι:Type*} [Fintype ι] (hd:0 < d) (hk:0 < k)
    {P:ι→Space d→ℝ} (hP:∀ i,SphereHarmonic k (P i)) (f:WeakTest d) (x:Space d):
    higherPV k P f.f x=trueVectorPV k P f.f x:=(higherPV_tendsto hd hk hP f x).limUnder_eq

theorem higherV_le_M {d k:ℕ} {ι:Type*} [Fintype ι] (hd:0 < d) (hk:0 < k)
    {P:ι→Space d→ℝ} (hP:∀ i,SphereHarmonic k (P i)) (f:WeakTest d) (x:Space d):
    higherV k P f.f x ≤ higherM k P f.f x:=by
  rw [higherV,higherPV_eq_true hd hk hP f x]
  have h:=ENNReal.continuous_ofReal.continuousAt.tendsto.comp ((higherPV_tendsto hd hk hP f x).norm)
  exact le_of_tendsto h (by filter_upwards [self_mem_nhdsWithin] with ε hε; exact higherM_ge_trunc k P f.f hε x)

theorem weakNorm_mono_test {d:ℕ} {S T:(Space d→ℝ)→Space d→ℝ≥0∞}
    (h:∀ (f:WeakTest d) x,S f.f x ≤ T f.f x):weakNorm S ≤ weakNorm T:=by
  unfold weakNorm
  apply iSup_mono;intro f
  apply iSup_mono;intro ell
  have hsub : {x | ENNReal.ofReal ell.1 < S f.f x} ⊆
      {x | ENNReal.ofReal ell.1 < T f.f x} := by
    intro x hx
    exact (show ENNReal.ofReal ell.1 < S f.f x from hx).trans_le (h f x)
  exact mul_le_mul_right (measure_mono hsub) _

theorem actual_weak_ordering {d k:ℕ} {ι:Type*} [Fintype ι] (hd:0 < d) (hk:0 < k)
    {P:ι→Space d→ℝ} (hP:∀ i,SphereHarmonic k (P i)):
    weakNorm (higherV k P) ≤ weakNorm (higherM k P) ∧
      weakNorm (higherM k P) ≤ weakNorm (higherSep k P):=
  ⟨weakNorm_mono_test (higherV_le_M hd hk hP),weakNorm_mono (higherM_le_sep k P)⟩

end
end R356.Actual

end
