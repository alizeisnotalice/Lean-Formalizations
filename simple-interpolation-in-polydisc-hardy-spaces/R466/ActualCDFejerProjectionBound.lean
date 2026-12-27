module

public import R466.ActualCDFejerKernel
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

@[expose] public section

/- Original exact body: ActualCDFejerOperator.lean, source SHA256 ed8766b0d38c965d9e6efeb070f6d03d1f44fde0308dad73a30fd160acc7844d. -/

/-! Actual finite polynomial convolution by the analytic Fejér half.
For real inputs, its real part is the genuine probability convolution.
This permits even endpoint bounds via ActualCDEvenConjugate without any
unformalized Riesz-projection theorem. -/
namespace R466.CD
noncomputable section
open Classical Complex MeasureTheory Set
open scoped BigOperators ComplexConjugate ENNReal NNReal Topology
local instance : Fact (0<(1:ℝ)) := ⟨zero_lt_one⟩

def fejerOperator (N:ℕ) (f:CAngle→ℂ) (x:CAngle) : ℂ :=
  ∫y,fejerAnalytic N (x-y)*f y ∂cHaar

def fejerSmoothing (N:ℕ) (f:CAngle→ℝ) (x:CAngle) : ℝ :=
  ∫y,fejerReal N (x-y)*f y ∂cHaar

def fejerPoly (N:ℕ) (f:CAngle→ℂ) : Polynomial ℂ :=
  Polynomial.C (∫y,f y ∂cHaar) +
    ∑i∈Finset.range N,∑j∈Finset.range i,
      Polynomial.monomial (i-j) ((2/(N:ℂ))*∫y,conj (circPhase y^(i-j))*f y ∂cHaar)

lemma boundedInput_integrable {f:CAngle→ℂ} (hf:BoundedInput f) :
    Integrable f cHaar := by
  obtain ⟨hm,C,hC⟩:=hf
  exact Integrable.of_bound hm.aestronglyMeasurable C (ae_of_all _ hC)

lemma phaseCoeff_integrable {f:CAngle→ℂ} (hf:BoundedInput f) (m:ℕ) :
    Integrable (fun y=>conj (circPhase y^m)*f y) cHaar := by
  obtain ⟨hm,C,hC⟩:=hf
  refine Integrable.of_bound (((continuous_conj.comp (circPhase_cont.pow m)).measurable.mul hm).aestronglyMeasurable) C (ae_of_all _ fun y=>?_ )
  simpa [norm_mul,norm_conj,norm_pow,circPhase_norm] using hC y

lemma fejerOperator_integrable {f:CAngle→ℂ} (hf:BoundedInput f) (N:ℕ) (x:CAngle) :
    Integrable (fun y=>fejerAnalytic N (x-y)*f y) cHaar := by
  obtain ⟨hm,C,hC⟩:=hf
  obtain ⟨D,hD⟩:=(isCompact_range ((fejerAnalytic_cont N).norm)).isBounded.bddAbove
  refine Integrable.of_bound ((((fejerAnalytic_cont N).comp (continuous_const.sub continuous_id)).measurable.mul hm).aestronglyMeasurable) (max D 0*max C 0) (ae_of_all _ fun y=>?_ )
  rw [norm_mul]
  exact mul_le_mul ((hD ⟨x-y,rfl⟩).trans (le_max_left _ _)) ((hC y).trans (le_max_left _ _))
    (norm_nonneg _) (le_max_right _ _)

set_option maxHeartbeats 1800000 in
lemma fejerOperator_polynomial {f:CAngle→ℂ} (hf:BoundedInput f) {N:ℕ} (hN:0<N) :
    fejerOperator N f=polyBoundary (fejerPoly N f) := by
  funext x
  have hN':(N:ℂ)≠0:=by exact_mod_cast hN.ne'
  have he:∀y,fejerAnalytic N (x-y)*f y =
      f y + ∑i∈Finset.range N,∑j∈Finset.range i,
        ((2/(N:ℂ))*circPhase x^(i-j))*(conj (circPhase y^(i-j))*f y):=by
    intro y
    rw [fejerAnalytic_sub]
    simp_rw [div_eq_mul_inv,add_mul,Finset.mul_sum,Finset.sum_mul]
    field_simp [hN'] <;> ring
  unfold fejerOperator
  simp_rw [he]
  have hInt:∀ i j,Integrable (fun y=>((2/(N:ℂ))*circPhase x^(i-j))*
       (conj (circPhase y^(i-j))*f y)) cHaar := fun i j=>(phaseCoeff_integrable hf _).const_mul _
  rw [integral_add (boundedInput_integrable hf) (integrable_finsetSum _ fun i _=>
    integrable_finsetSum _ fun j _=>hInt i j),integral_finsetSum _ (fun i _=>integrable_finsetSum _ fun j _=>hInt i j)]
  simp_rw [integral_finsetSum _ (fun j _=>hInt _ j),integral_const_mul]
  simp only [polyBoundary,fejerPoly,Polynomial.eval_add,Polynomial.eval_C,Polynomial.eval_finsetSum,
    Polynomial.eval_monomial]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  ring

lemma fejerOperator_add (N:ℕ) (f g:CAngle→ℂ) (hf:BoundedInput f) (hg:BoundedInput g) :
    fejerOperator N (f+g)=fejerOperator N f+fejerOperator N g:=by
  funext x
  simp only [fejerOperator,Pi.add_apply,mul_add]
  exact integral_add (fejerOperator_integrable hf N x) (fejerOperator_integrable hg N x)

lemma fejerOperator_mul (N:ℕ) (c:ℂ) (f:CAngle→ℂ) :
    fejerOperator N (c • f)=c • fejerOperator N f:=by
  funext x
  simp only [fejerOperator,Pi.smul_apply,smul_eq_mul]
  simp_rw [mul_left_comm _ c,integral_const_mul]

lemma fejerOperator_bound {N:ℕ} (hN:0<N) {f:CAngle→ℂ} (hf:BoundedInput f) :
    BoundedInput (fejerOperator N f):=by
  rw [fejerOperator_polynomial hf hN]
  have h:=polyBoundary_cont (fejerPoly N f)
  obtain ⟨C,hC⟩:=(isCompact_range h.norm).isBounded.bddAbove
  exact ⟨h.measurable,C,fun x=>hC ⟨x,rfl⟩⟩

lemma real_boundedInput {f:CAngle→ℝ} (hm:Measurable f) {C:ℝ} (hC:∀x,|f x|≤C):
    BoundedInput (fun x=>(f x:ℂ)):=⟨Complex.continuous_ofReal.measurable.comp hm,
       C,fun x=>by simpa [Complex.norm_real,Real.norm_eq_abs] using hC x⟩

lemma fejerPoly_real_at_zero {N:ℕ} {f:CAngle→ℝ} (hm:Measurable f) {C:ℝ}
    (hC:∀x,|f x|≤C):
    (fejerPoly N (fun x=>(f x:ℂ)) |>.eval 0).im=0:=by
  have hI:=boundedInput_integrable (real_boundedInput hm hC)
  have hZero:∀i∈Finset.range N,∀j∈Finset.range i,(0:ℂ)^(i-j)=0:=by
    intro i hi j hj
    exact zero_pow (by have := Finset.mem_range.mp hj; omega)
  simp only [fejerPoly,Polynomial.eval_add,Polynomial.eval_C,Polynomial.eval_finsetSum,Polynomial.eval_monomial]
  have hSum : (∑i∈Finset.range N,∑j∈Finset.range i,
      ((2/(N:ℂ))*∫y,conj (circPhase y^(i-j))*(f y:ℂ) ∂cHaar)*(0:ℂ)^(i-j)) = 0 :=
    Finset.sum_eq_zero (fun i hi=>Finset.sum_eq_zero (fun j hj=>by rw [hZero i hi j hj,mul_zero]))
  rw [hSum,add_zero]
  have hIm : (∫y,(f y:ℂ).im ∂cHaar) = (∫y,(f y:ℂ) ∂cHaar).im := integral_im hI
  rw [←hIm]
  simp

lemma fejerOperator_real_part {N:ℕ} {f:CAngle→ℝ} (hf:Measurable f)
    {C:ℝ} (hC:∀x,|f x|≤C) (x:CAngle):
    (fejerOperator N (fun y=>(f y:ℂ)) x).re=fejerSmoothing N f x:=by
  unfold fejerOperator fejerSmoothing
  have hRe : (∫y,(fejerAnalytic N (x-y)*(f y:ℂ)).re ∂cHaar) =
      (∫y,fejerAnalytic N (x-y)*(f y:ℂ) ∂cHaar).re :=
    integral_re (fejerOperator_integrable (real_boundedInput hf hC) N x)
  change (∫y,fejerAnalytic N (x-y)*(f y:ℂ) ∂cHaar).re=_
  rw [←hRe]
  apply integral_congr_ae
  filter_upwards with y
  rw [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,fejer_real_part]

lemma fejerSmoothing_kernel_mass {N:ℕ} (hN:0<N) (x:CAngle):
    (∫y,fejerReal N (x-y) ∂cHaar)=1:=by
  rw [show (fun y:CAngle=>fejerReal N (x-y))=fun y=>fejerReal N (x+ -y) by funext y;rw [sub_eq_add_neg]]
  calc
    _=(∫y,fejerReal N (x+y) ∂cHaar):=integral_neg_eq_self (fun y=>fejerReal N (x+y)) cHaar
    _=1:=by rw [integral_add_left_eq_self,fejerReal_mass hN]

def fejerDensity (N:ℕ) (x:CAngle) (y:CAngle) : ℝ≥0 :=
  ⟨fejerReal N (x-y),fejerReal_nonneg N _⟩

lemma fejerDensity_measurable (N:ℕ) (x:CAngle) : Measurable (fejerDensity N x):=
  by
    have h : Measurable (fun y:CAngle=>fejerReal N (x-y)) :=
      ((fejerReal_cont N).comp (continuous_const.sub continuous_id)).measurable
    exact measurable_coe_nnreal_real_iff.mp (show Measurable (fun y=>((fejerDensity N x y:ℝ≥0):ℝ)) from h)

lemma fejerDensity_prob {N:ℕ} (hN:0<N) (x:CAngle):
    IsProbabilityMeasure (cHaar.withDensity (fun y=>fejerDensity N x y)) := by
  constructor
  rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
  have hEq : ∀y, ((fejerDensity N x y:ℝ≥0):ℝ≥0∞)=ENNReal.ofReal (fejerReal N (x-y)) :=
    fun y=>(ENNReal.ofReal_eq_coe_nnreal (fejerReal_nonneg N (x-y))).symm
  simp_rw [hEq]
  have hC : Continuous (fun y:CAngle=>fejerReal N (x-y)) :=
    ((fejerReal_cont N).comp (continuous_const.sub continuous_id))
  have hInt : Integrable (fun y:CAngle=>fejerReal N (x-y)) cHaar :=
    hC.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [←ofReal_integral_eq_lintegral_ofReal hInt
    (ae_of_all _ fun y=>fejerReal_nonneg N _),fejerSmoothing_kernel_mass hN,ENNReal.ofReal_one]

/-- The actual positive Fejér convolution contracts real L^q moments. -/
theorem fejerSmoothing_moment {N:ℕ} (hN:0<N) {f:CAngle→ℝ}
    (hf:Measurable f) {C:ℝ} (hC:∀x,|f x|≤C) {q:ℕ} (hq:1≤q) :
    (∫x,|fejerSmoothing N f x|^q ∂cHaar)≤∫x,|f x|^q ∂cHaar:=by
  have hC0:0≤C:=(abs_nonneg (f 0)).trans (hC 0)
  have hJ:∀x,|fejerSmoothing N f x|^q≤
      ∫y,fejerReal N (x-y)*|f y|^q ∂cHaar:=by
    intro x
    let μ:=cHaar.withDensity (fun y=>fejerDensity N x y)
    letI : IsProbabilityMeasure μ:=fejerDensity_prob hN x
    have h1:Integrable f μ:=Integrable.of_bound hf.aestronglyMeasurable C (ae_of_all _ fun y=>by simpa [Real.norm_eq_abs] using hC y)
    have h2:Integrable (fun y=>|f y|) μ:=h1.norm
    have h3:Integrable (fun y=>|f y|^q) μ:=Integrable.of_bound ((continuous_abs.measurable.comp hf).pow_const _).aestronglyMeasurable (C^q)
      (ae_of_all _ fun y=>by
        rw [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (abs_nonneg _) _)]
        exact pow_le_pow_left₀ (abs_nonneg _) (hC y) _)
    have hh:=abs_integral_le_integral_abs (μ:=μ) (f:=f)
    have hh': |∫y,f y ∂μ|^q ≤ ∫y,|f y|^q ∂μ:=
      (pow_le_pow_left₀ (abs_nonneg _) hh _).trans
        ((convexOn_pow q).map_integral_le (by fun_prop) isClosed_Ici (ae_of_all _ fun y=>Set.mem_Ici.mpr (abs_nonneg _)) h2 h3)
    have hMeas:=fejerDensity_measurable N x
    change |∫y,f y ∂cHaar.withDensity (fun y=>((fejerDensity N x y:ℝ≥0):ℝ≥0∞))|^q ≤
      ∫y,|f y|^q ∂cHaar.withDensity (fun y=>((fejerDensity N x y:ℝ≥0):ℝ≥0∞)) at hh'
    rw [integral_withDensity_eq_integral_smul hMeas f,integral_withDensity_eq_integral_smul hMeas (fun y=>|f y|^q)] at hh'
    change |∫y,fejerReal N (x-y)*f y ∂cHaar|^q ≤
      ∫y,fejerReal N (x-y)*|f y|^q ∂cHaar at hh'
    exact hh' 
  have hProd : Integrable (fun w:CAngle×CAngle=>fejerReal N (w.1-w.2)*|f w.2|^q) (cHaar.prod cHaar):=by
    obtain ⟨D,hD⟩:=(isCompact_range (fejerReal_cont N).norm).isBounded.bddAbove
    have hK : Measurable (fun w:CAngle×CAngle=>fejerReal N (w.1-w.2)) :=
      ((fejerReal_cont N).comp (continuous_fst.sub continuous_snd)).measurable
    have hM : Measurable (fun w:CAngle×CAngle=>|f w.2|^q) :=
      ((continuous_abs.measurable.comp hf).pow_const _).comp measurable_snd
    refine Integrable.of_bound (hK.mul hM).aestronglyMeasurable (max D 0*C^q) (ae_of_all _ fun w=>?_ )
    rw [norm_mul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (fejerReal_nonneg N _),
      abs_of_nonneg (pow_nonneg (abs_nonneg _) _)]
    apply mul_le_mul
    · exact (by simpa [Real.norm_eq_abs,abs_of_nonneg (fejerReal_nonneg N _)] using hD ⟨w.1-w.2,rfl⟩ :
        fejerReal N (w.1-w.2)≤D).trans (le_max_left _ _)
    · exact pow_le_pow_left₀ (abs_nonneg _) (hC w.2) _
    · positivity
    · positivity
  have hIn:Integrable (fun x=>|fejerSmoothing N f x|^q) cHaar:=by
    have he : fejerSmoothing N f = fun x=>(fejerOperator N (fun y=>(f y:ℂ)) x).re :=
      funext (fun x=>(fejerOperator_real_part hf hC x).symm)
    rw [he,fejerOperator_polynomial (real_boundedInput hf hC) hN]
    exact (((continuous_re.comp (polyBoundary_cont _)).abs).pow _).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  calc
    _≤∫x,∫y,fejerReal N (x-y)*|f y|^q ∂cHaar ∂cHaar :=
      integral_mono hIn hProd.integral_prod_left hJ
    _=∫y,∫x,fejerReal N (x-y)*|f y|^q ∂cHaar ∂cHaar :=
      integral_integral_swap hProd
    _=_:=by
      apply integral_congr_ae
      filter_upwards with y
      rw [integral_mul_const,integral_sub_right_eq_self,fejerReal_mass hN,one_mul]

end
end R466.CD

/- Original exact body: ActualCDFejerProjectionBound.lean, source SHA256 0b4092c5938ae2f4ea6e35d8f37dad732750e7bc0bdcf03aa2f181656ca9567b. -/

/-! Full real-exponent upper bounds for actual finite analytic Fejér
projections in the range 2≤p<∞ sufficient for the negative Carleson
example. Exponents 1≤p<2 are then handled using the literal square of
the analytic test function (embed at p would imply embed at 2p). -/
namespace R466.CD
noncomputable section
open Classical Complex MeasureTheory Set
open scoped BigOperators ComplexConjugate ENNReal
local instance : Fact (0<(1:ℝ)) := ⟨zero_lt_one⟩

lemma sum_pow_two_factor {a b:ℝ} (ha:0≤a) (hb:0≤b) (q:ℕ) :
    (a+b)^q≤(2:ℝ)^q*(a^q+b^q):=by
  rcases le_total a b with hab|hba
  · calc
      _≤(2*b)^q:=pow_le_pow_left₀ (by positivity) (by linarith) _
      _≤_:=by rw [mul_pow]; exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (pow_nonneg ha _)) (by positivity)
  · calc
      _≤(2*a)^q:=pow_le_pow_left₀ (by positivity) (by linarith) _
      _≤_:=by rw [mul_pow]; exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (pow_nonneg hb _)) (by positivity)

theorem fejerOperator_even_real (m:ℕ) (hm:0<m):
    ∃K:ℝ,0<K ∧ ∀N>0,∀f:CAngle→ℝ,Measurable f→
      (∃C:ℝ,∀x,|f x|≤C)→
      (∫x,‖fejerOperator N (fun y=>(f y:ℂ)) x‖^(2*m) ∂cHaar) ≤
        K*(∫x,|f x|^(2*m) ∂cHaar):=by
  obtain ⟨K,hK,hPoly⟩:=actual_even_conjugate_bound m hm
  refine ⟨K,hK,?_⟩
  intro N hN f hf hB
  obtain ⟨C,hC⟩:=hB
  have hBound:=real_boundedInput hf hC
  rw [fejerOperator_polynomial hBound hN]
  apply (hPoly _ (fejerPoly_real_at_zero hf hC)).trans
  apply mul_le_mul_of_nonneg_left _ hK.le
  rw [←fejerOperator_polynomial hBound hN]
  simp_rw [fejerOperator_real_part hf hC]
  exact fejerSmoothing_moment hN hf hC (by omega)

theorem fejerOperator_even_complex (m:ℕ) (hm:0<m):
    ∃K:ℝ,0<K ∧ ∀N>0,∀f:CAngle→ℂ,BoundedInput f→
      (∫x,‖fejerOperator N f x‖^(2*m) ∂cHaar) ≤
        K*(∫x,‖f x‖^(2*m) ∂cHaar):=by
  obtain ⟨K,hK,hReal⟩:=fejerOperator_even_real m hm
  refine ⟨2^(2*m+1)*K,by positivity,?_⟩
  intro N hN f hf
  obtain ⟨hM,C,hC⟩:=hf
  let u:CAngle→ℝ:=fun x=>(f x).re
  let v:CAngle→ℝ:=fun x=>(f x).im
  have hu:Measurable u:=Complex.continuous_re.measurable.comp hM
  have hv:Measurable v:=Complex.continuous_im.measurable.comp hM
  have huC:∀x,|u x|≤C:=fun x=>(Complex.abs_re_le_norm _).trans (hC x)
  have hvC:∀x,|v x|≤C:=fun x=>(Complex.abs_im_le_norm _).trans (hC x)
  let U:CAngle→ℂ:=fun x=>(u x:ℂ)
  let V:CAngle→ℂ:=fun x=>(v x:ℂ)
  have hU:=real_boundedInput hu huC
  have hV:=real_boundedInput hv hvC
  have hIV:BoundedInput (Complex.I • V):=by
    refine ⟨measurable_const.mul hV.1,C,?_⟩
    intro x; simpa [V,Pi.smul_apply,smul_eq_mul,norm_mul,Complex.norm_I,Complex.norm_real,Real.norm_eq_abs] using hvC x
  have he:f=U+Complex.I • V:=by
    funext x; apply Complex.ext <;> simp [U,V,u,v,smul_eq_mul,Complex.mul_re,Complex.mul_im]
  have hSplit:fejerOperator N f=fejerOperator N U+Complex.I • fejerOperator N V:=by
    nth_rw 1 [he]
    rw [fejerOperator_add N U _ hU hIV,fejerOperator_mul]
  have hPoint:∀x,‖fejerOperator N f x‖^(2*m) ≤
      2^(2*m)*(‖fejerOperator N U x‖^(2*m)+‖fejerOperator N V x‖^(2*m)):=by
    intro x
    rw [hSplit,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    apply (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) _).trans
    rw [norm_mul,Complex.norm_I,one_mul]
    exact sum_pow_two_factor (norm_nonneg _) (norm_nonneg _) _
  have hInt (g:CAngle→ℂ) (hg:BoundedInput g):Integrable (fun x=>‖fejerOperator N g x‖^(2*m)) cHaar:=by
    simpa only [Real.rpow_natCast] using boundedInput_moment (μ:=cHaar) (fejerOperator_bound hN hg) (show 0≤((2*m:ℕ):ℝ) by positivity)
  have hF:Integrable (fun x=>‖f x‖^(2*m)) cHaar:=by
    simpa only [Real.rpow_natCast] using boundedInput_moment (μ:=cHaar) (show BoundedInput f from ⟨hM,C,hC⟩) (show 0≤((2*m:ℕ):ℝ) by positivity)
  have hRu:Integrable (fun x=>|u x|^(2*m)) cHaar:=by
    simpa only [U,Complex.norm_real,Real.norm_eq_abs,Real.rpow_natCast] using boundedInput_moment
      (μ:=cHaar) hU (show 0≤((2*m:ℕ):ℝ) by positivity)
  have hRv:Integrable (fun x=>|v x|^(2*m)) cHaar:=by
    simpa only [V,Complex.norm_real,Real.norm_eq_abs,Real.rpow_natCast] using boundedInput_moment
      (μ:=cHaar) hV (show 0≤((2*m:ℕ):ℝ) by positivity)
  have hBu:(∫x,‖fejerOperator N U x‖^(2*m) ∂cHaar)≤K*(∫x,‖f x‖^(2*m) ∂cHaar):=
    (hReal N hN u hu ⟨C,huC⟩).trans (mul_le_mul_of_nonneg_left
      (integral_mono hRu hF (fun x=>pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) _)) hK.le)
  have hBv:(∫x,‖fejerOperator N V x‖^(2*m) ∂cHaar)≤K*(∫x,‖f x‖^(2*m) ∂cHaar):=
    (hReal N hN v hv ⟨C,hvC⟩).trans (mul_le_mul_of_nonneg_left
      (integral_mono hRv hF (fun x=>pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_im_le_norm _) _)) hK.le)
  calc
    _≤∫x,2^(2*m)*(‖fejerOperator N U x‖^(2*m)+‖fejerOperator N V x‖^(2*m)) ∂cHaar:=
      integral_mono (hInt f ⟨hM,C,hC⟩) (((hInt U hU).add (hInt V hV)).const_mul _) hPoint
    _≤_:=by
      rw [integral_const_mul,integral_add (hInt U hU) (hInt V hV),pow_succ]
      nlinarith [mul_le_mul_of_nonneg_left (add_le_add hBu hBv) (show 0≤(2:ℝ)^(2*m) by positivity)]

/-- Uniform actual finite projection L^p moment for every p≥2. -/
theorem fejerOperator_real_exponent {p:ℝ} (hp:2≤p):
    ∃C:ℝ,0<C ∧ ∀N>0,∀f:CAngle→ℂ,BoundedInput f→
      (∫⁻x,ENNReal.ofReal (‖fejerOperator N f x‖^p) ∂cHaar) ≤
        ENNReal.ofReal C*∫⁻x,ENNReal.ofReal (‖f x‖^p) ∂cHaar:=by
  obtain ⟨A,hA,hA2⟩:=fejerOperator_even_complex 1 (by decide)
  have h2:∀N>0,∀f,BoundedInput f→
    (∫x,‖fejerOperator N f x‖^(2:ℝ) ∂cHaar)≤A*(∫x,‖f x‖^(2:ℝ) ∂cHaar):=by
    intro N hN f hf
    simpa [Real.rpow_two] using hA2 N hN f hf
  by_cases he:p=2
  · subst p
    refine ⟨A,hA,fun N hN f hf=>?_⟩
    rw [←ofReal_integral_eq_lintegral_ofReal (boundedInput_moment (fejerOperator_bound hN hf) (by norm_num))
          (ae_of_all _ fun x=>Real.rpow_nonneg (norm_nonneg _) _),
        ←ofReal_integral_eq_lintegral_ofReal (boundedInput_moment hf (by norm_num))
          (ae_of_all _ fun x=>Real.rpow_nonneg (norm_nonneg _) _),
        ←ENNReal.ofReal_mul hA.le]
    exact ENNReal.ofReal_le_ofReal (h2 N hN f hf)
  obtain ⟨m,hm⟩:=exists_nat_gt p
  have hm0:0<m:=by
    by_contra h
    have he : m=0:=by omega
    rw [he,Nat.cast_zero] at hm
    linarith
  have hpq:p<((2*m:ℕ):ℝ):=by push_cast; nlinarith
  obtain ⟨B,hB,hBq⟩:=fejerOperator_even_complex m hm0
  have hq:∀N>0,∀f,BoundedInput f→
    (∫x,‖fejerOperator N f x‖^((2*m:ℕ):ℝ) ∂cHaar)≤B*(∫x,‖f x‖^((2*m:ℕ):ℝ) ∂cHaar):=by
    intro N hN f hf; simpa only [Real.rpow_natCast] using hBq N hN f hf
  refine ⟨2^p*p*(A/(p-2)+B/(((2*m:ℕ):ℝ)-p)),by positivity,?_⟩
  intro N hN f hf
  exact bounded_input_interpolation cHaar cHaar (fejerOperator N) (fejerOperator_add N)
    (fun g hg=>fejerOperator_bound hN hg) (by norm_num) (lt_of_le_of_ne hp (Ne.symm he)) hpq hA.le hB.le
    (h2 N hN) (hq N hN) hf

end
end R466.CD
