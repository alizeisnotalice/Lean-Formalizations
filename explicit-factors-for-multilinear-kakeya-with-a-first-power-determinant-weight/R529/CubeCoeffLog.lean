module

public import R529.CubeLog

@[expose] public section
namespace R529
open Set MeasureTheory Filter Finset Polynomial MvPolynomial
open scoped Topology NNReal ENNReal BigOperators InnerProductSpace
noncomputable section
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false

def complexCoeffPoly {n d:ℕ}(c:CoeffSpace n d):MvPolynomial (Fin n) ℂ :=
  ∑a:Mono n d,MvPolynomial.monomial (exponents a) (c a:ℂ)

lemma complexCoeffPoly_coeff {n d:ℕ}(c:CoeffSpace n d)(a:Mono n d):
    (complexCoeffPoly c).coeff (exponents a)=(c a:ℂ):=by
  classical
  rw [complexCoeffPoly,MvPolynomial.coeff_sum]
  simp [MvPolynomial.coeff_monomial,exponents_injective.eq_iff]

lemma complexCoeffPoly_degree {n d:ℕ}(c:CoeffSpace n d):
    (complexCoeffPoly c).totalDegree≤d:=by
  unfold complexCoeffPoly
  apply MvPolynomial.totalDegree_finsetSum_le
  intro a ha
  apply (MvPolynomial.totalDegree_monomial_le _ _).trans
  rw [Finsupp.sum_fintype _ _ (fun _=>rfl)]
  exact monoExponent_sum_le a

lemma complexCoeffPoly_eval {n d:ℕ}(c:CoeffSpace n d)(x:Fin n→ℝ):
    polyEvalReal (complexCoeffPoly c) x=(inner ℝ c (evalVector n d (WithLp.toLp 2 x)):ℂ):=by
  classical
  unfold polyEvalReal complexCoeffPoly
  rw [map_sum]
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct,star_trivial,WithLp.ofLp_toLp,evalVector_apply,monomialValue,
    Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_prod,Complex.ofReal_pow]
  apply Finset.sum_congr rfl
  intro a ha
  rw [MvPolynomial.eval_monomial,Finsupp.prod_fintype _ _ (fun _=>pow_zero _)]
  simp only [exponents_apply]
  ring

lemma unit_coeff_large {n d:ℕ}(c:CoeffSpace n d)(hc:‖c‖=1):
    ∃a:Mono n d,(√(monoCount n d:ℝ))⁻¹≤|c a|:=by
  have hD:0<(monoCount n d:ℝ):=by exact_mod_cast monoCount_pos n d
  letI:Nonempty (Mono n d):=⟨constantMono n d⟩
  by_contra! h
  have hsq:(∑a:Mono n d,‖c a‖^2)<∑_:Mono n d,((√(monoCount n d:ℝ))⁻¹)^2:=by
    apply Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
    intro a ha
    rw [Real.norm_eq_abs]
    exact pow_lt_pow_left₀ (h a) (abs_nonneg _) (by norm_num)
  rw [←PiLp.norm_sq_eq_of_L2,hc,one_pow] at hsq
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,inv_pow,Real.sq_sqrt hD.le] at hsq
  change 1 < (monoCount n d:ℝ)*(monoCount n d:ℝ)⁻¹ at hsq
  rw [mul_inv_cancel₀ hD.ne'] at hsq
  exact (lt_irrefl _ hsq)

theorem cube_unit_coeff_log {n d:ℕ}(c:CoeffSpace n d)(hc:‖c‖=1)
    (a:Fin n→ℝ){s R:ℝ}(hs:0<s)(hR:0≤R)
    (ha:∀i,-R≤a i)(hb:∀i,a i+s≤R):
    (∀ᵐx ∂cubeProb a s,inner ℝ c (evalVector n d (WithLp.toLp 2 x))≠0) ∧
    Integrable (fun x=>Real.log |inner ℝ c (evalVector n d (WithLp.toLp 2 x))|) (cubeProb a s) ∧
    -(Real.log (monoCount n d:ℝ))/2-(n:ℝ)*d*logScale s R≤
      ∫x,Real.log |inner ℝ c (evalVector n d (WithLp.toLp 2 x))| ∂cubeProb a s:=by
  obtain ⟨i,hi⟩:=unit_coeff_large c hc
  have hD:0<(monoCount n d:ℝ):=by exact_mod_cast monoCount_pos n d
  have hi0:0 < |c i|:=lt_of_lt_of_le (inv_pos.mpr (Real.sqrt_pos.mpr hD)) hi
  have hic:(complexCoeffPoly c).coeff (exponents i)≠0:=by
    rw [complexCoeffPoly_coeff,Complex.ofReal_ne_zero]
    exact abs_pos.mp hi0
  obtain ⟨hNZ,hInt,hLow⟩:=cube_polynomial_log_bound n (complexCoeffPoly c) (exponents i) hic d
    (complexCoeffPoly_degree c) a hs hR ha hb
  simp_rw [complexCoeffPoly_eval,Complex.ofReal_ne_zero] at hNZ
  simp_rw [complexCoeffPoly_eval,Complex.norm_real,Real.norm_eq_abs] at hInt hLow
  rw [complexCoeffPoly_coeff,Complex.norm_real,Real.norm_eq_abs] at hLow
  have hlog:=Real.log_le_log (inv_pos.mpr (Real.sqrt_pos.mpr hD)) hi
  rw [Real.log_inv,Real.log_sqrt hD.le] at hlog
  exact ⟨hNZ,hInt,by linarith⟩

def cubeMixture {n:ℕ}{ι:Type*}[Fintype ι](a:ι→Fin n→ℝ)(w:ι→ℝ)(s:ℝ):Measure (Fin n→ℝ) :=
  ∑i,ENNReal.ofReal (w i) • cubeProb (a i) s

lemma cubeMixture_probability {n:ℕ}{ι:Type*}[Fintype ι](a:ι→Fin n→ℝ)(w:ι→ℝ){s:ℝ}
    (hs:0<s)(hw:∀i,0≤w i)(hw1:∑i,w i=1):IsProbabilityMeasure (cubeMixture a w s):=by
  letI (i:ι):IsProbabilityMeasure (cubeProb (a i) s):=cubeProb_probability _ hs
  constructor
  simp only [cubeMixture,Measure.finsetSum_apply,smul_apply,measure_univ,smul_eq_mul,mul_one]
  rw [←ENNReal.ofReal_sum_of_nonneg (fun i _=>hw i),hw1,ENNReal.ofReal_one]

lemma cubeMixture_integrable {n:ℕ}{ι:Type*}[Fintype ι](a:ι→Fin n→ℝ)(w:ι→ℝ)(s:ℝ)
    {f:(Fin n→ℝ)→ℝ}(h:∀i,Integrable f (cubeProb (a i) s)):Integrable f (cubeMixture a w s):=by
  unfold cubeMixture
  apply integrable_finsetSum_measure.mpr
  intro i hi
  exact (h i).smul_measure ENNReal.ofReal_ne_top

lemma cubeMixture_integral {n:ℕ}{ι:Type*}[Fintype ι](a:ι→Fin n→ℝ)(w:ι→ℝ)(s:ℝ)(hw:∀i,0≤w i)
    {f:(Fin n→ℝ)→ℝ}(h:∀i,Integrable f (cubeProb (a i) s)):
    (∫x,f x ∂cubeMixture a w s)=∑i,w i*(∫x,f x ∂cubeProb (a i) s):=by
  unfold cubeMixture
  rw [integral_finsetSum_measure (fun i hi=>(h i).smul_measure ENNReal.ofReal_ne_top)]
  apply Finset.sum_congr rfl
  intro i hi
  rw [integral_smul_measure,ENNReal.toReal_ofReal (hw i)]
  rfl

theorem cubeMixture_unit_coeff_log {n d:ℕ}{ι:Type*}[Fintype ι](c:CoeffSpace n d)(hc:‖c‖=1)
    (a:ι→Fin n→ℝ)(w:ι→ℝ){s R:ℝ}(hs:0<s)(hR:0≤R)(hw:∀i,0≤w i)(hw1:∑i,w i=1)
    (ha:∀i j,-R≤a i j)(hb:∀i j,a i j+s≤R):
    (∀ᵐx ∂cubeMixture a w s,inner ℝ c (evalVector n d (WithLp.toLp 2 x))≠0) ∧
    Integrable (fun x=>Real.log |inner ℝ c (evalVector n d (WithLp.toLp 2 x))|) (cubeMixture a w s) ∧
    -(Real.log (monoCount n d:ℝ))/2-(n:ℝ)*d*logScale s R≤
      ∫x,Real.log |inner ℝ c (evalVector n d (WithLp.toLp 2 x))| ∂cubeMixture a w s:=by
  have H(i:ι):=cube_unit_coeff_log c hc (a i) hs hR (ha i) (hb i)
  refine ⟨?_,cubeMixture_integrable a w s (fun i=>(H i).2.1),?_⟩
  · unfold cubeMixture
    rw [ae_finsetSum_measure_iff]
    intro i hi
    exact (H i).1.filter_mono (Measure.ae_smul_measure_le _)
  · rw [cubeMixture_integral a w s hw (fun i=>(H i).2.1)]
    let K:=-(Real.log (monoCount n d:ℝ))/2-(n:ℝ)*d*logScale s R
    have h:=Finset.sum_le_sum (s:=Finset.univ) (fun i hi=>mul_le_mul_of_nonneg_left (H i).2.2 (hw i))
    change (∑i,w i*K)≤_ at h
    rwa [←Finset.sum_mul,hw1,one_mul] at h

end
end R529
