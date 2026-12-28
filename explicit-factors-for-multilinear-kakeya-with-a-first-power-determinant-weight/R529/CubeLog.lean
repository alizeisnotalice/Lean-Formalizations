module

public import R529.CubeMeasure
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section
namespace R529
open Set MeasureTheory Filter Finset Polynomial MvPolynomial
open scoped Topology NNReal ENNReal BigOperators
noncomputable section
set_option maxHeartbeats 4000000
set_option linter.unusedSectionVars false

def logScale (s R:ℝ):ℝ:=Real.log (6*Real.exp 2*(1+R+s)/s)

lemma logScale_nonneg {s R:ℝ}(hs:0<s)(hR:0≤R):0≤logScale s R:=by
  apply Real.log_nonneg
  apply (le_div_iff₀ hs).mpr
  have hE:1≤Real.exp 2:=Real.one_le_exp (by norm_num)
  nlinarith

lemma lineMeasure_polynomial_log_bound (p:ℂ[X])(j d:ℕ)(hp:p.coeff j≠0)(hd:p.natDegree≤d)
    {a s R:ℝ}(hs:0<s)(hR:0≤R)(ha:-R≤a)(hb:a+s≤R):
    Integrable (fun t:ℝ=>Real.log ‖p.eval (t:ℂ)‖) (lineMeasure a s) ∧
    Real.log ‖p.coeff j‖-(d:ℝ)*logScale s R≤
      ∫t,Real.log ‖p.eval (t:ℂ)‖ ∂lineMeasure a s:=by
  obtain ⟨hI,hB⟩:=complex_polynomial_log_bound p j d hp hd hs hR ha hb
  refine ⟨lineMeasure_integrable hs hI,?_⟩
  rw [lineMeasure_integral hs]
  change s*(Real.log ‖p.coeff j‖-(d:ℝ)*logScale s R)≤_ at hB
  have H:=mul_le_mul_of_nonneg_left hB (inv_nonneg.mpr hs.le)
  rwa [←mul_assoc,inv_mul_cancel₀ hs.ne',one_mul] at H

lemma cubeSplit_apply {n:ℕ}(z:ℝ×(Fin n→ℝ)):
    (MeasurableEquiv.piFinSuccAbove (fun _:Fin (n+1)=>ℝ) 0).symm z=Fin.cons z.1 z.2:=by
  change @Fin.insertNth n (fun _=>ℝ) 0 z.1 z.2=_
  exact Fin.insertNth_zero' _ _

/-- Actual induction through each coordinate, including integrability (not a
formal equality of potentially undefined logarithmic integrals). -/
theorem cube_polynomial_log_bound (n:ℕ)(p:MvPolynomial (Fin n) ℂ)
    (m:Fin n→₀ℕ)(hp:p.coeff m≠0)(d:ℕ)(hd:p.totalDegree≤d)
    (a:Fin n→ℝ){s R:ℝ}(hs:0<s)(hR:0≤R)
    (ha:∀i,-R≤a i)(hb:∀i,a i+s≤R):
    (∀ᵐ x ∂cubeProb a s,polyEvalReal p x≠0) ∧
    Integrable (fun x=>Real.log ‖polyEvalReal p x‖) (cubeProb a s) ∧
    Real.log ‖p.coeff m‖-(n:ℝ)*d*logScale s R≤
      ∫x,Real.log ‖polyEvalReal p x‖ ∂cubeProb a s:=by
  induction n with
  | zero =>
      letI:=cubeProb_probability a hs
      have hm:m=0:=by ext i;exact Fin.elim0 i
      subst m
      have he (x:Fin 0→ℝ):polyEvalReal p x=p.coeff 0:=by
        unfold polyEvalReal
        conv_lhs => rw [p.eq_C_of_isEmpty]
        simp
      simp_rw [he]
      simp [hp,integrable_const]
  | succ n ih =>
      let q:=((MvPolynomial.finSuccEquiv ℂ n p).coeff (m 0))
      have hq:q.coeff m.tail=p.coeff m:=by
        unfold q
        rw [MvPolynomial.finSuccEquiv_coeff_coeff,Finsupp.cons_tail]
      have hq0:q.coeff m.tail≠0:=hq ▸ hp
      have hqn:q≠0:=fun h=>hq0 (by simp [h])
      have hqd:q.totalDegree≤d:=
        le_trans (Nat.le_add_right _ _) ((MvPolynomial.totalDegree_coeff_finSuccEquiv_add_le p (m 0) hqn).trans hd)
      let b:Fin n→ℝ:=fun i=>a i.succ
      let μ:=lineMeasure (a 0) s
      let ν:=cubeProb b s
      letI:IsProbabilityMeasure μ:=lineMeasure_probability _ hs
      letI:IsProbabilityMeasure ν:=cubeProb_probability _ hs
      letI:IsProbabilityMeasure (cubeProb a s):=cubeProb_probability _ hs
      obtain ⟨hNZ,hInt,hLow⟩:=ih q m.tail hq0 hqd b (fun i=>ha i.succ) (fun i=>hb i.succ)
      let e:ℝ×(Fin n→ℝ)≃ᵐ(Fin (n+1)→ℝ):=(MeasurableEquiv.piFinSuccAbove (fun _=>ℝ) 0).symm
      have hP:MeasurePreserving e (μ.prod ν) (cubeProb a s):=cubeProb_succ_preserving a hs
      let f:ℝ×(Fin n→ℝ)→ℝ:=fun z=>Real.log ‖polyEvalReal p (e z)‖
      have hfMeas:Measurable f:=(polyEvalReal_log_measurable p).comp e.measurable
      have hEval (t:ℝ)(x:Fin n→ℝ):polyEvalReal p (e (t,x))=(specializeHead p x).eval (t:ℂ):=by
        rw [cubeSplit_apply,specializeHead_eval]
      have hSlices:∀ᵐ x ∂ν,
          (∀ᵐ t ∂μ,polyEvalReal p (e (t,x))≠0) ∧
          Integrable (fun t=>f (t,x)) μ ∧
          Real.log ‖polyEvalReal q x‖-(d:ℝ)*logScale s R≤∫t,f (t,x) ∂μ:=by
        filter_upwards [hNZ] with x hx
        have hCoeff:(specializeHead p x).coeff (m 0)=polyEvalReal q x:=specializeHead_coeff _ _ _
        have hpC:(specializeHead p x).coeff (m 0)≠0:=hCoeff ▸ hx
        have hpN:specializeHead p x≠0:=fun h=>hpC (by simp [h])
        obtain ⟨h'1,h'2⟩:=lineMeasure_polynomial_log_bound (specializeHead p x) (m 0) d hpC
          ((specializeHead_degree p x).trans hd) hs hR (ha 0) (hb 0)
        rw [hCoeff] at h'2
        refine ⟨?_,?_,?_⟩
        · filter_upwards [lineMeasure_polynomial_nonzero (a:=a 0) (s:=s) hpN] with t ht
          rwa [hEval]
        · unfold f
          simp_rw [hEval]
          exact h'1
        · unfold f
          simp_rw [hEval]
          exact h'2
      have hNonZeroProd:∀ᵐ z ∂μ.prod ν,polyEvalReal p (e z)≠0:=by
        have hS:MeasurableSet {z:ℝ×(Fin n→ℝ)|polyEvalReal p (e z)≠0}:=
          ((polyEvalReal_continuous p).measurable.comp e.measurable) (measurableSet_singleton (0:ℂ)).compl
        apply (Measure.ae_prod_iff_ae_ae hS).mpr
        apply (Measure.ae_ae_comm hS).mpr
        exact hSlices.mono fun _ hx=>hx.1
      have hNonZero:∀ᵐ z ∂cubeProb a s,polyEvalReal p z≠0:=by
        rw [←hP.map_eq,ae_map_iff e.measurable.aemeasurable]
        · exact hNonZeroProd
        · exact (polyEvalReal_continuous p).measurable (measurableSet_singleton (0:ℂ)).compl
      obtain ⟨M,hM,hB⟩:=box_polynomial_log_upper p a hs
      have hNormInt:Integrable (fun x=>∫ t,‖f (t,x)‖ ∂μ) ν:=by
        let g: (Fin n→ℝ)→ℝ:=fun x=>2*M+(d:ℝ)*logScale s R-Real.log ‖polyEvalReal q x‖
        have hg:Integrable g ν:=(integrable_const _).sub hInt
        apply hg.mono' (hfMeas.norm.stronglyMeasurable.integral_prod_left').aestronglyMeasurable
        filter_upwards [hSlices,cubeProb_ae_box b hs] with x hx hxb
        have hpoint:∀ᵐ t ∂μ,‖f (t,x)‖≤2*M-f (t,x):=by
          filter_upwards [lineMeasure_ae_interval (a:=a 0) (s:=s)] with t ht
          have hval:f (t,x)≤M:=by
            apply hB
            rw [cubeSplit_apply]
            intro i
            refine Fin.cases ?_ (fun i=>?_) i
            · exact ⟨ht.1.le,ht.2⟩
            · exact ⟨(hxb i).1.le,(hxb i).2⟩
          rw [Real.norm_eq_abs]
          exact abs_le.mpr ⟨by linarith,by linarith⟩
        have hI:=hx.2.1
        have hIntNorm: (∫t,‖f (t,x)‖ ∂μ)≤∫t,2*M-f (t,x) ∂μ:=
          integral_mono_ae hI.norm ((integrable_const _).sub hI) hpoint
        rw [integral_sub (integrable_const _) hI,integral_const] at hIntNorm
        simp only [measureReal_def,measure_univ,ENNReal.toReal_one,one_smul] at hIntNorm
        have hNN:0≤∫ t,‖f (t,x)‖ ∂μ:=integral_nonneg (fun _=>norm_nonneg _)
        rw [Real.norm_eq_abs,abs_of_nonneg hNN]
        unfold g
        linarith [hx.2.2]
      have hProd:Integrable f (μ.prod ν):=
        (integrable_prod_iff' hfMeas.aestronglyMeasurable).mpr
          ⟨hSlices.mono fun _ hx=>hx.2.1,hNormInt⟩
      have hGlobal:Integrable (fun z=>Real.log ‖polyEvalReal p z‖) (cubeProb a s):=
        (hP.integrable_comp_emb e.measurableEmbedding).mp hProd
      refine ⟨hNonZero,hGlobal,?_⟩
      have hIter: (∫z,Real.log ‖polyEvalReal p z‖ ∂cubeProb a s)=∫x,∫t,f (t,x) ∂μ ∂ν:=by
        rw [←hP.integral_comp' (fun z=>Real.log ‖polyEvalReal p z‖)]
        exact integral_prod_symm _ hProd
      rw [hIter]
      have hLowerInt:Integrable (fun x=>Real.log ‖polyEvalReal q x‖-(d:ℝ)*logScale s R) ν:=
        hInt.sub (integrable_const _)
      have hTwo:=integral_mono_ae hLowerInt hProd.integral_prod_right (hSlices.mono fun _ hx=>hx.2.2)
      rw [integral_sub hInt (integrable_const _),integral_const,measureReal_def,measure_univ,ENNReal.toReal_one,one_smul] at hTwo
      rw [hq] at hLow
      push_cast
      linarith

end
end R529
