module
public import R532.ActualAnnularGraphBroad

@[expose] public section
namespace R532
open Set MeasureTheory Filter
open scoped ENNReal NNReal
noncomputable section

/-- Both lower moments of the true broad cubic integral, with the
physical output mass at the correct power. -/
theorem annular_broad_holder {X:Type*}[MeasurableSpace X](μ:Measure X)[IsFiniteMeasure μ]
    (F:X→ℝ)(hF:Measurable F)(h0:∀x,0≤F x)(B:ℝ)(hB:∀x,F x≤B)(hB0:0≤B):
    (∫x,F x∂μ)≤(μ.real univ)^(2/3:ℝ)*(∫x,F x^3∂μ)^(1/3:ℝ) ∧
    (∫x,F x^2∂μ)≤(μ.real univ)^(1/3:ℝ)*(∫x,F x^3∂μ)^(2/3:ℝ):=by
  have hF3:MemLp F (ENNReal.ofReal 3) μ:=(memLp_const B).mono' hF.aestronglyMeasurable (ae_of_all _ fun x=>by rw[Real.norm_eq_abs,abs_of_nonneg (h0 x)];exact hB x)
  have hF2:MemLp (fun x=>F x^2) (ENNReal.ofReal (3/2)) μ:=(memLp_const (B^2)).mono' (show Measurable (fun x=>F x^2) from hF.pow_const 2).aestronglyMeasurable
    (ae_of_all _ fun x=>by rw[Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)];exact pow_le_pow_left₀ (h0 x) (hB x) _)
  have h1:MemLp (fun _:X=>(1:ℝ)) (ENNReal.ofReal (3/2)) μ:=memLp_const _
  have h1':MemLp (fun _:X=>(1:ℝ)) (ENNReal.ofReal 3) μ:=memLp_const _
  have H:=integral_mul_norm_le_Lp_mul_Lq (p:=3) (q:=3/2) (by norm_num [Real.holderConjugate_iff]) hF3 h1
  have H':=integral_mul_norm_le_Lp_mul_Lq (p:=3/2) (q:=3) (by norm_num [Real.holderConjugate_iff]) hF2 h1'
  simp_rw [Real.norm_eq_abs,abs_of_nonneg (h0 _),abs_one, mul_one, Real.rpow_ofNat,Real.one_rpow,integral_const,smul_eq_mul] at H
  have he:(1:ℝ)/(3/2)=2/3:=by norm_num
  rw[he] at H
  simp_rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg (F _)),abs_one,mul_one,Real.one_rpow,integral_const,smul_eq_mul] at H'
  rw[he] at H'
  have hp:∀x,(F x^2)^(3/2:ℝ)=F x^3:=by
    intro x
    rw[←Real.rpow_natCast_mul (h0 x)]
    norm_num
  simp_rw [hp] at H'
  exact ⟨by simpa only [one_mul,mul_comm] using H,by simpa only [one_mul,mul_comm] using H'⟩
end
end R532
