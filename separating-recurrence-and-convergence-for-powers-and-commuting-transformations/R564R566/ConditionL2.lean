module
public import R564R566.ComplexCondition
@[expose] public section
noncomputable section
open scoped BigOperators ENNReal
open Finset MeasureTheory
namespace PTZ.R564R566

variable {A Ω:Type*} [Fintype A] [MeasurableSpace Ω] {μ:Measure Ω} [IsProbabilityMeasure μ] {p:ℕ} [Fact p.Prime]

def conditionDiff (w:PMF A) (ℓ:A→ZMod p) (b:ZMod p) (ψ:A→Ω→ℂ) (x:Ω) : ℂ :=
  conditionedExpectC w ℓ b (fun a=>ψ a x)-pmfExpectC w (fun a=>ψ a x)

theorem restricted_norm_mass (w:PMF A) (ℓ:A→ZMod p) (b:ZMod p) (F:A→ℂ) (hF:∀a,‖F a‖≤1) :
    ‖labelRestrictedC w ℓ b F‖≤labelRestricted w ℓ b (fun _=>1) := by
  classical
  unfold labelRestrictedC pmfExpectC labelRestricted pmfExpectR
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_mul,Complex.norm_real,Real.norm_of_nonneg ENNReal.toReal_nonneg]
  apply sum_le_sum; intro x hx
  apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
  split_ifs <;> simp_all

theorem conditionDiff_norm_le_two (w:PMF A) (ℓ:A→ZMod p) (b:ZMod p) (ψ:A→Ω→ℂ) (hψ:∀a x,‖ψ a x‖≤1)
    (hm:0 < labelRestricted w ℓ b (fun _=>1)) (x:Ω) : ‖conditionDiff w ℓ b ψ x‖≤2 := by
  unfold conditionDiff conditionedExpectC
  have h1 := restricted_norm_mass w ℓ b (fun a=>ψ a x) (fun a=>hψ _ _)
  have h2 := pmfExpectC_norm_le_one w (fun a=>ψ a x) (fun a=>hψ _ _)
  refine (norm_sub_le _ _).trans ?_
  rw [norm_div,Complex.norm_real,Real.norm_of_nonneg hm.le]
  have h3 := (div_le_iff₀ hm).mpr (by simpa using h1 : ‖labelRestrictedC w ℓ b (fun a=>ψ a x)‖≤1*labelRestricted w ℓ b (fun _=>1))
  linarith

theorem conditionDiff_measurable (w:PMF A) (ℓ:A→ZMod p) (b:ZMod p) (ψ:A→Ω→ℂ) (hψ:∀a,Measurable (ψ a)) :
    Measurable (conditionDiff w ℓ b ψ) := by
  classical
  unfold conditionDiff conditionedExpectC labelRestrictedC pmfExpectC
  apply Measurable.sub
  · apply Measurable.div_const
    apply Finset.measurable_sum; intro a ha
    apply Measurable.const_mul
    by_cases hh:ℓ a=b
    · simp only [if_pos hh]; exact hψ _
    · simp only [if_neg hh]; exact measurable_const
  · apply Finset.measurable_sum; intro a ha
    exact (hψ _).const_mul _

def phaseTest (D:Ω→ℂ) (x:Ω) : ℂ := if D x=0 then 0 else star (D x)/(‖D x‖:ℂ)

theorem phaseTest_measurable (D:Ω→ℂ) (hD:Measurable D) : Measurable (phaseTest D) := by
  unfold phaseTest
  exact Measurable.ite (hD (measurableSet_singleton 0)) measurable_const ((Complex.continuous_conj.measurable.comp hD).div ((Complex.continuous_ofReal.measurable).comp hD.norm))

theorem phaseTest_norm (D:Ω→ℂ) (x:Ω) : ‖phaseTest D x‖≤1 := by
  unfold phaseTest
  split_ifs with h
  · simp
  · rw [norm_div,norm_star,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _),div_self (norm_ne_zero_iff.mpr h)]

theorem phaseTest_mul (D:Ω→ℂ) (x:Ω) : phaseTest D x*D x=(‖D x‖:ℂ) := by
  unfold phaseTest
  split_ifs with h
  · simp [h]
  · have h0:‖D x‖≠0 := norm_ne_zero_iff.mpr h
    have hc : (‖D x‖:ℂ)≠0 := by exact_mod_cast h0
    rw [div_mul_eq_mul_div,mul_comm (star (D x)) (D x)]
    change D x * (starRingEnd ℂ) (D x) / (‖D x‖:ℂ) = _
    rw [Complex.mul_conj]
    rw [Complex.normSq_eq_norm_sq,Complex.ofReal_pow]
    field_simp [hc]

theorem conditionDiff_integral_pair (w:PMF A) (ℓ:A→ZMod p) (b:ZMod p) (ψ:A→Ω→ℂ)
    (hψ:∀a,Measurable (ψ a)) (hB:∀a x,‖ψ a x‖≤1) (g:Ω→ℂ) (hg:Measurable g) (hgB:∀x,‖g x‖≤1) :
    (∫x,g x*conditionDiff w ℓ b ψ x ∂μ) =
      conditionedExpectC w ℓ b (fun a=>∫x,g x*ψ a x ∂μ)-pmfExpectC w (fun a=>∫x,g x*ψ a x ∂μ) := by
  classical
  let m:ℂ := (labelRestricted w ℓ b (fun _=>1):ℂ)
  let v:A→ℂ := fun a=>(w a).toReal
  let u:A→ℂ := fun a=>if ℓ a=b then v a/m else 0
  have hdiff : ∀x, conditionDiff w ℓ b ψ x=∑a,(u a-v a)*ψ a x := by
    intro x
    unfold conditionDiff conditionedExpectC labelRestrictedC pmfExpectC
    change (∑a,v a*(if ℓ a=b then ψ a x else 0))/m-(∑a,v a*ψ a x)=_
    rw [Finset.sum_div,←sum_sub_distrib]
    apply sum_congr rfl; intro a ha
    unfold u
    split_ifs <;> simp [sub_mul,div_mul_eq_mul_div] <;> ring
  have hI : ∀ a:A,Integrable (fun x=>g x*ψ a x) μ := fun a=>
    Integrable.of_bound ((hg.mul (hψ a)).aestronglyMeasurable) 1 (ae_of_all μ (fun x=>by
      rw [norm_mul]; exact mul_le_one₀ (hgB _) (norm_nonneg _) (hB _ _)))
  simp_rw [hdiff,mul_sum,←mul_assoc,mul_comm (g _) (u _-v _),mul_assoc]
  rw [integral_finsetSum _ (fun a ha=>(hI a).const_mul _)]
  simp_rw [integral_const_mul]
  unfold conditionedExpectC labelRestrictedC pmfExpectC
  change (∑a,(u a-v a)*(∫x,g x*ψ a x ∂μ))=(∑a,v a*(if ℓ a=b then (∫x,g x*ψ a x ∂μ) else 0))/m-(∑a,v a*(∫x,g x*ψ a x ∂μ))
  rw [Finset.sum_div,←sum_sub_distrib]
  apply sum_congr rfl; intro a ha
  unfold u
  split_ifs <;> simp [sub_mul,div_mul_eq_mul_div] <;> ring

theorem conditionDiff_L2_of_scalar (w:PMF A) (ℓ:A→ZMod p) (b:ZMod p) (ψ:A→Ω→ℂ)
    (hψ:∀a,Measurable (ψ a)) (hB:∀a x,‖ψ a x‖≤1) (hm:0 < labelRestricted w ℓ b (fun _=>1))
    (ε:ℝ) (hε:0≤ε)
    (hPair:∀g:Ω→ℂ,Measurable g → (∀x,‖g x‖≤1) →
      ‖conditionedExpectC w ℓ b (fun a=>∫x,g x*ψ a x ∂μ)-pmfExpectC w (fun a=>∫x,g x*ψ a x ∂μ)‖≤ε) :
    (∫x,‖conditionDiff w ℓ b ψ x‖^2 ∂μ)≤2*ε := by
  let D:=conditionDiff w ℓ b ψ
  have hD:=conditionDiff_measurable w ℓ b ψ hψ
  have hnorm := conditionDiff_norm_le_two w ℓ b ψ hB hm
  have h := hPair (phaseTest D) (phaseTest_measurable D hD) (phaseTest_norm D)
  rw [←conditionDiff_integral_pair w ℓ b ψ hψ hB (phaseTest D) (phaseTest_measurable D hD) (phaseTest_norm D)] at h
  change ‖∫x,phaseTest D x*D x ∂μ‖≤ε at h
  simp_rw [phaseTest_mul,integral_complex_ofReal,Complex.norm_real,Real.norm_eq_abs] at h
  have hL1 : (∫x,‖D x‖ ∂μ)≤ε := le_trans (le_abs_self _) h
  have hI : Integrable (fun x=>‖D x‖) μ := Integrable.of_bound hD.norm.aestronglyMeasurable 2 (ae_of_all μ (fun x=>by rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hnorm x))
  have hI2 : Integrable (fun x=>‖D x‖^2) μ := Integrable.of_bound (hD.norm.pow_const 2).aestronglyMeasurable 4 (ae_of_all μ (fun x=>by
    rw [Real.norm_of_nonneg (sq_nonneg _)]; nlinarith [norm_nonneg (D x),hnorm x]))
  have hMono := integral_mono hI2 (hI.const_mul 2) (fun x=>by nlinarith [norm_nonneg (D x),hnorm x])
  rw [integral_const_mul] at hMono
  exact hMono.trans (by linarith)

end PTZ.R564R566
