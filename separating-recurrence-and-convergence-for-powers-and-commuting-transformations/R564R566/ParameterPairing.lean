module
public import R564R566.ParameterDual
@[expose] public section
noncomputable section
open scoped BigOperators ENNReal InnerProductSpace
open Set Filter Topology TopologicalSpace Function MeasureTheory Finset
namespace PTZ.R564R566

theorem intAverage_integral {Ω E:Type*} [MeasurableSpace Ω] (μ:Measure Ω)
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (w:IntWeights) (f:ℤ → Ω → E) (hf:∀ s,Integrable (f s) μ) :
    (∫ x,intAverage w (fun s=>f s x) ∂μ)=intAverage w (fun s=>∫ x,f s x ∂μ) := by
  unfold intAverage Finsupp.sum
  simp only
  rw [integral_finsetSum _ (f:=fun s x=>w.coeff s • f s x) (fun s _=>(hf s).smul _)]
  simp_rw [integral_smul]

theorem intAverage_star (w:IntWeights) (f:ℤ → ℂ) :
    star (intAverage w f)=intAverage w (fun s=>star (f s)) := by
  unfold intAverage Finsupp.sum
  rw [star_sum]
  apply Finset.sum_congr rfl
  intro s hs
  simp [Complex.real_smul,star_mul,mul_comm]

variable {Ω G I:Type*} [MeasurableSpace Ω] [AddCommGroup G] [Fintype I]
variable (μ:Measure Ω) [IsProbabilityMeasure μ]
variable (T : G → Ω → Ω) (f : I → Ω → ComplexDisk)
variable (hT:∀ g,MeasurePreserving (T g) μ μ) (hf:∀ i,Measurable (f i))
include hT hf

def phaseLp (φ:Ω → ComplexDisk) (hφ:Measurable φ) : ParameterL2 μ :=
  (MemLp.of_bound (measurable_subtypeVal.comp hφ).aestronglyMeasurable 1
    (ae_of_all μ (fun x=>disk_norm_le (φ x)))).toLp (fun x=>(φ x:ℂ))

omit hT hf in
theorem phaseLp_coe (φ:Ω → ComplexDisk) (hφ:Measurable φ) :
    phaseLp μ φ hφ =ᵐ[μ] (fun x=>(φ x:ℂ)) := MemLp.coeFn_toLp _

theorem lastDualPairing (hzero:∀ x,T 0 x=x) (hadd:∀ h k x,T (h+k) x=T h (T k x))
    (a:I→G) (last:G) (w:IntWeights) (hw:IsFiniteProb w) (φ:Ω → ComplexDisk)
    (hφ:Measurable φ) (g:ParameterL2 μ) :
    ⟪lastDualLp μ T f hT hf a last w hw φ hφ,g⟫_ℂ =
    ⟪phaseLp μ φ hφ,lastAverageOp μ T f hT hf a last w g⟫_ℂ := by
  rw [L2.inner_def,L2.inner_def]
  have hR : (∫ x,⟪lastDualLp μ T f hT hf a last w hw φ hφ x,g x⟫_ℂ ∂μ) =
      ∫ x,g x * star (lastDual T f a last w φ x) ∂μ := by
    apply integral_congr_ae
    filter_upwards [lastDualLp_coe μ T f hT hf a last w hw φ hφ] with x hx
    simp only [RCLike.inner_apply,Complex.star_def,hx]
  have hA : (∫ x,⟪phaseLp μ φ hφ x,lastAverageOp μ T f hT hf a last w g x⟫_ℂ ∂μ) =
      ∫ x,lastAverage T f a last w g x * star (φ x:ℂ) ∂μ := by
    apply integral_congr_ae
    filter_upwards [phaseLp_coe μ φ hφ,lastAverageOp_coe μ T f hT hf a last w g] with x hx hy
    simp only [RCLike.inner_apply,Complex.star_def,hx,hy]
  rw [hR,hA]
  let F : ℤ → Ω → ℂ := fun s x=>g x*star ((φ (T ((-s) • last) x):ℂ)*
      ∏ i,star (f i (T (s • (a i-last)) x):ℂ))
  let H : ℤ → Ω → ℂ := fun s x=>shiftedProduct T f a s x*g (T (s • last) x)*star (φ x:ℂ)
  have he : ∀ s x, F s (T (s • last) x) = H s x := by
    intro s x
    have h1 : (-s) • last+s • last=0 := by rw [neg_zsmul,neg_add_cancel]
    have h2 : ∀ i, s • (a i-last)+s • last=s • a i := by
      intro i; rw [smul_sub,sub_add_cancel]
    unfold F H shiftedProduct
    simp_rw [←hadd,h1,hzero,h2,star_mul,star_prod,star_star]
    ring
  have hFm : ∀ s,Measurable (F s) := by
    intro s
    unfold F
    apply (Lp.stronglyMeasurable g).measurable.mul
    apply Complex.continuous_conj.measurable.comp
    apply Measurable.mul
    · exact measurable_subtypeVal.comp (hφ.comp (hT _).measurable)
    · exact Finset.measurable_prod _ (fun i _=>Complex.continuous_conj.measurable.comp
        (measurable_subtypeVal.comp ((hf i).comp (hT _).measurable)))
  have hFi : ∀ s,Integrable (F s) μ := by
    intro s
    have hm : MemLp (F s) 2 μ := (Lp.memLp g).of_le (hFm s).aestronglyMeasurable
      (ae_of_all μ (fun x=>by
        unfold F
        rw [norm_mul,norm_star]
        exact mul_le_of_le_one_right (norm_nonneg _) (lastDual_integrand_norm_le T f a last φ s x)))
    exact hm.integrable (by norm_num)
  have hHi : ∀ s,Integrable (H s) μ := by
    intro s
    rw [show H s=F s ∘ T (s • last) by funext x; exact (he s x).symm]
    exact (hT _).integrable_comp_of_integrable (hFi s)
  have hInt : ∀ s,(∫ x,F s x ∂μ)=∫ x,H s x ∂μ := by
    intro s
    have hh := integral_map_of_stronglyMeasurable (μ:=μ) (hT (s • last)).measurable (hFm s).stronglyMeasurable
    rw [(hT _).map_eq] at hh
    exact hh.trans (integral_congr_ae (ae_of_all _ (he s)))
  simp_rw [lastDual,intAverage_star,←intAverage_mul_left,lastAverage,←intAverage_mul_right]
  change (∫ x,intAverage w (fun s=>F s x) ∂μ)=∫ x,intAverage w (fun s=>H s x) ∂μ
  rw [intAverage_integral μ w F hFi,intAverage_integral μ w H hHi]
  congr 1
  funext s
  exact hInt s

end PTZ.R564R566
