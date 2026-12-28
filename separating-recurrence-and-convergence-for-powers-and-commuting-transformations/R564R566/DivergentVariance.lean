module
public import R564R566.DivergentMean
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
@[expose] public section
noncomputable section
open scoped ENNReal BigOperators BoundedContinuousFunction
open Set Filter Topology TopologicalSpace Function MeasureTheory Finset
namespace PTZ.R564R566
variable {X:Type*} [MeasurableSpace X] [TopologicalSpace X] [BorelSpace X] [CompactSpace X] [MetrizableSpace X]
variable (T:ℤ×ℤ → X → X) (hT:∀ h,Continuous (T h))

def centeredSquare (f:X →ᵇ ℝ) (c:ℝ) : X →ᵇ ℝ :=
  (f-BoundedContinuousFunction.const X c)^2

theorem centeredSquare_apply (f:X →ᵇ ℝ) (c:ℝ) (x:X) :
    centeredSquare f c x=(f x-c)^2 := by simp [centeredSquare]

theorem centeredSquare_integral (η:ProbabilityMeasure X) (f:X →ᵇ ℝ) (c:ℝ) :
    probe (centeredSquare f c) η=probe (f^2) η-2*c*probe f η+c^2 := by
  unfold probe
  have he : (fun x=>centeredSquare f c x)=(fun x=>(f x)^2-2*c*f x+c^2) := by
    funext x; rw [centeredSquare_apply]; ring
  rw [he,integral_add,integral_sub,integral_const_mul]
  · simp
  · exact (f^2).integrable (η:Measure X)
  · exact f.integrable (η:Measure X) |>.const_mul _
  · exact ((f^2).integrable (η:Measure X)).sub (f.integrable (η:Measure X) |>.const_mul _)
  · exact integrable_const _

def varianceBCF (f:X →ᵇ ℝ) (N:ℕ) : ProbabilityMeasure X →ᵇ ℝ :=
  probeBCF (rectAverageBCF T hT f N ^ 2) - (probeBCF f)^2

theorem varianceBCF_apply (η:ProbabilityMeasure X) (f:X →ᵇ ℝ) (N:ℕ) :
    varianceBCF T hT f N η=probe (rectAverageBCF T hT f N ^ 2) η-(probe f η)^2 := by
  simp [varianceBCF,probeBCF_apply]

theorem variance_eq_centered (η:ProbabilityMeasure X)
    (hInv:∀ h,MeasurePreserving (T h) (η:Measure X) η) (f:X →ᵇ ℝ) (N:ℕ) :
    varianceBCF T hT f N η=probe (centeredSquare (rectAverageBCF T hT f N) (probe f η)) η := by
  rw [varianceBCF_apply,centeredSquare_integral]
  have hmean : probe (rectAverageBCF T hT f N) η=probe f η := rectAverage_integral_preserved T hT η hInv f N
  rw [hmean]; ring

theorem variance_nonneg (η:ProbabilityMeasure X)
    (hInv:∀ h,MeasurePreserving (T h) (η:Measure X) η) (f:X →ᵇ ℝ) (N:ℕ) :
    0≤varianceBCF T hT f N η := by
  rw [variance_eq_centered T hT η hInv]
  apply integral_nonneg
  intro x
  rw [centeredSquare_apply]; positivity

theorem empirical_variance_integral_tendsto (ν:ProbabilityMeasure X)
    (hInv:∀ h,MeasurePreserving (T h) (ν:Measure X) ν)
    (hzero:∀ x,T 0 x=x) (hadd:∀ h k x,T (h+k) x=T h (T k x))
    (Λ:ProbabilityMeasure (ProbabilityMeasure X)) (ψ:ℕ → ℕ) (hψ:StrictMono ψ)
    (hlim:Tendsto (fun n=>rectangleLaw T hT ν (ψ n)) atTop (𝓝 Λ))
    (hBary:∀ f:X →ᵇ ℝ,probe (probeBCF f) Λ=probe f ν) (f:X →ᵇ ℝ) :
    Tendsto (fun N=>probe (varianceBCF T hT f N) Λ) atTop (𝓝 0) := by
  obtain ⟨L,hL⟩:=rectAverage_square_integral_tendsto T ν hInv hzero hadd f
  have H:=ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hlim ((probeBCF f)^2)
  change Tendsto (fun n=>probe ((probeBCF f)^2) (rectangleLaw T hT ν (ψ n))) atTop (𝓝 (probe ((probeBCF f)^2) Λ)) at H
  simp_rw [rectangleLaw_integral T hT ν,BoundedContinuousFunction.coe_pow,Pi.pow_apply,probeBCF_apply,rectangle_integral] at H
  have he:=tendsto_nhds_unique H (hL.comp hψ.tendsto_atTop)
  have hident : ∀ N,probe (varianceBCF T hT f N) Λ=(∫ x,(rectAverage T f N x)^2 ∂(ν:Measure X))-L := by
    intro N
    unfold varianceBCF probe
    change (∫ x,probeBCF (rectAverageBCF T hT f N ^2) x-((probeBCF f)^2) x ∂(Λ:Measure _))=_
    rw [integral_sub]
    · change probe (probeBCF (rectAverageBCF T hT f N ^2)) Λ-probe ((probeBCF f)^2) Λ=_
      rw [hBary,he]
      rfl
    · exact (probeBCF (rectAverageBCF T hT f N ^2)).integrable _
    · exact ((probeBCF f)^2).integrable _
  simp_rw [hident]
  simpa using hL.sub (tendsto_const_nhds (x:=L))

theorem variance_small_ae (Λ:ProbabilityMeasure (ProbabilityMeasure X)) (f:X →ᵇ ℝ)
    (hInvAE:∀ᵐ (η:ProbabilityMeasure X) ∂(Λ:Measure _),∀ h,MeasurePreserving (T h) (η:Measure X) η)
    (hlim:Tendsto (fun N=>probe (varianceBCF T hT f N) Λ) atTop (𝓝 0)) :
    ∀ᵐ (η:ProbabilityMeasure X) ∂(Λ:Measure _),∀ ε:ℝ,0<ε → ∃ N,varianceBCF T hT f N η<ε := by
  have he : ∀ N, eLpNorm (fun η=>varianceBCF T hT f N η) 1 (Λ:Measure _)=
      ENNReal.ofReal (probe (varianceBCF T hT f N) Λ) := by
    intro N
    rw [eLpNorm_one_eq_lintegral_eNorm,←ofReal_integral_norm_eq_lintegral_eNorm ((varianceBCF T hT f N).integrable _)]
    congr 1
    apply integral_congr_ae
    filter_upwards [hInvAE] with η hη
    · exact Real.norm_of_nonneg (variance_nonneg T hT η hη f N)
    · exact (varianceBCF T hT f N).continuous.aestronglyMeasurable
  have hn : Tendsto (fun N=>eLpNorm ((fun η=>varianceBCF T hT f N η)-0) 1 (Λ:Measure _)) atTop (𝓝 0) := by
    simp_rw [sub_zero,he]
    simpa only [Function.comp_def,ENNReal.ofReal_zero] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp hlim
  have hm := tendstoInMeasure_of_tendsto_eLpNorm_of_ne_top (by norm_num : (1:ℝ≥0∞)≠0) (by simp : (1:ℝ≥0∞)≠∞) hn
  obtain ⟨s,hs,hAE⟩ := hm.exists_seq_tendsto_ae
  filter_upwards [hAE] with η hη
  intro ε hε
  have hsmall := hη.eventually (gt_mem_nhds hε)
  obtain ⟨N,hN⟩:=hsmall.exists
  exact ⟨s N,hN⟩

end PTZ.R564R566
