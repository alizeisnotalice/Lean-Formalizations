module

public import Gap.Geometry.ActualCommonM18Uniform
public import Gap.Core.Components.Kernel

@[expose] public noncomputable section

open Filter MeasureTheory Set Function InnerProductSpace YauGap.Recovery YauGap.Selection
  YauGap.Moving YauGap.Endpoint YauGap.Comparison YauGap.Transport YauGap.Heat
open scoped ContDiff Topology InnerProductSpace ENNReal

namespace YauGap.Geometry

variable {n : ℕ} {ρ W : Amb n → ℝ} {A : Amb n → End n} {s : ℝ}
  {hn : 0 < n} {p : RoundDensityBounds ρ} {pair : SmoothPair ρ A} {ι : Type*}

def commonScalarHeatPrimitive (n : ℕ) (τ : Measure (Amb n)) (g : ℝ → Amb n → ℝ)
    (r T : ℝ) (x : Amb n) :=
  ∫ t,Transport.integrateHeat (r*t) τ (g t) x ∂logTime T

set_option maxHeartbeats 2400000 in
/-- The original log-time sum of scalar heat primitives, on the entire
sphere, for a nonnegative Borel charge dominated by the common band law. -/
theorem common_scalar_primitive_sup (X : CommonPhysicalSources hn p pair s ι)
    {c C T r : ℝ} (B : Transport.Range X c C T) (hr : r ∈ Ioc 0 1)
    (hW : Charge W) (hLaw : raw (ρ*W) = X.law)
    {g : ℝ → Amb n → ℝ} (hg : Measurable (uncurry g))
    (hPos : ∀ t ∈ Ioc 0 T, ∀ x, ‖x‖ = Real.sqrt n → 0 ≤ g t x)
    (hLe : ∀ t ∈ Ioc 0 T, ∀ x, ‖x‖ = Real.sqrt n →
      g t x ≤ (centralBand c C s X.scale t).indicator W x) :
    ∀ x, ‖x‖ = Real.sqrt n →
      Integrable (fun t => Transport.integrateHeat (r*t) (weighted ρ) (g t) x) (logTime T) ∧
      0 ≤ commonScalarHeatPrimitive n (weighted ρ) g r T x ∧
      commonScalarHeatPrimitive n (weighted ρ) g r T x ≤ spatialMass C s r*residence c C := by
  intro x hx
  let σ := weighted ρ
  let : IsProbabilityMeasure σ := pair.2.2.1.1
  let V t := centralBand c C s X.scale t
  let F (t l : ℝ) := ∫ y,kernel n l x y*g t y ∂σ
  let J t := Transport.integrateHeat (r*t) σ (g t) x
  have hm : Measurable (fun q : (ℝ×ℝ)×Amb n => kernel n q.1.2 x q.2*g q.1.1 q.2) :=
    (Transfer.kernel_measurable measurable_fst.snd measurable_const measurable_snd).mul
      (hg.comp (measurable_fst.fst.prodMk measurable_snd))
  have hF : Measurable (uncurry F) := hm.stronglyMeasurable.integral_prod_right'.measurable
  have hJf (t : ℝ) : J t = ∫ l in Ioo 0 (r*t),F t l := rfl
  have hI : MeasurableSet {q : ℝ×ℝ | q.2 ∈ Ioo 0 (r*q.1)} :=
    (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_lt measurable_snd (measurable_fst.const_mul r))
  have hJm : Measurable J := by
    have h := ((hF.indicator hI).stronglyMeasurable.integral_prod_right' (ν := (volume : Measure ℝ))).measurable
    convert h using 1
    funext t
    rw [hJf,← integral_indicator measurableSet_Ioo]
    apply integral_congr_ae
    exact ae_of_all _ fun l => by
      change (Ioo 0 (r*t)).indicator (F t) l = {q : ℝ×ℝ | q.2 ∈ Ioo 0 (r*q.1)}.indicator (uncurry F) (t,l)
      by_cases hl : l ∈ Ioo 0 (r*t)
      · rw [indicator_of_mem hl,indicator_of_mem (show (t,l) ∈ {q : ℝ×ℝ | q.2 ∈ Ioo 0 (r*q.1)} from hl)]
        rfl
      · rw [indicator_of_notMem hl,indicator_of_notMem (show (t,l) ∉ {q : ℝ×ℝ | q.2 ∈ Ioo 0 (r*q.1)} from hl)]
  have hHeat (t : ℝ) (ht : t ∈ Ioc 0 T) (l : ℝ) (hl : 0 < l) :
      0 ≤ F t l ∧ F t l ≤ measureHeat (X.law.restrict (V t)) l x := by
    let F₀ := (V t).indicator W
    have hV : MeasurableSet (V t) := Transport.band_measurable X B.hs.le c C t
    have hMax : Charge F₀ := by
      obtain ⟨N,hN⟩ := hW.bdd
      refine ⟨hW.meas.indicator hV,⟨max 0 N,?_⟩,?_⟩
      · intro y hy
        by_cases hS : y ∈ V t
        · simpa only [F₀,indicator_of_mem hS] using (hN y hy).trans (le_max_right 0 N)
        · simp only [F₀,indicator_of_notMem hS,abs_zero,le_max_left]
      · intro y hy
        by_cases hS : y ∈ V t
        · simpa only [F₀,indicator_of_mem hS] using hW.pos y hy
        · simp only [F₀,indicator_of_notMem hS,le_refl]
    have hCharge : Charge (g t) := by
      obtain ⟨N,hN⟩ := hW.bdd
      refine ⟨slice_measurable hg t,⟨max 0 N,?_⟩,hPos t ht⟩
      intro y hy
      rw [abs_of_nonneg (hPos t ht y hy)]
      refine (hLe t ht y hy).trans ?_
      by_cases hz : y ∈ V t
      · rw [indicator_of_mem hz]
        exact (le_abs_self _).trans ((hN y hy).trans (le_max_right _ _))
      · rw [indicator_of_notMem hz]
        exact le_max_left _ _
    have hMul := rho_charge p pair
    have he (b : Amb n → ℝ) (hb : Charge b) :
        (∫ y,kernel n l x y*b y ∂σ) = measureHeat (raw (ρ*b)) l x := by
      rw [← heat_raw (hMul.mul hb) hl,heatApply,ite_eq_right hl.ne',weighted_integral_eq_mul pair]
      apply integral_congr_ae
      exact ae_of_all _ fun y => by simp only [Pi.mul_apply]; ring
    have hR : raw (ρ*F₀) = X.law.restrict (V t) := by
      rw [← hLaw,show ρ*F₀ = (V t).indicator (ρ*W) from by
        funext y
        by_cases hy : y ∈ V t <;> simp [F₀,hy]]
      unfold raw
      rw [restrict_withDensity hV,← withDensity_indicator hV]
      congr 1
      funext y
      by_cases hy : y ∈ V t <;> simp [hy]
    refine ⟨integral_nonneg_of_ae ((pair.2.2.1.2.1).mono fun y hy => mul_nonneg
      (kernel_positive hn hl hx hy).le (hPos t ht y hy)),?_⟩
    rw [show F t l = _ from he _ hCharge,hR.symm]
    let : IsFiniteMeasure (raw (ρ*F₀)) := (hMul.mul hMax).finite
    refine measureHeat_mono hn (raw_support (ρ*F₀)) ?_ hl hx
    apply withDensity_mono
    exact (round_support n).mono fun y hy => ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left (hLe t ht y hy) (pair.2.2.2 y hy).1.le)
  have hJ (t : ℝ) (ht : t ∈ Ioc 0 T) : 0 ≤ J t ∧
      ENNReal.ofReal (J t) ≤ primitiveMass (X.law.restrict (V t)) r t x := by
    let ν := volume.restrict (Ioo 0 (r*t))
    have hp : 0 ≤ᵐ[ν] F t := (ae_restrict_mem measurableSet_Ioo).mono fun l hl => (hHeat t ht l hl.1).1
    refine ⟨integral_nonneg_of_ae hp,?_⟩
    rw [hJf]
    refine (ofReal_integral_le_positive_lintegral hp).trans ?_
    apply lintegral_mono_ae
    exact (ae_restrict_mem measurableSet_Ioo).mono fun l hl =>
      ENNReal.ofReal_le_ofReal (hHeat t ht l hl.1).2
  have hM9 := Transport.M9 B hr hx
  have hDom : (∫⁻ t,ENNReal.ofReal (J t) ∂logTime T) ≤ ENNReal.ofReal (spatialMass C s r*residence c C) :=
    (lintegral_mono_ae ((ae_time T).mono fun t ht => (hJ t ht).2)).trans hM9
  have hJ₀ : 0 ≤ᵐ[logTime T] J := (ae_time T).mono fun t ht => (hJ t ht).1
  have hJi : Integrable J (logTime T) := ⟨hJm.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal hJ₀).mpr (hDom.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨hJi,integral_nonneg_of_ae hJ₀,?_⟩
  have hP : 0 ≤ spatialMass C s r*residence c C := by
    have hc := B.hc.trans_le B.hcc
    have hs := B.hs
    have hr₀ := hr.1
    have hR := residence_nonneg B.hc B.hcc
    unfold spatialMass massConstant
    positivity
  exact (ENNReal.ofReal_le_ofReal_iff hP).mp ((ofReal_integral_eq_lintegral_ofReal hJi hJ₀).trans_le hDom)

end YauGap.Geometry
