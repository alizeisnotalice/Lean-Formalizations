module

public import Mathlib
public import R466

/-!
# Differential and measure-theoretic identifications for the polydisc
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Metric Filter R466
open scoped ENNReal ComplexConjugate Topology

namespace PTZ.R466

set_option maxHeartbeats 1800000

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

universe u

variable {d : ℕ} {ι : Type*}

/-- Continuity in both variables, with a continuous partial complex derivative in the first. -/
def SmoothParameter (U : Set (Fin d → ℂ))
    (F : (Fin d → ℂ) → (Fin d → Torus1) → ℂ) : Prop :=
  ContinuousOn F.uncurry (U ×ˢ univ) ∧
    ∃ D : ((Fin d → ℂ) × (Fin d → Torus1)) → ((Fin d → ℂ) →L[ℂ] ℂ),
      ContinuousOn D (U ×ˢ univ) ∧
        ∀ z ∈ U, ∀ ξ, HasFDerivAt (fun w => F w ξ) (D (z, ξ)) z

/-- The product rule preserves joint continuity of the partial derivative. -/
theorem SmoothParameter.mul {U : Set (Fin d → ℂ)}
    {F G : (Fin d → ℂ) → (Fin d → Torus1) → ℂ}
    (hf : SmoothParameter U F) (hg : SmoothParameter U G) :
    SmoothParameter U (fun z ξ => F z ξ * G z ξ) := by
  obtain ⟨hc, D, hD, hd⟩ := hf
  obtain ⟨hc', D', hD', hd'⟩ := hg
  exact ⟨hc.mul hc', _, (hc.smul hD').add (hc'.smul hD),
    fun z hz ξ => (hd z hz ξ).mul (hd' z hz ξ)⟩

/-- Factors independent of the interior variable have zero partial derivative. -/
theorem smooth_boundary (U : Set (Fin d → ℂ)) (g : (Fin d → Torus1) → ℂ)
    (hg : Continuous g) : SmoothParameter U (fun _ => g) :=
  ⟨(hg.comp continuous_snd).continuousOn, fun _ => 0, continuousOn_const,
    fun z _ ξ => hasFDerivAt_const _ _⟩

/-- Each Cauchy denominator is nonzero in the smaller polydisc. -/
theorem smooth_cauchy_factor (R : ℝ) (hR : 0 < R) (j : Fin d) :
    SmoothParameter (polydisc d R) (fun z ξ => cauchyKernel R (z j) (ξ j)) := by
  let c : (Fin d → Torus1) → ℂ := fun ξ => conj (circlePoint (ξ j))
  let b : ((Fin d → ℂ) × (Fin d → Torus1)) → ℂ :=
    fun x => 1 - x.1 j / (R : ℂ) * c x.2
  let L : (Fin d → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj j
  have hc : Continuous c := Complex.continuous_conj.comp
    (circlePoint_continuous.comp (continuous_apply j))
  have hb : Continuous b := continuous_const.sub
    ((((continuous_apply j).comp continuous_fst).div_const _).mul (hc.comp continuous_snd))
  have hn : ∀ x ∈ (polydisc d R ×ˢ (univ : Set (Fin d → Torus1))), b x ≠ 0 :=
    fun x hx => cauchyKernel_den_ne_zero _ hR _ (hx.1 j) _
  refine ⟨hb.continuousOn.inv₀ hn,
    fun x => (-(b x ^ 2)⁻¹) • (-(c x.2 • ((R : ℂ)⁻¹ • L))), ?_, ?_⟩
  · exact (((hb.pow 2).continuousOn.inv₀ (fun x hx => pow_ne_zero 2 (hn x hx))).neg).smul
      (((hc.comp continuous_snd).continuousOn.smul continuousOn_const).neg)
  · intro z hz ξ
    have hd : HasFDerivAt (fun w : Fin d → ℂ => 1 - w j / (R : ℂ) * c ξ)
        (-(c ξ • ((R : ℂ)⁻¹ • L))) z := by
      simp only [div_eq_mul_inv]
      exact (((L.hasFDerivAt.mul_const _).mul_const _).const_sub _)
    exact (hasDerivAt_inv (hn (z, ξ) ⟨hz, mem_univ _⟩)).comp_hasFDerivAt z hd

/-- A continuous separately analytic function is jointly complex differentiable.
Use a strict interior torus and differentiate its product Cauchy formula. -/
theorem analytic_joint (f : (Fin d → ℂ) → ℂ) (hf : PolydiscAnalytic f) :
    DifferentiableOn ℂ f (polydisc d 1) := by
  intro z hz
  obtain ⟨t, ht, ht1, hz'⟩ := finite_nodes_radius (fun _ : Unit => z) (fun _ j => hz j)
  obtain ⟨R, htR, hR1⟩ := exists_between ht1
  have hR := ht.trans_lt htR
  have hU := (polydisc_isOpen d R).mem_nhds
    (show z ∈ polydisc d R from fun j => (hz' () j).trans_lt htR)
  have hp (J : Finset (Fin d)) : SmoothParameter (polydisc d R)
      (fun w ξ => ∏ j ∈ J, cauchyKernel R (w j) (ξ j)) := by
    induction J using Finset.induction_on with
    | empty => simpa using smooth_boundary (polydisc d R) (fun _ => 1) continuous_const
    | @insert j J hj ih =>
      simp only [Finset.prod_insert hj]
      exact (smooth_cauchy_factor R hR j).mul ih
  let F := fun (w : Fin d → ℂ) (ξ : Fin d → Torus1) =>
    (∏ j, cauchyKernel R (w j) (ξ j)) * f (radialPoint R ξ)
  have hs : SmoothParameter (polydisc d R) F :=
    (hp Finset.univ).mul (smooth_boundary _ _ (radialFunction_continuous f hf R hR.le hR1))
  obtain ⟨hc, D, hD, hd⟩ := hs
  have h := hasFDerivAt_integral_of_continuousOn_fderiv (𝕜 := ℂ) (F := F)
    (μ := torusMeasure d) hU isCompact_univ MeasurableSet.univ (measure_ne_top _ _)
    (Subset.rfl) hc (fun ξ _ w hw => (hd w hw ξ).differentiableAt.differentiableWithinAt)
    (hD.congr (fun x hx => (hd _ hx.1 x.2).fderiv))
  simp only [Measure.restrict_univ] at h
  apply DifferentiableAt.differentiableWithinAt
  refine h.differentiableAt.congr_of_eventuallyEq ?_
  filter_upwards [hU] with w hw
  exact (actual_product_cauchy f hf R hR hR1 w hw).symm

/-- Normalized angular integration of a harmonic function gives the center value. -/
theorem disk_mean {g : ℂ → ℝ}
    (hg : InnerProductSpace.HarmonicOnNhd g {w : ℂ | ‖w‖ < 1}) :
    DiskMeanValue 1 g := by
  intro z r hr hzr
  have hh : InnerProductSpace.HarmonicOnNhd g (closedBall z |r|) := by
    apply hg.mono
    intro w hw
    rw [mem_closedBall, dist_eq_norm, abs_of_pos hr] at hw
    change ‖w‖ < 1
    have hn := norm_add_le (w - z) z
    rw [sub_add_cancel] at hn
    linarith
  let G : ℝ → ℝ := fun t => g (circleMap z r t)
  have he : (∫ ξ : Torus1, g (z + (r : ℂ) * circlePoint ξ)) =
      ∫ t in (0 : ℝ)..1, G (2 * Real.pi * t) := by
    rw [intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1)]
    have h := AddCircle.integral_preimage 1 (E := ℝ) 0
      (fun ξ : Torus1 => g (z + (r : ℂ) * circlePoint ξ))
    simpa only [G, zero_add, radial_circlePoint_coe, circleMap] using h.symm
  rw [he, intervalIntegral.integral_comp_mul_left G (by positivity : 2 * Real.pi ≠ 0),
    mul_zero, mul_one]
  exact hh.circleAverage_eq.symm

/-- A proper interval modulo one contains the metric ball of half its length.
Adjoining the chosen node angle accommodates any of the four endpoint conventions. -/
theorem proper_arc (I : Set Torus1) (l t : ℝ) (hl : 0 < l) (hl' : l < 1)
    (hi : ((fun x : ℝ => (x : Torus1)) '' Ioo t (t + l)) ⊆ I)
    (ho : I ⊆ ((fun x : ℝ => (x : Torus1)) '' Icc t (t + l)))
    (θ : Torus1) (hθ : θ ∈ I) :
    ∃ J : CircleArc, J.carrier ⊆ I ∧ θ ∈ J.carrier ∧ volume.real J.carrier = l := by
  let y := t + l / 2
  let x : Torus1 := y
  have hball : ball x (l / 2) ⊆ I := by
    intro w hw
    rw [mem_ball, dist_eq_norm] at hw
    obtain ⟨r, he, hr⟩ := QuotientAddGroup.exists_norm_mk_lt (w - x) (sub_pos.mpr hw)
    rw [Real.norm_eq_abs] at hr
    obtain ⟨h₁, h₂⟩ := abs_lt.mp (show |r| < l / 2 by linarith)
    apply hi
    refine ⟨r + y, ⟨by dsimp [y]; linarith, by dsimp [y]; linarith⟩, ?_⟩
    change ((r + y : ℝ) : Torus1) = w
    rw [QuotientAddGroup.mk_add, he]
    exact sub_add_cancel _ _
  have hc : θ ∈ closedBall x (l / 2) := by
    obtain ⟨r, ⟨hr, hr'⟩, rfl⟩ := ho hθ
    rw [mem_closedBall, dist_eq_norm]
    change ‖(r : Torus1) - (y : Torus1)‖ ≤ l / 2
    rw [← QuotientAddGroup.mk_sub]
    exact QuotientAddGroup.norm_mk_le_norm.trans
      (by rw [Real.norm_eq_abs, abs_le]; dsimp [y]; constructor <;> linarith)
  let J : CircleArc := ⟨insert θ (ball x (l / 2)), x, l / 2, by positivity,
    measurableSet_ball.insert _, subset_insert _ _, insert_subset hc ball_subset_closedBall⟩
  refine ⟨J, insert_subset hθ hball, mem_insert _ _, ?_⟩
  have hv : volume J.carrier = volume (closedBall x (l / 2)) := by
    apply le_antisymm (measure_mono J.subset_closedBall)
    rw [measure_congr AddCircle.closedBall_ae_eq_ball]
    exact measure_mono J.ball_subset
  rw [Measure.real, hv, circle_volume, show 2 * (l / 2) = l by ring,
    min_eq_right hl'.le, ENNReal.toReal_ofReal hl.le]

/-- Exact Hardy norm in terms of the radial power supremum. -/
theorem radial_norm_eq (f : (Fin d → ℂ) → ℂ) {p : ℝ} (hp : 0 < p) :
    hardyENorm d p f = (hardyPowerIntegral d p f) ^ (1 / p) := by
  apply le_antisymm
  · apply iSup_le
    intro R
    have h : (paperELpNorm (fun ξ => f (radialPoint R.val ξ)) (ENNReal.ofReal p)
        (torusMeasure d)) ^ p ≤ hardyPowerIntegral d p f := by
      rw [← radial_norm_power_eq f p hp R]
      exact le_iSup (fun r : HardyRadius =>
        ∫⁻ ξ, ENNReal.ofReal (‖f (radialPoint r.val ξ)‖ ^ p) ∂torusMeasure d) R
    have h' := ENNReal.rpow_le_rpow h (by positivity : 0 ≤ 1 / p)
    rwa [← ENNReal.rpow_mul, mul_one_div_cancel hp.ne', ENNReal.rpow_one] at h'
  · have h := ENNReal.rpow_le_rpow (hardyPowerIntegral_le_norm_power f hp)
      (by positivity : 0 ≤ 1 / p)
    rwa [← ENNReal.rpow_mul, mul_one_div_cancel hp.ne', ENNReal.rpow_one] at h

/-- Zero extension preserves every radial slice, including its norm. -/
theorem representative_norm {p : ℝ} [Fact (1 ≤ p)] (hp : 0 < p)
    {g : (Fin d → ℂ) → ℂ} (hg : HardyClass p g) :
    ∃ f : HardySpace d p, (∀ z ∈ polydisc d 1, f.val z = g z) ∧
      ENNReal.ofReal ‖f‖ = (hardyPowerIntegral d p g) ^ (1 / p) := by
  obtain ⟨f, hf⟩ := hardy_class_has_hardySpace_representative g hg
  refine ⟨f, hf, ?_⟩
  rw [hardyNorm_ennreal, ← radial_norm_eq g hp]
  unfold hardyENorm
  congr 1
  funext R
  exact paperELpNorm_congr_ae (ae_of_all _ (fun ξ => hf _ (radialPoint_mem _ R.2.1.le R.2.2 ξ)))

/-- Recover the sequence norm from its extended sum of powers. -/
theorem data_norm {p : ℝ} [Fact (1 ≤ p)] (hp : 0 < p) (v : TraceLp ι p) :
    ‖v‖ = (∑' i, ENNReal.ofReal (‖v i‖ ^ p)).toReal ^ (1 / p) := by
  have ht : 0 < (ENNReal.ofReal p).toReal := by rw [ENNReal.toReal_ofReal hp.le]; exact hp
  rw [lp.norm_eq_tsum_rpow ht, ENNReal.toReal_ofReal hp.le,
    ENNReal.tsum_toReal_eq (fun _ => ENNReal.ofReal_ne_top)]
  simp only [ENNReal.toReal_ofReal (Real.rpow_nonneg (norm_nonneg _) _)]

/-- Continuous boundary synthesis permits the real and extended integral formulas. -/
theorem synthesis_integral {κ : Type*} [Fintype κ] (z : κ → Fin d → ℂ)
    (hz : ∀ i, z i ∈ polydisc d 1) (p q : ℝ) (hq : 0 < q) (c : κ → ℂ) :
    (∫ ξ, ‖finiteSzegoSynthesis p z c ξ‖ ^ q ∂torusMeasure d) =
      (∫⁻ ξ, ENNReal.ofReal (‖finiteSzegoSynthesis p z c ξ‖ ^ q) ∂torusMeasure d).toReal := by
  have hc : Continuous (fun ξ => ‖finiteSzegoSynthesis p z c ξ‖) := by
    have h := (finiteCauchySynthesis_continuous 1 zero_lt_one z (fun i j => hz i j)
      (fun i => conj (c i) * ((hardyWeight (z i) ^ (1 / p) : ℝ) : ℂ))).norm
    change Continuous (fun ξ => ‖finiteCauchySynthesis 1 z
      (fun i => conj (c i) * ((hardyWeight (z i) ^ (1 / p) : ℝ) : ℂ)) ξ‖) at h
    simpa only [finiteCauchySzego_conj, Complex.norm_conj] using h
  exact integral_eq_lintegral_of_nonneg_ae
    (ae_of_all _ fun _ => Real.rpow_nonneg (norm_nonneg _) _)
    (hc.rpow_const (fun _ => Or.inr hq.le)).aestronglyMeasurable

/-- Receiver packing with a single scale and a single bound across all finite subsets. -/
def Packed (z : ι → Fin d → ℂ) (N : ℕ) (P : ℝ≥0∞) : Prop :=
  ∃ θ : ι → Fin d → Torus1, (∀ i j, z i j = (↑‖z i j‖ : ℂ) * circlePoint (θ i j)) ∧
    ∀ J : Finset ι, ENNReal.ofReal (∑ i ∈ J, hardyWeight (z i)) ≤
      P * torusMeasure d (⋃ i ∈ J, receiverRectangle N (z i) (θ i))

/-- Select the packing parameters before choosing the index type or node sequence. -/
theorem uniform_pack (hd : 0 < d) {p : ℝ} [Fact (1 ≤ p)] (hp : 2 < p)
    (C : ℝ) (hC : 0 < C) :
    ∃ (N : ℕ) (P : ℝ≥0∞), P ≠ ⊤ ∧ ∀ (κ : Type) (z : κ → Fin d → ℂ),
      (∀ i, z i ∈ polydisc d 1) →
      (∀ b : TraceLp κ p, ∃ f : HardySpace d p, (∀ i, b i = traceCoordinate (z i) f) ∧
        ‖f‖ ≤ C * ‖b‖) → Packed z N P := by
  obtain ⟨hpq, hq, hq2⟩ := holder_dual_gt2 p hp
  obtain ⟨N, P, _, hPack⟩ := hardy_uniform_kernel_packing.{0} d hd hq hq2
    (Real.rpow_pos_of_pos hC (-(p / (p - 1))))
  refine ⟨N, ENNReal.ofReal P, ENNReal.ofReal_ne_top, ?_⟩
  intro κ z hz hc
  choose θ hθ using (fun i j => circle_angle_exists (z i j))
  refine ⟨θ, hθ, ?_⟩
  intro J
  by_cases hJ : J.Nonempty
  · letI : Nonempty ↥J := hJ.coe_sort
    have h := hPack ↥J (fun i => z i.val) (fun i j => hz i.val j)
      (fun i => θ i.val) (fun i j => hθ i.val j)
      (hardy_signed_lower_from_dual hpq z hz C hC
        (uniform_cost_synthesis_lower hpq z hz C hC hc) J)
    change ENNReal.ofReal (∑ i : ↥J, hardyWeight (z i.val)) ≤ ENNReal.ofReal P *
      torusMeasure d (⋃ i : ↥J, receiverRectangle N (z i.val) (θ i.val)) at h
    have he : (⋃ i : ↥J, receiverRectangle N (z i.val) (θ i.val)) =
        ⋃ i ∈ J, receiverRectangle N (z i) (θ i) := by ext x; simp
    rw [he] at h
    rw [← Finset.sum_attach J (fun i => hardyWeight (z i))]
    exact h
  · simp [Finset.not_nonempty_iff_eq_empty.mp hJ]

/-- Explicit bounds from a single scale of packing. The constants precede the nodes. -/
theorem packing_bounds (d N : ℕ) (P : ℝ≥0∞) (hP : P ≠ ⊤) :
    ∃ (K A : ℝ≥0∞) (H : ℝ → ℝ≥0∞), K ≠ ⊤ ∧ A ≠ ⊤ ∧ (∀ s, 1 < s → H s ≠ ⊤) ∧
      ∀ (κ : Type u) [Countable κ] (z : κ → Fin d → ℂ), (∀ i, z i ∈ polydisc d 1) →
        Packed z N P →
        (∀ U, IsOpen U → hardyAtomicMeasure z (actualTentSet U) ≤ K * torusMeasure d U) ∧
        (∀ s : ℝ, 0 < s → ∀ f, PolydiscAnalytic (d := d) f →
          (∑' i, ENNReal.ofReal (hardyWeight (z i)) * ENNReal.ofReal (‖f (z i)‖ ^ s)) ≤
            A * hardyPowerIntegral d s f) ∧
        (∀ s : ℝ, 1 < s → ∀ f, SeparateDiskHarmonic (d := d) f → hardyPowerIntegral d s f ≠ ⊤ →
          (∑' i, ENNReal.ofReal (hardyWeight (z i)) * ENNReal.ofReal (‖f (z i)‖ ^ s)) ≤
            H s * hardyPowerIntegral d s f) := by
  let K : ℝ≥0∞ := P * (((ENNReal.ofReal (2 + 2 * (2:ℝ)^N)) * 4^2)^d)^2 * (32:ℝ≥0∞)^d
  let A : ℝ≥0∞ := P * ((ENNReal.ofReal (2048 * (2 * (2:ℝ)^N)))^d)^2 * (32:ℝ≥0∞)^d
  let H := fun s : ℝ => P * ((ENNReal.ofReal (2048 * (2 * (2:ℝ)^N)))^d)^s *
    (ENNReal.ofReal (2^s) * (ENNReal.ofReal s * 4) / ENNReal.ofReal (s-1))^d
  refine ⟨K, A, H, ?_, ?_, ?_, ?_⟩
  · exact ENNReal.mul_ne_top (ENNReal.mul_ne_top hP
      (ENNReal.pow_ne_top (ENNReal.pow_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (ENNReal.pow_ne_top (by norm_num)))))) (ENNReal.pow_ne_top (by norm_num))
  · exact ENNReal.mul_ne_top (ENNReal.mul_ne_top hP
      (ENNReal.pow_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top))) (ENNReal.pow_ne_top (by norm_num))
  · intro s hs
    refine ENNReal.mul_ne_top (ENNReal.mul_ne_top hP
      (ne_of_lt (ENNReal.rpow_lt_top_of_nonneg (by linarith : 0 ≤ s)
        (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)))) ?_
    apply ENNReal.pow_ne_top
    rw [div_eq_mul_inv]
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by norm_num)))
      (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_ne_zero_iff.mpr (by linarith)))
  · intro κ _ z hz h
    obtain ⟨θ, hθ, hpack⟩ := h
    refine ⟨fun U hU => (hardy_atomic_measure_tent_le z θ hθ U).trans
      (all_open_tent_mass N z (fun i j => hz i j) θ P hpack U hU.measurableSet),
      hardy_analytic_embedding_from_packing z hz θ hθ N P hpack, ?_⟩
    intro s hs f hf hfin
    exact hardy_harmonic_embedding_from_packing z hz θ hθ N P hpack s hs f
      (separate_harmonic_finite_norm_is_polydiscHarmonic f hf s hs hfin)

end PTZ.R466
