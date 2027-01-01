module

public import Gap.Recovery.AnnulusKernelRegularity
public import Gap.Recovery.AnnulusWeakConvergence

@[expose] public noncomputable section

namespace YauGap.Recovery

open MeasureTheory Set Metric Filter Geometry Moving Selection Heat Endpoint InnerProductSpace
open scoped ContDiff Topology InnerProductSpace ENNReal

variable {n : ℕ}

theorem annulus_gradient_lone_lipschitz (hn : 0 < n) {l s : ℝ} (hl : 0 < l) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {ρ f g : Amb n → ℝ}
      (_hf : Integrable (ρ*f) (round n)) (_hg : Integrable (ρ*g) (round n))
      {x : Amb n}, ‖x‖ = Real.sqrt n →
      ‖gradS (scaledChargeAnnulus n l s ρ f) x-gradS (scaledChargeAnnulus n l s ρ g) x‖ ≤
        C*(∫ y, |ρ y*f y-ρ y*g y| ∂round n) := by
  let K := chargeAnnulusKernel n l
  let G := roundGradKernel K
  let S := sphere (0 : Amb n) (Real.sqrt n)
  let area := round n
  have hS : ∀ᵐ y ∂area, y ∈ S := by
    simpa only [S,mem_sphere,dist_zero_right] using round_support n
  have hK := chargeAnnulusKernel_smooth hn hl
  have hGc : Continuous G := (roundGradKernel_contDiff hK).continuous
  obtain ⟨B,hB⟩ := ((isCompact_sphere (0 : Amb n) (Real.sqrt n)).prod
    (isCompact_sphere (0 : Amb n) (Real.sqrt n))).exists_bound_of_continuousOn hGc.continuousOn
  let C := |s⁻¹| *max 0 B
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  intro ρ f g hf hg x hx
  have hxS : x ∈ S := mem_sphere_zero_iff_norm.mpr hx
  have hInt {u : Amb n → ℝ} (hu : Integrable u area) :
      Integrable (fun y => u y • G (x,y)) area :=
    integrable_smul_of_continuousOn_compact_support (isCompact_sphere (0 : Amb n) _) hS
      (hGc.comp (continuous_const.prodMk continuous_id)).continuousOn hu
  have hGrad {u : Amb n → ℝ} (hu : Integrable (ρ*u) area) :
      gradS (scaledChargeAnnulus n l s ρ u) x = s⁻¹ • (∫ y, (ρ*u) y • G (x,y) ∂area) := by
    have hh := chargeAnnulus_smooth_integrable hn hl hu
    let Z := chargeAnnulusPrimitive n l ρ u
    have hz : ContDiff ℝ ∞ Z := hh.1
    have hge : gradS (scaledChargeAnnulus n l s ρ u) x = s⁻¹ • gradS Z x := by
      have hd := (hz.differentiable (by simp) x).hasFDerivAt
      change proj x ((toDual ℝ (Amb n)).symm (fderiv ℝ (fun y => s⁻¹*Z y) x)) = _
      rw [(hd.const_mul _).fderiv,map_smul,map_smul]
      rfl
    exact hge.trans (congrArg (s⁻¹ • ·) (hh.2 x))
  rw [hGrad hf,hGrad hg,← smul_sub,norm_smul,← integral_sub (hInt hf) (hInt hg)]
  have hE : (fun y => (ρ*f) y • G (x,y)-(ρ*g) y • G (x,y)) =
      fun y => (ρ y*f y-ρ y*g y) • G (x,y) :=
    funext fun y => (sub_smul _ _ _).symm
  rw [hE]
  have he : ‖∫ y, (ρ y*f y-ρ y*g y) • G (x,y) ∂area‖ ≤ max 0 B*(∫ y, |ρ y*f y-ρ y*g y| ∂area) := by
    refine (norm_integral_le_integral_norm _).trans ?_
    rw [← integral_const_mul]
    apply integral_mono_ae (hInt (hf.sub hg)).norm ((hf.sub hg).abs.const_mul _)
    filter_upwards [hS] with y hy
    rw [norm_smul,Real.norm_eq_abs,mul_comm]
    exact mul_le_mul_of_nonneg_right ((hB (x,y) ⟨hxS,hy⟩).trans (le_max_right _ _)) (abs_nonneg _)
  rw [Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_left he (abs_nonneg _)).trans_eq (by unfold C; ring)

/-- The true annulus gradient converges uniformly on the physical sphere
under L¹ convergence of the source density. The weighted output energy
therefore converges with any L¹-convergent bounded positive weight. -/
theorem annulus_energy_convergence (hn : 0 < n) {ρ V p : Amb n → ℝ} {A : Amb n → End n}
    (h : SmoothPair ρ A) (D : RoundDensityBounds ρ) {l s M : ℝ} (hl : 0 < l)
    {v q : ℕ → Amb n → ℝ} (hv : ∀ j, ContDiff ℝ ∞ (v j)) (hq : ∀ j, ContDiff ℝ ∞ (q j))
    (hV : MemLp V 2 (round n)) (hp : Integrable (ρ*p) (round n))
    (hBound : ∀ j x, ‖x‖ = Real.sqrt n → |v j x| ≤ M)
    (hP : Tendsto (fun j => ∫ x,|ρ x*q j x-ρ x*p x| ∂round n) atTop (𝓝 0))
    (hVlim : Tendsto (fun j => ∫ x, (v j x-V x)^2 ∂round n) atTop (𝓝 0)) :
    let L := fun f => scaledChargeAnnulus n l s ρ f
    Tendsto (fun j => ∫ x, ⟪gradS (L (q j)) x,A x (gradS (L (q j)) x)⟫_ℝ*v j x ∂weighted ρ)
      atTop (𝓝 (∫ x, ⟪gradS (L p) x,A x (gradS (L p) x)⟫_ℝ*V x ∂weighted ρ)) := by
  intro L
  let μ := weighted ρ
  let : IsProbabilityMeasure μ := h.2.2.1.1
  let Z := gradS (L p)
  let W := fun j => gradS (L (q j))
  let B := fun (Y : Amb n → Amb n) (x : Amb n) => ⟪Y x,A x (Y x)⟫_ℝ
  have hLu {u : Amb n → ℝ} (hu : Integrable (ρ*u) (round n)) : ContDiff ℝ ∞ (L u) :=
    contDiff_const.mul (chargeAnnulus_smooth_integrable hn hl hu).1
  have hqI (j : ℕ) : Integrable (ρ*q j) (round n) :=
    round_integrable_of_continuous (h.1.continuous.mul (hq j).continuous)
  have hZ := (contDiff_gradS (hLu hp)).continuous
  have hW (j : ℕ) : Continuous (W j) := (contDiff_gradS (hLu (hqI j))).continuous
  obtain ⟨C,hC,hLip⟩ := annulus_gradient_lone_lipschitz (s := s) hn hl
  obtain ⟨B₀,hB₀⟩ := (isCompact_sphere (0:Amb n) (Real.sqrt n)).exists_bound_of_continuousOn hZ.continuousOn
  let B₁ := max 0 B₀
  have hBZ (x : Amb n) (hx : ‖x‖ = Real.sqrt n) : ‖Z x‖ ≤ B₁ :=
    (hB₀ x (mem_sphere_zero_iff_norm.mpr hx)).trans (le_max_right _ _)
  let k := fun j => C*(∫ x,|ρ x*q j x-ρ x*p x| ∂round n)
  have hk : Tendsto k atTop (𝓝 0) := by simpa only [k,mul_zero] using hP.const_mul C
  have hk₀ (j : ℕ) : 0 ≤ k j := mul_nonneg hC (integral_nonneg fun _ => abs_nonneg _)
  have hLip' (j : ℕ) (x : Amb n) (hx : ‖x‖ = Real.sqrt n) : ‖W j x-Z x‖ ≤ k j :=
    hLip (hqI j) hp hx
  have hVq (j : ℕ) : MemLp (v j) 2 (round n) :=
    memLp_roundSupport (round_support n) (hv j).continuous
  have hVqτ (j : ℕ) : MemLp (v j) 2 μ :=
    (hVq j).of_measure_le_smul ENNReal.ofReal_ne_top D.weighted_le
  have hVτ : MemLp V 2 μ := hV.of_measure_le_smul ENNReal.ofReal_ne_top D.weighted_le
  have hMass := sq_integral_tendsto_weighted D hVq hV
    (by simpa only [Real.norm_eq_abs,sq_abs] using hVlim)
  have hLone : Tendsto (fun j => ∫ x, |v j x-V x| ∂μ) atTop (𝓝 0) :=
    Endpoint.tendsto_integral_abs_of_tendsto_integral_sq (fun _ => μ) (fun j x => v j x-V x)
      (by norm_num : 0 ≤ (1:ℝ)) (fun _ => by rw [measure_univ,ENNReal.toReal_one])
      (fun j => (((hVqτ j).sub hVτ).integrable (by norm_num)).abs)
      (fun j => ((hVqτ j).sub hVτ).integrable_sq)
      (by simpa only [Real.norm_eq_abs,sq_abs] using hMass)
  have hBC {Y : Amb n → Amb n} (hY : Continuous Y) : Continuous (B Y) :=
    hY.inner (h.2.1.continuous.clm_apply hY)
  have hIn (j : ℕ) : Integrable (fun x => B (W j) x*v j x) μ :=
    h.2.2.1.integrable ((hBC (hW j)).mul (hv j).continuous)
  have hOut : Integrable (fun x => B Z x*V x) μ := by
    obtain ⟨D,hD⟩ := norm_ae_bounded_round h.2.2.1.2.1 (hBC hZ).continuousOn
    apply ((hVτ.integrable (by norm_num)).norm.const_mul D).mono'
      ((hBC hZ).aestronglyMeasurable.mul hVτ.aestronglyMeasurable)
    filter_upwards [hD] with x hx
    change ‖B Z x*V x‖ ≤ D*‖V x‖
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)
  have hUp := (hk.mul (hk.const_add (2*B₁))).const_mul M |>.add (hLone.const_mul (B₁^2))
  simp only [mul_zero,zero_mul,add_zero] at hUp
  apply tendsto_iff_norm_sub_tendsto_zero.2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hUp
    (fun _ => norm_nonneg _) (fun j => ?_)
  change ‖(∫ x, B (W j) x*v j x ∂μ)-(∫ x,B Z x*V x ∂μ)‖ ≤ _
  rw [Real.norm_eq_abs,← integral_sub (hIn j) hOut]
  refine abs_integral_le_integral_abs.trans ?_
  let P := M*(k j*(2*B₁+k j))
  let Q := fun x => B₁^2*|v j x-V x|
  have hQ : Integrable Q μ := (((hVqτ j).sub hVτ).integrable (by norm_num)).abs.const_mul _
  have he : (∫ x, P+Q x ∂μ) = P+B₁^2*(∫ x,|v j x-V x| ∂μ) := by
    rw [integral_add (integrable_const P) hQ]
    have hConst : (∫ _ : Amb n,P ∂μ) = P := by simp
    rw [hConst,← integral_const_mul]
  rw [← he]
  apply integral_mono_ae ((hIn j).sub hOut).abs ((integrable_const P).add hQ)
  filter_upwards [h.2.2.1.2.1,h.2.2.1.2.2.2.1] with x hx hA
  have hA₁ := Smoothing.admissible_norm_le hA
  have hNorm (v : Amb n) : ‖A x v‖ ≤ ‖v‖ :=
    ((A x).le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) hA₁)
  have hWb : ‖W j x‖ ≤ B₁+k j := by
    rw [show W j x = Z x+(W j x-Z x) by abel]
    exact (norm_add_le _ _).trans (add_le_add (hBZ x hx) (hLip' j x hx))
  have hZb : |B Z x| ≤ B₁^2 := by
    unfold B
    rw [pow_two]
    exact (abs_real_inner_le_norm _ _).trans
      (mul_le_mul (hBZ x hx) ((hNorm _).trans (hBZ x hx)) (norm_nonneg _) (le_max_left _ _))
  have hDiff : |B (W j) x-B Z x| ≤ k j*(2*B₁+k j) := by
    have he' : B (W j) x-B Z x =
        ⟪W j x-Z x,A x (W j x)⟫_ℝ+⟪Z x,A x (W j x-Z x)⟫_ℝ := by
      dsimp only [B]
      rw [inner_sub_left,map_sub,inner_sub_right]
      ring
    rw [he']
    refine (abs_add_le _ _).trans (add_le_add
      ((abs_real_inner_le_norm _ _).trans (mul_le_mul (hLip' j x hx) ((hNorm _).trans hWb)
        (norm_nonneg _) (hk₀ j)))
      ((abs_real_inner_le_norm _ _).trans (mul_le_mul (hBZ x hx) ((hNorm _).trans (hLip' j x hx))
        (norm_nonneg _) (le_max_left _ _)))) |>.trans_eq ?_
    ring
  change |B (W j) x*v j x-B Z x*V x| ≤ P+Q x
  rw [show B (W j) x*v j x-B Z x*V x =
      (B (W j) x-B Z x)*v j x+B Z x*(v j x-V x) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  unfold P Q
  exact add_le_add ((mul_le_mul hDiff (hBound j x hx) (abs_nonneg _)
    (mul_nonneg (hk₀ j) (by positivity))).trans_eq (mul_comm _ _))
    (mul_le_mul_of_nonneg_right hZb (abs_nonneg _))

end YauGap.Recovery
