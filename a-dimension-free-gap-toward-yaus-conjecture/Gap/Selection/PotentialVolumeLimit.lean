module

public import Gap.Selection.PotentialGaugeEnergy

@[expose] public noncomputable section

open Filter MeasureTheory Set InnerProductSpace
open scoped ContDiff ENNReal Topology

namespace YauGap.Selection

open YauGap.Geometry YauGap.Recovery YauGap.Moving

theorem centered_round_trace_energy :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ n : ℕ, 2 ≤ n → ∀ (τ : Measure (Amb n)) (A : Amb n → End n),
    IsStress τ A → ∀ w : Amb n → ℝ, ContDiff ℝ ∞ w →
      let m := ∫ x,w x ∂round n
      let E := ∫ x,‖gradS w x‖^2 ∂round n
      massSq (round n) (fun x => w x-m) ≤ 2*E ∧ massSq τ (fun x => w x-m) ≤ D*E := by
  obtain ⟨D,hD,hTrace⟩ := round_scalar_trace_corollary
  refine ⟨3*D^2,by positivity,?_⟩
  intro n hn τ A hS w hw
  let m := ∫ x,w x ∂round n
  let q x := w x-m
  let E := ∫ x,‖gradS w x‖^2 ∂round n
  have hn₀ : 0 < n := Nat.lt_of_lt_of_le (by decide) hn
  have hE : 0 ≤ E := integral_nonneg fun _ => sq_nonneg _
  have hq : ContDiff ℝ ∞ q := hw.sub contDiff_const
  have hVar : massSq (round n) q ≤ 2*E := round_poincare_absolute hn hw
  refine ⟨hVar,?_⟩
  have hGrad : gradS q = gradS w := by
    funext x
    unfold gradS gradient
    rw [show q = fun y => w y-m from rfl,fderiv_sub_const]
  have hTrace0 := (hTrace n hn τ A hS q hq 1 zero_lt_one le_rfl).2.1
  have hV : stressHeatLp hS (Heat.actual_heat_kernel hn₀) hq 0 =ᵐ[τ] q := by
    have h := stressHeatLp_ae hS (Heat.actual_heat_kernel hn₀) hq (t := 0) le_rfl
    have hz : heatApply (Heat.kernel n) 0 q = q := funext fun x => by simp [heatApply]
    change stressHeatLp hS (Heat.actual_heat_kernel hn₀) hq 0 =ᵐ[τ] heatApply (Heat.kernel n) 0 q at h
    rwa [hz] at h
  have hMass : ‖stressHeatLp hS (Heat.actual_heat_kernel hn₀) hq 0‖^2 = massSq τ q := by
    simpa only [massSq,Real.norm_eq_abs,sq_abs] using lp_norm_sq_eq_of_ae _ q hV
  have hRight : 0 ≤ massSq (round n) q+E := add_nonneg (massSq_nonneg _ _) hE
  change ‖stressHeatLp hS (Heat.actual_heat_kernel hn₀) hq 0‖ ≤
    D*Real.sqrt (massSq (round n) q + ∫ x,‖gradS q x‖^2 ∂round n) at hTrace0
  rw [hGrad] at hTrace0
  have hSq := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hTrace0
  rw [hMass,mul_pow,Real.sq_sqrt hRight] at hSq
  have hVg : massSq (round n) q+E ≤ 3*E := by linarith only [hVar]
  exact hSq.trans ((mul_le_mul_of_nonneg_left hVg (sq_nonneg D)).trans_eq (by ring))

private theorem massSq_sub_le_uniform_error {S : Type} [MeasurableSpace S]
    (μ : Measure S) [IsProbabilityMeasure μ] {v w : S → ℝ} (m δ : ℝ) (hδ : 0 ≤ δ)
    (hv : Integrable (fun x => (v x-m)^2) μ) (hw : Integrable (fun x => (w x-m)^2) μ)
    (hClose : ∀ x, |v x-w x| ≤ δ) :
    massSq μ (fun x => v x-m) ≤ 2*δ^2+2*massSq μ (fun x => w x-m) := by
  have hI : Integrable (fun x : S => 2*δ^2+2*(w x-m)^2) μ := (integrable_const _).add (hw.const_mul _)
  calc
    _ ≤ ∫ x : S, 2*δ^2+2*(w x-m)^2 ∂μ := by
      apply integral_mono hv hI
      intro x
      have hSq : (v x-w x)^2 ≤ δ^2 := by
        simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hClose x) 2
      nlinarith only [hSq,sq_nonneg (v x-2*w x+m)]
    _ = _ := by
      rw [integral_add (integrable_const _) (hw.const_mul _)]
      change (∫ _ : S, 2*δ^2 ∂μ)+(∫ x : S, 2*(w x-m)^2 ∂μ) =
        2*δ^2+2*(∫ x : S, (w x-m)^2 ∂μ)
      rw [integral_const_mul]
      simp [integral_const_mul]

theorem commonPotential_volume_tendsto (I : ℕ → Input) {C : ℝ} (hC : 0 ≤ C)
    (r : CommonTestResponses I C) :
    Tendsto (fun i => massSq (round (I i).dim) (fun x => Real.sqrt (r.s i)*r.a i x)) atTop (𝓝 0) := by
  let τ i := weighted (I i).ρ
  let vol i := round (I i).dim
  let v (i : ℕ) : Amb (I i).dim → ℝ := fun x => Real.sqrt (r.s i)*r.a i x
  let M i := massSq (vol i) (v i)
  have hv (i : ℕ) : ContDiff ℝ ∞ (v i) := contDiff_const.mul (r.smooth i).2.1
  change Tendsto M atTop (𝓝 0)
  apply Metric.tendsto_nhds.2
  intro ε hε
  let δ := min 1 (Real.sqrt (ε/32))
  have hδ : 0 < δ := lt_min zero_lt_one (Real.sqrt_pos.2 (by positivity))
  have hδ₁ : δ ≤ 1 := min_le_left _ _
  have hδ₂ : δ^2 ≤ ε/32 := by
    have h := pow_le_pow_left₀ hδ.le (min_le_right 1 (Real.sqrt (ε/32))) 2
    rwa [Real.sq_sqrt (by positivity : 0 ≤ ε/32)] at h
  let w i := plateauIdentity δ ∘ v i
  let m i := ∫ x,w i x ∂vol i
  let H i := ∫ x,‖gradS (w i) x‖^2 ∂vol i
  have hw (i : ℕ) : ContDiff ℝ ∞ (w i) := (plateauIdentity_smooth δ).comp (hv i)
  have hH : Tendsto H atTop (𝓝 0) := commonPotential_plateau_energy_tendsto I hC r hδ hδ₁
  obtain ⟨D,hD,hTrace⟩ := centered_round_trace_energy
  have hBound (i : ℕ) : M i ≤ 8*δ^2+4*(2+D)*H i := by
    let μ := τ i
    let ν := vol i
    have hs := (I i).pair.2.2.1
    letI : IsProbabilityMeasure μ := hs.1
    have ht (f : Amb (I i).dim → ℝ) (hf : Continuous f) : Integrable f μ := hs.integrable hf
    have ho (f : Amb (I i).dim → ℝ) (hf : Continuous f) : Integrable f ν :=
      (Smoothing.round_param _).integrable hf
    have hc (x : Amb (I i).dim) : |v i x-w i x| ≤ δ := by
      rw [abs_sub_comm]
      exact plateauIdentity_error hδ (v i x)
    have hT := hTrace (I i).dim (I i).dim_ge μ (I i).A hs (w i) (hw i)
    have hO := massSq_sub_le_uniform_error ν (m i) δ hδ.le
      (ho _ (((hv i).continuous.sub continuous_const).pow 2))
      (ho _ (((hw i).continuous.sub continuous_const).pow 2)) hc
    have hB := massSq_sub_le_uniform_error μ (m i) δ hδ.le
      (ht _ (((hv i).continuous.sub continuous_const).pow 2))
      (ht _ (((hw i).continuous.sub continuous_const).pow 2)) hc
    have hMean : (∫ x,v i x ∂μ) = 0 := by
      change (∫ x,Real.sqrt (r.s i)*r.a i x ∂τ i) = 0
      rw [integral_const_mul,(r.centered i).2.1,mul_zero]
    rw [massSq_sub_const_of_zero_mean μ (ht _ (hv i).continuous) (ht _ ((hv i).continuous.pow 2)) hMean] at hB
    have hU : M i ≤ 2*massSq ν (fun x => v i x-m i)+2*(m i)^2 := by
      have hSq : Integrable (fun x => (v i x-m i)^2) ν :=
        ho _ (((hv i).continuous.sub continuous_const).pow 2)
      have hKer : Integrable (fun x => 2*(v i x-m i)^2+2*(m i)^2) ν :=
        (hSq.const_mul 2).add (integrable_const _)
      calc
        _ ≤ ∫ x, 2*(v i x-m i)^2+2*(m i)^2 ∂ν := by
          apply integral_mono (ho _ ((hv i).continuous.pow 2)) hKer
          intro x
          change (v i x)^2 ≤ 2*(v i x-m i)^2+2*(m i)^2
          nlinarith only [sq_nonneg (v i x-2*m i)]
        _ = _ := by
          rw [integral_add (hSq.const_mul 2) (integrable_const _)]
          change (∫ x,2*(v i x-m i)^2 ∂ν)+(∫ _ : Amb (I i).dim,2*(m i)^2 ∂ν) =
            2*(∫ x,(v i x-m i)^2 ∂ν)+2*(m i)^2
          rw [integral_const_mul]
          simp
    change massSq ν (fun x => w i x-m i) ≤ 2*H i ∧
      massSq μ (fun x => w i x-m i) ≤ D*H i at hT
    nlinarith only [hO,hB,hU,hT.1,hT.2,massSq_nonneg μ (v i)]
  have hTiny : Tendsto (fun i => 4*(2+D)*H i) atTop (𝓝 0) := by
    simpa only [mul_zero] using hH.const_mul (4*(2+D))
  filter_upwards [hTiny.eventually (gt_mem_nhds (half_pos hε))] with i hi
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (massSq_nonneg (vol i) (v i))]
  linarith only [hBound i, hδ₂,hi,hε]

end YauGap.Selection
