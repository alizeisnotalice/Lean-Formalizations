module

public import Gap.Selection.WeakMajorantTrace

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal Topology BigOperators

namespace YauGap.Selection

theorem weakMajorant_smooth_cutoff_tail :
    ∀ K : ℝ, 0 ≤ K → ∃ C : ℝ, 0 ≤ C ∧
    ∀ n : ℕ, 2 ≤ n → ∀ (ρ : Amb n → ℝ) (A : Amb n → End n),
    SmoothPair ρ A → ∀ (ν : Measure (Amb n)) [IsFiniteMeasure ν],
    (∀ᵐ x ∂ν, ‖x‖ = Real.sqrt n) → ν ≪ round n → WeakMajorant ν A → ν.real univ ≤ 25/9 → ∀ v : Amb n → ℝ,
    ContDiff ℝ ∞ v → cutoffEnergy v ≤ K → ∀ J : ℕ, 3 ≤ J →
    ∃ j ∈ Finset.Icc J (2*J), amplitude j^2 *
      (∫ x, (amplitudeCutoff (amplitude j) (v x))^2 ∂ν) ≤ C*(J:ℝ)^(-1/8:ℝ) := by
  intro K hK
  obtain ⟨B,hB,hDeriv⟩ := amplitudeCutoff_deriv_bound
  obtain ⟨D,hD,hTrace⟩ := weakMajorant_trace
  let M := max 1 ((16/3+B^2)*K)
  have hM : 1 ≤ M := le_max_left _ _
  have hM₀ : 0 ≤ M := zero_le_one.trans hM
  refine ⟨D*(8*Real.exp 1*M), by positivity,?_⟩
  intro n hn ρ A hPair ν hFinite hν hAC hGen hMass v hv hvK J hJ
  have hBudget : (16/3+B^2)*cutoffEnergy v ≤ M :=
    (mul_le_mul_of_nonneg_left hvK (by positivity)).trans (le_max_right _ _)
  obtain ⟨j,hj,hSmall⟩ := exists_small_amplitude_cutoffEnergy hJ hv hB hDeriv hM₀ hBudget
  let F := amplitudeCutoff (amplitude j) ∘ v
  let L := amplitude j
  let p := 2*(J:ℝ)
  have hp : 3 ≤ p := by
    have hh : 3 ≤ (J:ℝ) := by exact_mod_cast hJ
    unfold p
    linarith
  have hF : ContDiff ℝ ∞ F := (amplitudeCutoff_smooth L).comp hv
  have hF₁ (x : Amb n) (_ : ‖x‖ = Real.sqrt n) : |F x| ≤ 1 := by
    have h := amplitudeCutoff_range (amplitude_pos j) (v x)
    exact (abs_of_nonneg h.1).trans_le h.2
  have h := hTrace n hn ρ A hPair ν hν hGen hMass p hp F hF hF₁
  change (∫ x, F x^2 ∂ν) ≤ D*p^(7/8:ℝ)*(cutoffEnergy F)^(1-1/p:ℝ) at h
  have hGain := amplitude_gain_arithmetic hJ (Finset.mem_Icc.mp hj).2 (U := cutoffEnergy F)
    hM (cutoffEnergy_nonneg F) hSmall
  refine ⟨j,hj,?_⟩
  change L^2*(∫ x, F x^2 ∂ν) ≤ _
  calc
    _ ≤ L^2*(D*p^(7/8:ℝ)*(cutoffEnergy F)^(1-1/p:ℝ)) :=
      mul_le_mul_of_nonneg_left h (sq_nonneg _)
    _ = D*(L^2*p^(7/8:ℝ)*(cutoffEnergy F)^(1-1/p:ℝ)) := by ring
    _ ≤ D*((8*Real.exp 1*M)*(J:ℝ)^(-1/8:ℝ)) := mul_le_mul_of_nonneg_left hGain hD
    _ = _ := by ring

theorem weakMajorant_hOne_cutoff_tail :
    ∀ K : ℝ, 0 ≤ K → ∃ C : ℝ, 0 ≤ C ∧
    ∀ n : ℕ, 2 ≤ n → ∀ (ρ : Amb n → ℝ) (A : Amb n → End n),
    SmoothPair ρ A → ∀ (ν : Measure (Amb n)) [IsFiniteMeasure ν],
    (∀ᵐ x ∂ν, ‖x‖ = Real.sqrt n) → ν ≪ round n → WeakMajorant ν A → ν.real univ ≤ 25/9 → ∀ (v : Amb n → ℝ) (dv : Amb n → Amb n),
    VolumeHOne v dv → (∫ x, v x^2 ∂round n) + (∫ x, ‖dv x‖^2 ∂round n) ≤ K^2 →
    ∀ J : ℕ, 3 ≤ J → ∃ j ∈ Finset.Icc J (2*J), amplitude j^2 *
      (∫ x, (amplitudeCutoff (amplitude j) (v x))^2 ∂ν) ≤ C*(J:ℝ)^(-1/8:ℝ) := by
  intro K hK
  obtain ⟨C,hC,h⟩ := weakMajorant_smooth_cutoff_tail (2*(K^2+1)) (by positivity)
  refine ⟨C,hC,?_⟩
  intro n hn ρ A hPair ν hFinite hν hAC hGen hMass v dv hv hvK J hJ
  let I := Finset.Icc J (2*J)
  let M := C*(J:ℝ)^(-1/8:ℝ)
  obtain ⟨f,hf,hAe,hEb⟩ := volumeHOne_smooth_bounded_ae hv hvK
  by_contra! hNone
  have hAll : ∀ᶠ i in atTop, ∀ j ∈ I, M < amplitude j^2 *
      (∫ x, (amplitudeCutoff (amplitude j) (f i x))^2 ∂ν) := by
    apply I.eventually_all.mpr
    intro j hj
    have hLimit := (cutoff_integral_tendsto hAC hf hAe
      (amplitude_pos j)).const_mul (amplitude j^2)
    exact hLimit.eventually_const_lt (hNone j hj)
  have hbad := (hAll.and hEb).exists
  obtain ⟨i,hi,hEi⟩ := hbad
  obtain ⟨j,hj,hij⟩ := h n hn ρ A hPair ν hν hAC hGen hMass (f i) (hf i) hEi J hJ
  exact (not_lt_of_ge hij) (hi j hj)

end YauGap.Selection
