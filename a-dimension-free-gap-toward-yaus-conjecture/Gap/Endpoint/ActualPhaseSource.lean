module

public import Gap.Endpoint.ActualPhaseVolumeBracket
public import Gap.Endpoint.ActualActivationSupport

@[expose] public noncomputable section

namespace YauGap.Endpoint

open MeasureTheory Filter Set Geometry Moving Selection Components
open scoped ENNReal ContDiff

/-- The actual activation multiplied by any scalar phase of modulus
at most one has the physical (M:16) source condition. -/
theorem actual_activation_phase_source {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}
    {hn : 0 < n} {p : RoundDensityBounds ρ} {h : SmoothPair ρ A} {s : ℝ} {ι : Type*}
    (S : CommonPhysicalSources hn p h s ι) (hs : 0 < s)
    {i : ι} (hi : i ∈ S.indices) (hb : (S.component i).b < 1/16)
    {K t : ℝ} (hK : 0 < K) {z : Amb n → Fin 5 → ℝ} (hm : Measurable z)
    (hZ₂ : ∀ x, z x 2 = weightedH2Value p (S.component i).u x)
    (hZ₄ : ∀ x, z x 4 = S.scale t x/s)
    {P : Amb n → ℝ} (hP : Measurable P) (hPB : ∀ x, |P x| ≤ 1) :
    let w x := activatedFactor K (z x)
    let g x := w x*P x
    let a := S.c i*(5/16-(S.component i).b)^4
    Source S (1/8) 16 t g ∧ MemLp (ρ*g) 2 (round n) ∧ cost S g ≤ a⁻¹*massSq (weighted ρ) w := by
  let w x := activatedFactor K (z x)
  let g x := w x*P x
  let a := S.c i*(5/16-(S.component i).b)^4
  have ha : 0 < a := mul_pos (S.positive i hi) (pow_pos (by linarith only [hb]) 4)
  have hw₀ (x : Amb n) : 0 ≤ w x := risingCutoff_nonneg _ _ _
  have hw₁ (x : Amb n) : w x ≤ 1 := risingCutoff_le_one _ _ _
  have hw : Measurable w :=
    ((risingCutoff_smooth (1/3) (2/3)).continuous.measurable.comp
      (activationWeight_smooth K).continuous.measurable).comp hm
  have hg : Measurable g := hw.mul hP
  have hg₁ (x : Amb n) : |g x| ≤ |w x| := by
    change |w x*P x| ≤ _
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (hPB x)
  have hPos (x : Amb n) (hx : g x ≠ 0) :
      x ∈ centralBand (1/8) 16 s S.scale t ∧ a ≤ S.weight x := by
    have h₁ : activationWeight K (z x) ≠ 0 := by
      intro hwEq
      apply hx
      have hZero : w x=0 := by
        unfold w activatedFactor
        rw [hwEq,risingCutoff_zero (by norm_num : (1/3:ℝ) < 2/3) (by norm_num : (0:ℝ) ≤ 1/3)]
      simp only [g,hZero,zero_mul]
    obtain ⟨_,_,hz₂,_,hz₄⟩ := activationWeight_support hK h₁
    rw [hZ₂] at hz₂
    rw [hZ₄] at hz₄
    have ha' : 0 ≤ (5/16:ℝ)-(S.component i).b := by linarith only [hb]
    refine ⟨⟨(le_div_iff₀ hs).mp (by linarith only [hz₄.1]),
      (div_le_iff₀ hs).mp (by linarith only [hz₄.2])⟩,?_⟩
    exact S.weight_ge_component hi x ha' (by linarith only [hz₂])
  let _ : IsProbabilityMeasure (weighted ρ) := h.2.2.1.1
  have hwLp : MemLp w 2 (weighted ρ) := MemLp.of_bound hw.aestronglyMeasurable 1
    (Eventually.of_forall fun x => by rw [Real.norm_of_nonneg (hw₀ x)]; exact hw₁ x)
  have hgB (x : Amb n) : |g x| ≤ 1 :=
    (hg₁ x).trans (by rw [abs_of_nonneg (hw₀ x)]; exact hw₁ x)
  have hCost : Integrable (fun x => (g x)^2/S.weight x) (weighted ρ) := by
    refine (integrable_const a⁻¹).mono'
      (((hg.pow_const (2:ℕ)).aemeasurable.div (S.weight_bounded hs.le).2.1.aemeasurable).aestronglyMeasurable) ?_
    apply Eventually.of_forall
    intro x
    by_cases hx : g x = 0
    · simp [hx,inv_nonneg.mpr ha.le]
    have hW : 0 < S.weight x := ha.trans_le (hPos x hx).2
    rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg _) hW.le),← one_div]
    exact (div_le_div_of_nonneg_right (by
      rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (hgB x)) hW.le).trans
      (div_le_div_of_nonneg_left zero_le_one ha (hPos x hx).2)
  have hSource : Source S (1/8) 16 t g := ⟨hg,
    fun x _ hx => by by_contra! hy; exact hx (hPos x hy).1,
    Eventually.of_forall fun x hx => by by_contra! hy; have hh := (hPos x hy).2; rw [hx] at hh; linarith only [ha,hh],
    hCost⟩
  have hρ : MemLp ρ 2 (round n) := memLp_roundSupport (round_support n) h.1.continuous
  have hL : MemLp (ρ*g) 2 (round n) := by
    refine (hρ.norm).mono' ((h.1.continuous.measurable.mul hg).aestronglyMeasurable) ?_
    exact Eventually.of_forall fun x => by
      change ‖ρ x*g x‖ ≤ ‖ρ x‖
      rw [norm_mul,Real.norm_eq_abs (g x)]
      exact mul_le_of_le_one_right (norm_nonneg _) (hgB x)
  exact ⟨hSource,hL,actual_phase_cost_le_activation_mass S hs.le ha hSource hwLp
    (Eventually.of_forall hg₁) (Eventually.of_forall fun x hx => (hPos x hx).2)⟩

end YauGap.Endpoint
