module

public import Gap.Selection.LocalizedHeatBandSum
public import Gap.Selection.PotentialPairing

@[expose] public noncomputable section

open Filter Set Function MeasureTheory InnerProductSpace
open scoped ENNReal Topology InnerProductSpace

namespace YauGap.Selection

variable {A J : Type*} [MeasurableSpace A] [Countable J]
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MeasurableSpace V] [BorelSpace V]
variable {n : ℕ}

theorem integrate_occupied_jet_bands_integrable (ν : Measure A) [SFinite ν]
    {B : J → Set (A × Amb n)} (hB : ∀ j, MeasurableSet (B j))
    (hD : ∀ r, Pairwise (Disjoint on fun j => {x | (r,x) ∈ B j}))
    (hCover : ∀ r, (⋃ j, {x | (r,x) ∈ B j}) = (univ : Set (Amb n)))
    {M : ℝ} (hM : 0 ≤ M)
    (hOcc : ∀ j, ∀ᵐ x ∂round n, ν {r | (r,x) ∈ B j} ≤ ENNReal.ofReal M)
    {U : A → Amb n → V} (hU : StronglyMeasurable (uncurry U))
    (hU₂ : ∀ r, Integrable (fun x => ‖U r x‖^2) (round n))
    {W : Amb n → V} (hW : StronglyMeasurable W)
    (hW₂ : Integrable (fun x => ‖W x‖^2) (round n))
    {g : A → ℝ} (hg : Integrable g ν) (hg₀ : ∀ᵐ r ∂ν, 0 ≤ g r)
    {w : J → ℝ} (hw : Summable w) (hw₀ : ∀ j, 0 ≤ w j)
    (hLoc : ∀ j, ∀ᵐ r ∂ν,
      (∫ x in {x | (r,x) ∈ B j}, ‖U r x‖^2 ∂round n) ≤ (w j)^2*g r) :
    Integrable (fun r => ∫ x,⟪U r x,W x⟫_ℝ ∂round n) ν ∧
    |∫ r,∫ x,⟪U r x,W x⟫_ℝ ∂round n ∂ν| ≤
      (∑' j,w j)*(Real.sqrt M*Real.sqrt (∫ r,g r ∂ν)*Real.sqrt (∫ x,‖W x‖^2 ∂round n)) := by
  let S (j : J) (r : A) := {x | (r,x) ∈ B j}
  let P (r : A) (x : Amb n) := ⟪U r x,W x⟫_ℝ
  let F j r := ∫ x in S j r,P r x ∂round n
  have hSm (j : J) (r : A) : MeasurableSet (S j r) :=
    (hB j).preimage (measurable_const.prodMk measurable_id)
  have hPc : StronglyMeasurable (uncurry P) := hU.inner (hW.comp_measurable measurable_snd)
  have hFm (j : J) : AEStronglyMeasurable (F j) ν := by
    have hEq : F j = fun r => ∫ x,(B j).indicator (uncurry P) (r,x) ∂round n := by
      funext r
      change (∫ x in S j r,P r x ∂round n) = _
      rw [← integral_indicator (hSm j r)]
      rfl
    rw [hEq]
    exact ((hPc.indicator (hB j)).integral_prod_right
      (f := fun r x => (B j).indicator (uncurry P) (r,x))).aestronglyMeasurable
  have hPf (r : A) : Integrable (P r) (round n) := by
    have hh := (integral_sqrt_mul_sqrt (round n) (hU₂ r) hW₂
      (ae_of_all _ fun _ => sq_nonneg _) (ae_of_all _ fun _ => sq_nonneg _)).1
    apply hh.mono' (hPc.comp_measurable (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    exact ae_of_all _ fun x => by
      change ‖⟪U r x,W x⟫_ℝ‖ ≤ Real.sqrt (‖U r x‖^2)*Real.sqrt (‖W x‖^2)
      rw [Real.sqrt_sq (norm_nonneg _),Real.sqrt_sq (norm_nonneg _),Real.norm_eq_abs]
      exact abs_real_inner_le_norm _ _
  have hPair (j : J) : ∀ᵐ r ∂ν, |F j r| ≤ w j*(Real.sqrt (g r)*
      Real.sqrt (∫ x in S j r,‖W x‖^2 ∂round n)) := by
    filter_upwards [hLoc j,hg₀] with r hr hgr
    have hI := (hU₂ r).integrableOn (s := S j r)
    have hJ := hW₂.integrableOn (s := S j r)
    have h := integral_inner_abs_le_norm_factors hI hJ
    have hK := Real.sqrt_le_sqrt hr
    rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (hw₀ j)] at hK
    exact h.trans ((mul_le_mul_of_nonneg_right hK (Real.sqrt_nonneg _)).trans_eq (by ring))
  have hSum (r : A) : (∫ x,P r x ∂round n) = ∑' j,F j r := by
    have h := integral_iUnion (μ := round n) (f := P r) (hSm · r) (hD r) (hPf r).integrableOn
    simpa only [S,F,hCover r,Measure.restrict_univ] using h
  have hAll := integral_moving_band_dual_sum_integrable ν (round n) hB hM hOcc
    (hW.norm.pow 2).measurable hW₂ (fun _ => sq_nonneg _) hg hg₀ hw hw₀ hFm hPair
  refine ⟨⟨hPc.integral_prod_right.aestronglyMeasurable,?_⟩,?_⟩
  · change HasFiniteIntegral (fun r => ∫ x,P r x ∂round n) ν
    simp_rw [hSum]
    exact hAll.1
  · change |∫ r,∫ x,P r x ∂round n ∂ν| ≤ _
    simp_rw [hSum]
    exact hAll.2

theorem integrate_occupied_jet_bands (ν : Measure A) [SFinite ν]
    {B : J → Set (A × Amb n)} (hB : ∀ j, MeasurableSet (B j))
    (hD : ∀ r, Pairwise (Disjoint on fun j => {x | (r,x) ∈ B j}))
    (hCover : ∀ r, (⋃ j, {x | (r,x) ∈ B j}) = (univ : Set (Amb n)))
    {M : ℝ} (hM : 0 ≤ M)
    (hOcc : ∀ j, ∀ᵐ x ∂round n, ν {r | (r,x) ∈ B j} ≤ ENNReal.ofReal M)
    {U : A → Amb n → V} (hU : StronglyMeasurable (uncurry U))
    (hU₂ : ∀ r, Integrable (fun x => ‖U r x‖^2) (round n))
    {W : Amb n → V} (hW : StronglyMeasurable W)
    (hW₂ : Integrable (fun x => ‖W x‖^2) (round n))
    {g : A → ℝ} (hg : Integrable g ν) (hg₀ : ∀ᵐ r ∂ν, 0 ≤ g r)
    {w : J → ℝ} (hw : Summable w) (hw₀ : ∀ j, 0 ≤ w j)
    (hLoc : ∀ j, ∀ᵐ r ∂ν,
      (∫ x in {x | (r,x) ∈ B j}, ‖U r x‖^2 ∂round n) ≤ (w j)^2*g r) :
    |∫ r,∫ x,⟪U r x,W x⟫_ℝ ∂round n ∂ν| ≤
      (∑' j,w j)*(Real.sqrt M*Real.sqrt (∫ r,g r ∂ν)*Real.sqrt (∫ x,‖W x‖^2 ∂round n)) :=
  (integrate_occupied_jet_bands_integrable ν hB hD hCover hM hOcc hU hU₂ hW hW₂ hg hg₀ hw hw₀ hLoc).2

end YauGap.Selection
