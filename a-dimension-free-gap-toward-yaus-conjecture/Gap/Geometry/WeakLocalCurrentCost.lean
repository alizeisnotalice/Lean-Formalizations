module

public import Gap.Geometry.LocalCurrentDual
public import Gap.Geometry.LocalizedVectorCauchy
public import Gap.Selection.PotentialPairing

/-! # Intrinsic rank-one local dual of an actual weak derivative source -/

@[expose] public noncomputable section

open MeasureTheory Filter Set InnerProductSpace YauGap.Selection YauGap.Recovery
  YauGap.Moving YauGap.Heat YauGap.Endpoint
open scoped ContDiff InnerProductSpace
namespace YauGap.Geometry

variable {n : ℕ} {ρ W : Amb n → ℝ} {A : Amb n → End n}

set_option maxHeartbeats 750000 in
theorem local_weak_current_source_dual (hn : 0 < n) (pair : SmoothPair ρ A)
    {B : Set (Amb n)} (hB : MeasurableSet B) (hW : Measurable W) (hp : ∀ x, 0 ≤ W x)
    {d : Amb n → Amb n} (hd : Measurable d)
    (hRB : ∀ᵐ x ∂weighted ρ, x ∉ B → A x (d x) = 0)
    (hR₀ : ∀ᵐ x ∂(weighted ρ).restrict B, W x = 0 → A x (d x) = 0)
    (hBudget : Integrable (fun x => ⟪A x (d x),d x⟫_ℝ/W x) (weighted ρ))
    (hMass : Integrable W ((weighted ρ).restrict B))
    {D s t h : ℝ} (hD : 0 ≤ D) (hs : 0 < s) (ht : 0 < t) (hh : 0 < h) (hh₁ : h ≤ 1)
    (hDensity : ∀ l > 0, l ≤ t → ∀ y, ‖y‖ = Real.sqrt n →
      (∫ x, kernel n l x y ∂centralDensityLaw (weighted ρ) W B) ≤ D*(s/t)*(t/l)^(51/100 : ℝ)) :
    RankOne.DualBound (h*t) (fun x => ρ x • A x (d x))
      (Real.sqrt (localTraceConstant*D*s*h^(49/100 : ℝ)*
        (∫ x, ⟪A x (d x),d x⟫_ℝ/W x ∂weighted ρ))) := by
  let ν := weighted ρ
  let σ := centralDensityLaw ν W B
  let R (x : Amb n) := A x (d x)
  let E (x : Amb n) := ‖R x‖^2/W x
  let M := localTraceConstant*D*s*h^(49/100 : ℝ)
  let ev : End n × Amb n → Amb n := fun p => p.1 p.2
  have hev : Continuous ev := continuous_fst.clm_apply continuous_snd
  have hR : Measurable R := hev.measurable.comp (pair.2.1.continuous.measurable.prodMk hd)
  have hE : ∀ᵐ x ∂ν, E x ≤ ⟪A x (d x),d x⟫_ℝ/W x := by
    filter_upwards [pair.2.2.1.2.1] with x hx
    exact div_le_div_of_nonneg_right (potential_stress_apply_sq_le (pair.2.2.2 x hx).2.1 (d x)) (hp x)
  have hE₀ (x : Amb n) : 0 ≤ E x := div_nonneg (sq_nonneg _) (hp x)
  have hM : 0 ≤ M := by unfold M; positivity [localTraceConstant_nonneg]
  have hiE : Integrable E ν := hBudget.mono' ((hR.norm.pow_const (2 : ℕ)).div hW).aestronglyMeasurable
    (hE.mono fun x hx => by rw [Real.norm_of_nonneg (hE₀ x)]; exact hx)
  have hEcost := integral_mono_ae hiE hBudget hE
  have hN : 0 ≤ (∫ x, ⟪A x (d x),d x⟫_ℝ/W x ∂ν) := (integral_nonneg hE₀).trans hEcost
  let : IsFiniteMeasure σ := isFiniteMeasure_withDensity_ofReal hMass.2
  have hSupp : ∀ᵐ x ∂σ, ‖x‖ = Real.sqrt n :=
    (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_of_ae pair.2.2.1.2.1)
  intro Y hY hTan
  have hc := localized_vector_charge_cauchy pair hB hW hp hR hY hRB hR₀ hiE hMass
  have htrace := common_restricted_vector_trace hn hSupp hY hTan hD hs ht hh hh₁ hDensity
  have hBound := mul_le_mul (Real.sqrt_le_sqrt hEcost) (Real.sqrt_le_sqrt htrace)
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hH : 0 ≤ RankOne.hOne (h*t) Y := Real.sqrt_nonneg _
  rw [Real.sqrt_mul hM,Real.sqrt_sq hH] at hBound
  change |∫ x,⟪ρ x • R x,Y x⟫_ℝ ∂round n| ≤ _
  simp_rw [real_inner_smul_left]
  refine (hc.trans hBound).trans_eq ?_
  rw [Real.sqrt_mul hM]
  ring

end YauGap.Geometry
