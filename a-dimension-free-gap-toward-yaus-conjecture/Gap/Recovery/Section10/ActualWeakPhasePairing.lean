module

public import Gap.Recovery.Section10.ActualRetainedPhaseVolume
public import Gap.Endpoint.RealHeatPairing
public import Gap.Angular.WeakSobolevGreen

@[expose] public noncomputable section

namespace YauGap.Recovery

open Set Filter MeasureTheory Geometry Heat Endpoint Selection Moving Limit Components Transport
open scoped ENNReal ContDiff NNReal Topology InnerProductSpace

/-- The P32 exact weak Green identity, not the P32 estimate.
The graph solution and marker derivatives are literal H1/H2 representatives;
no unjustified smooth representative of the physical second marker is used. -/
theorem weak_round_oscillatory_heat_pairing {n : ℕ} (hn : 0 < n)
    {ρ : Amb n → ℝ} {A : Amb n → End n} (hPair : SmoothPair ρ A)
    (K : Amb n → Amb n → ℝ) (u marker amplitude : Amb n → ℝ)
    (Lreal Limag : RoundDomain n) (Dreal Dimag : Amb n → Amb n)
    (frequency s : ℝ)
    (hu : Measurable u) (huB : ∀ x, |u x| ≤ 1)
    (hm : Measurable marker) (hmB : ∀ x, |marker x| ≤ 1) (ha : Measurable amplitude)
    (hR : VolumeHOne (fun x=>marker x*Real.cos (frequency*amplitude x)) Dreal)
    (hI : VolumeHOne (fun x=>marker x*Real.sin (frequency*amplitude x)) Dimag)
    (hMarkov : ∀ᵐ y ∂weighted ρ, ∫ x, K x y ∂round n = 1)
    (hcos : Integrable
      (fun p : Amb n × Amb n => marker p.1 * Real.cos (frequency * amplitude p.1) *
        (K p.1 p.2 * u p.2 * Real.cos (frequency * amplitude p.2)))
      ((round n).prod (weighted ρ)))
    (hsin : Integrable
      (fun p : Amb n × Amb n => marker p.1 * Real.sin (frequency * amplitude p.1) *
        (K p.1 p.2 * u p.2 * Real.sin (frequency * amplitude p.2)))
      ((round n).prod (weighted ρ)))
    (hdiag : Integrable (fun p : Amb n × Amb n => u p.1 * marker p.1 * K p.2 p.1)
      ((weighted ρ).prod (round n)))
    (hEquationReal : ∀ᵐ x ∂round n,
      s * roundH2D n Lreal x = ρ x * (u x * Real.cos (frequency * amplitude x)) -
        ∫ y, K x y * u y * Real.cos (frequency * amplitude y) ∂weighted ρ)
    (hEquationImag : ∀ᵐ x ∂round n,
      s * roundH2D n Limag x = ρ x * (u x * Real.sin (frequency * amplitude x)) -
        ∫ y, K x y * u y * Real.sin (frequency * amplitude y) ∂weighted ρ) :
    let Hreal := fun x => marker x * Real.cos (frequency * amplitude x)
    let Himag := fun x => marker x * Real.sin (frequency * amplitude x)
    s * ((∫ x, ⟪roundH2Gradient Lreal x,Dreal x⟫_ℝ ∂round n) +
      ∫ x, ⟪roundH2Gradient Limag x,Dimag x⟫_ℝ ∂round n) =
      ∫ y, ∫ x, K x y * markerPhase (u y) (marker y) (marker x) frequency
        (amplitude x - amplitude y) ∂round n ∂weighted ρ := by
  let τ := weighted ρ
  let hτ : IsProbabilityMeasure τ := hPair.2.2.1.1
  let cosine := fun x => Real.cos (frequency * amplitude x)
  let sine := fun x => Real.sin (frequency * amplitude x)
  let Hreal := fun x => marker x * cosine x
  let Himag := fun x => marker x * sine x
  let sourceReal := fun x => ρ x * (u x * cosine x) - ∫ y, K x y * u y * cosine y ∂τ
  let sourceImag := fun x => ρ x * (u x * sine x) - ∫ y, K x y * u y * sine y ∂τ
  have hc : Measurable cosine := Real.continuous_cos.measurable.comp (ha.const_mul frequency)
  have hsn : Measurable sine := Real.continuous_sin.measurable.comp (ha.const_mul frequency)
  have hReal : s*(∫ x,⟪roundH2Gradient Lreal x,Dreal x⟫_ℝ∂round n)=
      ∫ x,Hreal x*sourceReal x∂round n:=by
    rw [←round_graph_green_HOne hn Lreal hR,←integral_const_mul]
    apply integral_congr_ae
    filter_upwards [hEquationReal] with x hx
    change s*(roundH2D n Lreal x*Hreal x)=Hreal x*sourceReal x
    change s*roundH2D n Lreal x=sourceReal x at hx
    rw [←mul_assoc,hx,mul_comm]
  have hImag : s*(∫ x,⟪roundH2Gradient Limag x,Dimag x⟫_ℝ∂round n)=
      ∫ x,Himag x*sourceImag x∂round n:=by
    rw [←round_graph_green_HOne hn Limag hI,←integral_const_mul]
    apply integral_congr_ae
    filter_upwards [hEquationImag] with x hx
    change s*(roundH2D n Limag x*Himag x)=Himag x*sourceImag x
    change s*roundH2D n Limag x=sourceImag x at hx
    rw [←mul_assoc,hx,mul_comm]
  have hCosProduct : Integrable
      (fun p : Amb n × Amb n => Hreal p.1 * (K p.1 p.2 * u p.2 * cosine p.2))
      ((round n).prod τ) := hcos
  have hSinProduct : Integrable
      (fun p : Amb n × Amb n => Himag p.1 * (K p.1 p.2 * u p.2 * sine p.2))
      ((round n).prod τ) := hsin
  change s * ((∫ x, ⟪roundH2Gradient Lreal x,Dreal x⟫_ℝ ∂round n) +
      ∫ x, ⟪roundH2Gradient Limag x,Dimag x⟫_ℝ ∂round n) = _
  rw [mul_add, hReal, hImag]
  have hSourceR (x : Amb n) : Hreal x * sourceReal x =
      Hreal x * (ρ x * (u x * cosine x)) - Hreal x * (∫ y, K x y * u y * cosine y ∂τ) :=
    mul_sub ..
  have hSourceI (x : Amb n) : Himag x * sourceImag x =
      Himag x * (ρ x * (u x * sine x)) - Himag x * (∫ y, K x y * u y * sine y ∂τ) :=
    mul_sub ..
  simp_rw [hSourceR, hSourceI]
  have hρI : Integrable ρ (round n):=(Geometry.isotropic_round_stress hn).integrable hPair.1.continuous
  have hDirect (f:Amb n→ℝ)(hf:Measurable f)(hfB:∀x,|f x|≤1):
      Integrable (fun x=>marker x*f x*(ρ x*(u x*f x))) (round n):=by
    apply hρI.mono' ((hm.mul hf).mul (hPair.1.continuous.measurable.mul (hu.mul hf))).aestronglyMeasurable
    filter_upwards [round_support n] with x hx
    have hρ : 0 ≤ ρ x := (hPair.2.2.2 x hx).1.le
    change |marker x * f x * (ρ x * (u x * f x))| ≤ ρ x
    simp only [abs_mul,abs_of_nonneg hρ]
    have hA : |marker x| * |f x| ≤ 1 := mul_le_one₀ (hmB x) (abs_nonneg _) (hfB x)
    have hB : |u x| * |f x| ≤ 1 := mul_le_one₀ (huB x) (abs_nonneg _) (hfB x)
    exact (mul_le_mul hA (mul_le_of_le_one_right hρ hB)
      (mul_nonneg hρ (mul_nonneg (abs_nonneg _) (abs_nonneg _))) zero_le_one).trans_eq (one_mul _)
  have hDirectR : Integrable (fun x => Hreal x * (ρ x * (u x * cosine x))) (round n) :=
    hDirect cosine hc (fun x=>Real.abs_cos_le_one _)
  have hDirectI : Integrable (fun x => Himag x * (ρ x * (u x * sine x))) (round n) :=
    hDirect sine hsn (fun x=>Real.abs_sin_le_one _)
  have hHeatR : Integrable (fun x => Hreal x * (∫ y, K x y * u y * cosine y ∂τ)) (round n) := by
    apply hCosProduct.integral_prod_left.congr
    exact Filter.Eventually.of_forall fun x => integral_const_mul (Hreal x) _
  have hHeatI : Integrable (fun x => Himag x * (∫ y, K x y * u y * sine y ∂τ)) (round n) := by
    apply hSinProduct.integral_prod_left.congr
    exact Filter.Eventually.of_forall fun x => integral_const_mul (Himag x) _
  rw [integral_sub hDirectR hHeatR, integral_sub hDirectI hHeatI]
  rw [sub_add_sub_comm, ← integral_add hDirectR hDirectI]
  have htrig (x : Amb n) : Hreal x * (ρ x * (u x * cosine x)) +
      Himag x * (ρ x * (u x * sine x)) = ρ x * (u x * marker x) := by
    have hSq : cosine x ^ 2 + sine x ^ 2 = 1 := Real.cos_sq_add_sin_sq _
    change marker x * cosine x * (ρ x * (u x * cosine x)) +
      marker x * sine x * (ρ x * (u x * sine x)) = _
    linear_combination (ρ x * u x * marker x) * hSq
  simp_rw [htrig]
  rw [← Geometry.weighted_integral_eq_mul hPair]
  exact real_heat_marker_pairing (round n) τ K u marker amplitude frequency hMarkov hcos hsin hdiag

end YauGap.Recovery
