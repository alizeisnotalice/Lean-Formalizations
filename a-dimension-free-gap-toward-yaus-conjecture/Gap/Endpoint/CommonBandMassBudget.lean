module

public import Gap.Endpoint.CommonBandVolume
public import Gap.Endpoint.CommonLawMassBudget
public import Gap.Endpoint.BandVolumeDerivative

@[expose] public noncomputable section

namespace YauGap.Endpoint

open MeasureTheory Filter Set Geometry Moving Selection Transport
open scoped ContDiff ENNReal

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}
  {hn : 0 < n} {p : RoundDensityBounds ρ} {h : SmoothPair ρ A} {s : ℝ} {ι : Type*}

/-- A common scalar mass budget for the fixed law and its auxiliary
correction. This budget only contains norms on the original
probability law. -/
def CommonPhysicalSources.volumeBandBudget (Q : CommonPhysicalSources hn p h s ι) : ℝ :=
  ∑ i ∈ Q.indices, Q.c i*((1+commonAuxiliaryCorrectionCoeff (Q.component i).ε)*
    (Q.component i).M^2*‖weightedH2Value p (Q.component i).q‖^2)

def bandRoundVolumeConstant (c C : ℝ) : ℝ :=
  (2/c)*((96/92 : ℝ)*
    (2*Real.exp 2*(20*(1+Real.log (C/c)+(52:ℝ)*Real.log 2))*240001*15360001^2)+
    (96/91 : ℝ)/4)

/-- Scalar common budget form of the volume line in (M:6), with the
fixed weights already included. -/
theorem CommonPhysicalSources.band_round_volume_budget
    (Q : CommonPhysicalSources hn p h s ι) (hs : 0 < s)
    {c C T : ℝ} (hc : 0 < c) (hcc : c ≤ C) (hT : 0 < T) (hT₁ : T ≤ 1)
    (hTU : 2*T ≤ Q.U) (hTail : (2/3:ℝ)*(T^96/Q.U^144) ≤ c/2) :
    (∫⁻ t, ENNReal.ofReal (s/t)*(round n) (centralBand c C s Q.scale t) ∂logTime T) ≤
      ENNReal.ofReal (bandRoundVolumeConstant c C*Q.volumeBandBudget) := by
  let J := 2*Real.exp 2*(20*(1+Real.log (C/c)+(52:ℝ)*Real.log 2))*240001*15360001^2
  let K := ∑ i ∈ Q.indices, Q.c i*(commonAuxiliaryCorrectionCoeff (Q.component i).ε*
    (Q.component i).M^2*‖weightedH2Value p (Q.component i).q‖^2)
  let B := ∑ i ∈ Q.indices, Q.c i*((Q.component i).M^2*‖weightedH2Value p (Q.component i).q‖^2)
  have hJ : 0 ≤ J := by
    have := Real.log_nonneg ((one_le_div hc).mpr hcc)
    have := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)
    unfold J
    positivity
  have hCoeff (i : ι) : 0 ≤ commonAuxiliaryCorrectionCoeff (Q.component i).ε := by
    unfold commonAuxiliaryCorrectionCoeff
    positivity
  have hB : 0 ≤ B := Finset.sum_nonneg fun i hi =>
    mul_nonneg (Q.positive i hi).le (mul_nonneg (sq_nonneg _) (sq_nonneg _))
  have hK : 0 ≤ K := Finset.sum_nonneg fun i hi =>
    mul_nonneg (Q.positive i hi).le (mul_nonneg (mul_nonneg (hCoeff i) (sq_nonneg _)) (sq_nonneg _))
  have hKB : Q.volumeBandBudget = B+K := by
    unfold CommonPhysicalSources.volumeBandBudget B K
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  apply (Q.band_round_volume_logTime_bound hs hc hcc hT hT₁ hTU hTail).trans
  have hLaw := Q.law_mass_sq_budget hs.le
  apply (mul_le_mul' (le_rfl : ENNReal.ofReal (2/c) ≤ ENNReal.ofReal (2/c))
    (add_le_add (mul_le_mul' hLaw le_rfl) le_rfl)).trans
  change ENNReal.ofReal (2/c)*(ENNReal.ofReal B*ENNReal.ofReal ((96/92 : ℝ)*J)+
    ENNReal.ofReal ((96/91:ℝ)*(K/4))) ≤ _
  rw [← ENNReal.ofReal_mul hB,← ENNReal.ofReal_add
    (mul_nonneg hB (mul_nonneg (by norm_num) hJ)) (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  rw [hKB]
  unfold bandRoundVolumeConstant
  rw [mul_assoc (2/c)]
  change (2/c)*(B*((96/92:ℝ)*J)+(96/91:ℝ)*(K/4)) ≤
    (2/c)*(((96/92:ℝ)*J+(96/91:ℝ)/4)*(B+K))
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  nlinarith only [mul_nonneg hB (by norm_num : (0:ℝ) ≤ (96/91)/4),
    mul_nonneg hK (mul_nonneg (by norm_num : (0:ℝ) ≤ 96/92) hJ)]

end YauGap.Endpoint
