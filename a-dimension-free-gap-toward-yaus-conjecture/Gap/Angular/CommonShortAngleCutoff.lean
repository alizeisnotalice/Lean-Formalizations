module

public import Gap.Geometry.CommonAngularCutoffPoint
public import Gap.Geometry.CommonSignedParetoW20

open MeasureTheory Filter Set InnerProductSpace
open scoped ContDiff InnerProductSpace Topology ENNReal

@[expose] public noncomputable section

namespace YauGap.Geometry

open YauGap.Moving YauGap.Endpoint YauGap.Selection YauGap.Recovery YauGap.Comparison

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n} {s : ℝ}
  {hn : 0 < n} {p : RoundDensityBounds ρ} {pair : SmoothPair ρ A} {ι : Type*}

/-- Removing the distant high bands at a fixed short heat fraction costs
a numerical power of the actual moving time, uniformly in that fraction. -/
theorem common_short_angular_cutoff_at_time (X : CommonPhysicalSources hn p pair s ι)
    {c C T t l : ℝ} (B : Transport.Range X c C T) (ht : t ∈ Ioc 0 T) (ht₁ : t ≤ 1)
    (hCut : 2*cutoffTime t ≤ X.U) (hl : l ∈ Ioc 0 t)
    (hN : (10^9:ℝ)*9 ≤ -Real.log t) (hLog : Real.log C ≤ 3*(-Real.log t))
    {F W : Amb n → ℝ} (m : MaskAt (centralBand c C s X.scale t) 1 F)
    (hW : Charge W) (hLaw : raw (ρ*W) = X.law) {P : ℝ} (hMass : (X.law univ).toReal ≤ P) :
    let H := commonRetainedWeight X W t
    let I f := RoundNormal.angularI n hn ρ A l ((W*F) ∘ radial n) (f ∘ radial n)
    I W ≤ I H+commonCutoffNearCoeff C*s*P*t^7 := by
  intro H I
  let J x := sharpHighMovingCutoff s t (X.scale t) x*W x
  let μ := raw (ρ*J)
  obtain ⟨hJ,hH,hSplit,hJle,_,hHigh⟩ := common_cutoff_charges X B.hs ht.1 hW hLaw
  let : IsFiniteMeasure μ := ((rho_charge p pair).mul hJ).finite
  let : IsFiniteMeasure X.law := ⟨(X.law_mass_sq_budget B.hs.le).trans_lt ENNReal.ofReal_lt_top⟩
  have hJM : (μ univ).toReal ≤ P :=
    (ENNReal.toReal_mono (measure_ne_top _ _) (hJle univ)).trans hMass
  have hI := (common_masked_angles_le_scalar_pairing X B ht hl.1 hW hJ hLaw m).1.2
  simp only [one_mul] at hI
  have h := actual_common_high_band_heat_source_mass X B.hs B.hc B.hcc ht.1 hl.1
    (B.time ht).1 (B.time ht).2 (hl.2.trans (cutoffTime_ge ht.1 ht₁)) hCut 8
    (by simpa only [Nat.cast_ofNat,show (8:ℝ)+1=9 by norm_num] using hN) hLog (raw_support (ρ*J)) hHigh
  rw [ite_eq_left hl.2] at h
  have hq₀ : 0 < l/t := div_pos hl.1 ht.1
  have hq₁ : l/t ≤ 1 := (div_le_one ht.1).2 hl.2
  have hRatio : (t/l)^(3/4:ℝ)*(l/t)^2 ≤ 1 := by
    rw [← inv_div l t,Real.inv_rpow hq₀.le]
    rw [← Real.rpow_natCast (l/t) 2,← Real.rpow_neg hq₀.le,← Real.rpow_add hq₀]
    exact Real.rpow_le_one hq₀.le hq₁ (by norm_num)
  have hJbound : I J ≤ commonCutoffNearCoeff C*s*P*t^7 := by
    have hK : 0 ≤ commonCutoffNearCoeff C*(s/t)*t^8 := by
      have := B.hs
      have := ht.1
      have := B.hc.trans_le B.hcc
      unfold commonCutoffNearCoeff bandHeatConstant
      positivity
    refine (hI.trans h).trans ?_
    change commonCutoffNearCoeff C*(s/t)*t^8*((t/l)^(3/4:ℝ)*(l/t)^2)*(μ univ).toReal ≤ _
    calc
      _ ≤ (commonCutoffNearCoeff C*(s/t)*t^8)*(μ univ).toReal := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hRatio hK)
          (ENNReal.toReal_nonneg (a := μ univ))
      _ ≤ (commonCutoffNearCoeff C*(s/t)*t^8)*P := mul_le_mul_of_nonneg_left hJM hK
      _ = _ := by field_simp [ht.1.ne']
  have he := angularI_split_right hn p pair hl.1 (hW.mul m.charge) hW hH hJ hSplit
  change I W = I H+I J at he
  rw [he]
  exact add_le_add_right hJbound _

end YauGap.Geometry
