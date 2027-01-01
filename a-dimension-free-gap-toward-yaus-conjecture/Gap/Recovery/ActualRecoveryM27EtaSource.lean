module

public import Gap.Recovery.ActualRecoveryM27SingleTime

@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Filter Set Geometry Endpoint Moving Selection InnerProductSpace
open scoped ENNReal ContDiff InnerProductSpace NNReal

variable {n : ℕ} {ρ : Amb n→ℝ} {A : Amb n→End n}
  {hn : 0<n} {p : RoundDensityBounds ρ} {pair : SmoothPair ρ A} {s : ℝ} {ι : Type*}

/-- Literal eta source supplies all measurability/support and quotient
integrability conditions of the physical M:27 receiver. The smooth
charge is used only on eta's actual positive support for weight bounds. -/
theorem actual_recovery_eta_source
    (Q : CommonPhysicalSources hn p pair s ι) (hs : 0<s)
    {t : ℝ} (η b : Amb n→ℝ) (dη : Amb n→Amb n)
    (hη : VolumeHOne η dη) (hηm : Measurable η) (hdηm : Measurable dη)
    (hb : ContDiff ℝ ∞ b) (hBox : ∀ x,η x∈Icc (0:ℝ) 1)
    (hS : ∀ x,‖x‖=Real.sqrt n→0<η x→x∈centralBand (1/8) 16 s Q.scale t)
    {w D : ℝ} (hw : 0<w) (hD : 0≤D)
    (hWeight : ∀ᵐ x ∂weighted ρ,0<η x→w≤Q.weight x ∧ |b x|≤D) :
    let g := η*b
    let dg x := b x • dη x+η x • gradS b x
    VolumeHOne g dg ∧ Measurable g ∧ Measurable dg ∧
    MemLp (fun x=>ρ x*g x) 2 (round n) ∧
    (∃ M, ∀ x,‖x‖=Real.sqrt n→|ρ x*g x|≤M) ∧
    (∀ x,‖x‖=Real.sqrt n→x∉centralBand (1/8) 16 s Q.scale t→g x=0) ∧
    (∀ᵐ x ∂weighted ρ,Q.weight x=0→g x=0) ∧
    Integrable (fun x=>g x^2/Q.weight x) (weighted ρ) ∧
    (∀ᵐ x ∂weighted ρ,x∉centralBand (1/8) 16 s Q.scale t→dg x=0) ∧
    (∀ᵐ x ∂weighted ρ,Q.weight x=0→dg x=0) ∧
    Integrable (currentFisher A dg Q.weight) (weighted ρ) := by
  intro g dg
  let μ := weighted ρ
  let _ : IsProbabilityMeasure μ := pair.2.2.1.1
  have hWm : Measurable Q.weight := by
    unfold CommonPhysicalSources.weight commonWeight obstacleWeight
    exact Finset.measurable_sum _ fun i _=>((((Lp.stronglyMeasurable
      (weightedH2Value p (Q.component i).u)).measurable.sub_const _).max measurable_const).pow_const (4:ℕ)).const_mul _
  obtain ⟨hG,hdg,hZeroD,hCur,hBudget⟩ := actual_recovery_M27_current_cost hn p pair η b Q.weight dη
    hηm hdηm hWm hη hb (ae_of_all _ hBox) hw hD hWeight
  have hg : Measurable g := hηm.mul hb.continuous.measurable
  have hρG : MemLp (fun x=>ρ x*g x) 2 (round n) := by
    have hh := (volumeHOne_mul_smooth hG pair.1).1
    exact hh.ae_eq (ae_of_all _ fun x=>mul_comm _ _)
  have hZ : ∀ᵐ x ∂μ,Q.weight x=0→η x=0 := by
    filter_upwards [hWeight] with x hx h0
    by_contra hnz
    have hh := (hx (lt_of_le_of_ne (hBox x).1 (Ne.symm hnz))).1
    rw [h0] at hh
    exact hw.not_ge hh
  have hGp : ∀ x,‖x‖=Real.sqrt n→x∉centralBand (1/8) 16 s Q.scale t→η x=0 := by
    intro x hx hNot
    by_contra hnz
    exact hNot (hS x hx (lt_of_le_of_ne (hBox x).1 (Ne.symm hnz)))
  have hI : Integrable (fun x=>g x^2/Q.weight x) μ := by
    apply Integrable.of_bound ((hg.pow_const (2:ℕ)).div hWm).aestronglyMeasurable (D^2/w)
    filter_upwards [hWeight] with x hx
    have hW := (Q.weight_bounded hs.le).1 x
    change ‖g x^2/Q.weight x‖≤D^2/w
    rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg _) hW)]
    by_cases hP : 0<η x
    · obtain ⟨hW',hb'⟩ := hx hP
      have hG' : |g x|≤D := by
        change |η x*b x|≤D
        rw [abs_mul,abs_of_nonneg (hBox x).1]
        exact (mul_le_of_le_one_left (abs_nonneg _) (hBox x).2).trans hb'
      have hh := pow_le_pow_left₀ (abs_nonneg _) hG' 2
      rw [sq_abs] at hh
      exact (div_le_div_of_nonneg_right hh (hw.trans_le hW').le).trans
        (div_le_div_of_nonneg_left (sq_nonneg _) hw hW')
    · have hz : η x=0 := le_antisymm (le_of_not_gt hP) (hBox x).1
      change (η x*b x)^2/Q.weight x≤_
      simp [hz]
      positivity
  obtain ⟨M,hM⟩ := (isCompact_sphere (0:Amb n) (Real.sqrt n)).exists_bound_of_continuousOn
    (pair.1.continuous.mul hb.continuous).continuousOn
  refine ⟨hG,hg,hdg,hρG,⟨M,?_⟩,?_,?_,hI,?_,?_,hCur⟩
  · intro x hx
    have h := hM x (mem_sphere_zero_iff_norm.mpr hx)
    change ‖ρ x*b x‖≤M at h
    change |ρ x*(η x*b x)|≤M
    rw [show ρ x*(η x*b x)=η x*(ρ x*b x) by ring,abs_mul,abs_of_nonneg (hBox x).1]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hBox x).2).trans h
  · intro x hx hNot
    change η x*b x=0
    rw [hGp x hx hNot,zero_mul]
  · filter_upwards [hZ] with x hx h0
    change η x*b x=0
    rw [hx h0,zero_mul]
  · filter_upwards [pair.2.2.1.2.1,hZeroD] with x hx hZero hNot
    exact hZero (hGp x hx hNot)
  · filter_upwards [hZ,hZeroD] with x hx hZero h0
    exact hZero (hx h0)

end YauGap.Recovery
