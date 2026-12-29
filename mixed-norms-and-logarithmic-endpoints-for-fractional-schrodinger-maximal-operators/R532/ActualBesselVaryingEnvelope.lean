module
public import R532.ActualKernelNearEnvelope

@[expose] public section
namespace R532
open MeasureTheory Set Filter
open scoped Classical ENNReal NNReal Topology Interval ContDiff
noncomputable section
set_option maxHeartbeats 3000000

theorem actualLogWeight_ratio_exact (γ κ τ N Y:ℝ):
    actualLogWeight γ κ τ N/actualLogWeight γ κ τ Y=
      (actualLogLevel 1 N/actualLogLevel 1 Y)^γ*
      (actualLogLevel 2 N/actualLogLevel 2 Y)^κ*
      (actualLogLevel 3 N/actualLogLevel 3 Y)^τ:=by
  simp only [actualLogWeight,Real.div_rpow (actualLogLevel_pos 1 _).le (actualLogLevel_pos 1 _).le,
    Real.div_rpow (actualLogLevel_pos 2 _).le (actualLogLevel_pos 2 _).le,
    Real.div_rpow (actualLogLevel_pos 3 _).le (actualLogLevel_pos 3 _).le]
  ring

theorem actualLogWeight_ratio_upper_low {D γ κ τ N Y:ℝ}(hN:0≤N)(hY:0≤Y)(hYN:Y≤N)
    (hγ:γ≤D)(hκ:κ≤D)(hτ:τ≤D):
    actualLogWeight γ κ τ N/actualLogWeight γ κ τ Y≤
      actualLogWeight D D D N/actualLogWeight D D D Y:=by
  rw [actualLogWeight_ratio_exact γ κ τ,actualLogWeight_ratio_exact D D D]
  have H(j:ℕ):1≤actualLogLevel j N/actualLogLevel j Y:=(le_div_iff₀ (actualLogLevel_pos j Y)).2
    (by simpa using actualLogLevel_monotoneOn j hY hN hYN)
  have hP(j:ℕ)(p:ℝ):0≤(actualLogLevel j N/actualLogLevel j Y)^p:=
    Real.rpow_nonneg (zero_le_one.trans (H j)) _
  exact mul_le_mul (mul_le_mul (Real.rpow_le_rpow_of_exponent_le (H 1) hγ)
    (Real.rpow_le_rpow_of_exponent_le (H 2) hκ) (hP 2 κ) (hP 1 D))
    (Real.rpow_le_rpow_of_exponent_le (H 3) hτ) (hP 3 τ) (mul_nonneg (hP 1 D) (hP 2 D))

theorem actualLogWeight_ratio_upper_high {D γ κ τ N Y:ℝ}(hN:0≤N)(hY:0≤Y)(hNY:N≤Y)
    (hγ:-D≤γ)(hκ:-D≤κ)(hτ:-D≤τ):
    actualLogWeight γ κ τ N/actualLogWeight γ κ τ Y≤
      actualLogWeight (-D) (-D) (-D) N/actualLogWeight (-D) (-D) (-D) Y:=by
  rw [actualLogWeight_ratio_exact γ κ τ,actualLogWeight_ratio_exact (-D) (-D) (-D)]
  have H(j:ℕ):actualLogLevel j N/actualLogLevel j Y≤1:=(div_le_iff₀ (actualLogLevel_pos j Y)).2
    (by simpa using actualLogLevel_monotoneOn j hN hY hNY)
  have hQ(j:ℕ):0<actualLogLevel j N/actualLogLevel j Y:=div_pos (actualLogLevel_pos j N) (actualLogLevel_pos j Y)
  have hP(j:ℕ)(p:ℝ):0≤(actualLogLevel j N/actualLogLevel j Y)^p:=Real.rpow_nonneg (hQ j).le _
  exact mul_le_mul (mul_le_mul (Real.rpow_le_rpow_of_exponent_ge (hQ 1) (H 1) hγ)
    (Real.rpow_le_rpow_of_exponent_ge (hQ 2) (H 2) hκ) (hP 2 κ) (hP 1 (-D)))
    (Real.rpow_le_rpow_of_exponent_ge (hQ 3) (H 3) hτ) (hP 3 τ) (mul_nonneg (hP 1 (-D)) (hP 2 (-D)))

/-- Uniform weight envelope through all compactly varying powers,
using actual extreme signed weights and the verified genuine Potter bound. -/
theorem actualBesselWeight_varying_envelope {slo shi ε D:ℝ}(hslo:0<slo)(hss:slo≤shi)(hε:0<ε):
    ∃C:ℝ,0<C∧∀s∈Icc slo shi,∀γ∈Icc (-D) D,∀κ∈Icc (-D) D,∀τ∈Icc (-D) D,
      ∀N≥1,∀y>0,
      (y≤1→actualBesselWeight s γ κ τ N y≤C*y^(-shi-ε))∧
      (1≤y→actualBesselWeight s γ κ τ N y≤C*y^(-slo+ε)):=by
  obtain ⟨C1,hC1,hE1⟩:=actualBesselWeight_envelope hslo hε D D D
  obtain ⟨C2,hC2,hE2⟩:=actualBesselWeight_envelope (hslo.trans_le hss) hε D D D
  obtain ⟨C3,hC3,hE3⟩:=actualBesselWeight_envelope hslo hε (-D) (-D) (-D)
  let C:=max C1 (max C2 C3)
  have hC:0<C:=hC1.trans_le (le_max_left _ _)
  refine ⟨C,hC,fun s hs γ hγ κ hκ τ hτ N hN y hy=>?_⟩
  have hN0:0<N:=zero_lt_one.trans_le hN
  let J:=actualJapanese (N*y)/N
  have hJ:0<J:=div_pos (zero_lt_one.trans_le (actualJapanese_ge_one _)) hN0
  have hJy:y≤J:=by
    apply (le_div_iff₀ hN0).2
    exact (le_abs_self _).trans (by simpa [mul_comm] using actualJapanese_abs_le (N*y))
  let W:=actualLogWeight γ κ τ N/actualLogWeight γ κ τ (N*y)
  have hW:0<W:=div_pos (actualLogWeight_pos γ κ τ N) (actualLogWeight_pos γ κ τ _)
  constructor
  · intro hy1
    have hWR:W≤actualLogWeight D D D N/actualLogWeight D D D (N*y):=
      actualLogWeight_ratio_upper_low hN0.le (mul_nonneg hN0.le hy.le)
        (by simpa using mul_le_mul_of_nonneg_left hy1 hN0.le) hγ.2 hκ.2 hτ.2
    have H(p:ℝ)(hp:J^(-s)≤J^(-p)):
        actualBesselWeight s γ κ τ N y≤actualBesselWeight p D D D N y:=by
      rw [actualBesselWeight_exact s γ κ τ hN,actualBesselWeight_exact p D D D hN]
      exact mul_le_mul hp hWR hW.le (Real.rpow_nonneg hJ.le _)
    rcases le_total 1 J with h|h
    · have H1:=H slo (Real.rpow_le_rpow_of_exponent_le h (by linarith [hs.1]))
      exact H1.trans (((hE1 N hN y hy).1 hy1).trans (mul_le_mul (le_max_left _ _)
        (Real.rpow_le_rpow_of_exponent_ge hy hy1 (by linarith)) (Real.rpow_nonneg hy.le _) hC.le))
    · have H2:=H shi (Real.rpow_le_rpow_of_exponent_ge hJ h (by linarith [hs.2]))
      exact H2.trans (((hE2 N hN y hy).1 hy1).trans (mul_le_mul_of_nonneg_right
        ((le_max_left _ _).trans (le_max_right _ _)) (Real.rpow_nonneg hy.le _)))
  · intro hy1
    have hWR:W≤actualLogWeight (-D) (-D) (-D) N/actualLogWeight (-D) (-D) (-D) (N*y):=
      actualLogWeight_ratio_upper_high hN0.le (mul_nonneg hN0.le hy.le)
        (by simpa using mul_le_mul_of_nonneg_left hy1 hN0.le) hγ.1 hκ.1 hτ.1
    have H:actualBesselWeight s γ κ τ N y≤actualBesselWeight slo (-D) (-D) (-D) N y:=by
      rw [actualBesselWeight_exact s γ κ τ hN,actualBesselWeight_exact slo (-D) (-D) (-D) hN]
      exact mul_le_mul (Real.rpow_le_rpow_of_exponent_le (hy1.trans hJy) (by linarith [hs.1])) hWR hW.le (Real.rpow_nonneg hJ.le _)
    exact H.trans (((hE3 N hN y hy).2 hy1).trans (mul_le_mul_of_nonneg_right
      ((le_max_right _ _).trans (le_max_right _ _)) (Real.rpow_nonneg hy.le _)))

end
end R532
