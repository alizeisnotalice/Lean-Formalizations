module
public import R532.ActualCFJLZBroadEnergy

@[expose] public section
noncomputable section
namespace R532.CFJLZSelection
open MeasureTheory Set Finset Filter
open scoped Classical BigOperators ENNReal NNReal Topology

theorem physical_compact_amplitude_bound (φ:ℝ → ℝ)(h:ℝ → ℂ)(hφ:Measurable φ)(hh:Measurable h)
    (hLp:MemLp h 2 volume){a:ℝ}(ha:0<a)(hSup:∀ᵐξ∂volume,ξ ∈ Icc (-a) a∨h ξ=0)(z:Plane):
    ‖actualPhaseEvolution φ h (fun _=>1) z‖^2 ≤ (2*a)/(2*Real.pi)^2*(∫ξ,‖h ξ‖^2):=by
  let B:=Real.sqrt (∫ξ,‖h ξ‖^2)
  have hE:0 ≤ ∫ξ,‖h ξ‖^2:=integral_nonneg (fun ξ:ℝ=>sq_nonneg _)
  have hB:0 ≤ B:=Real.sqrt_nonneg _
  have hEn:(∫ξ,‖h ξ‖^2) ≤ B^2:=by unfold B;rw [Real.sq_sqrt hE]
  have hAmp:actualPhaseEvolution φ h (fun _=>1) z=∫ξ in Ico (-a) a,physicalPhaseDensity φ h z ξ:=by
    unfold actualPhaseEvolution
    simp only [one_mul]
    rw [←integral_Icc_eq_integral_Ico,←integral_indicator measurableSet_Icc]
    apply integral_congr_ae
    filter_upwards [hSup] with ξ H
    rcases H with H|H
    · simp [H]
    · by_cases hx:ξ ∈ Icc (-a) a <;> simp [hx,H,physicalPhaseDensity]
  rw [hAmp]
  have H:=frequencyIntegral_L2 (physicalPhaseDensity_memLp φ h hφ hh hLp z)
      (div_nonneg hB (by positivity [Real.pi_pos])) (physicalPhaseDensity_energy φ h hB hEn z)
      (show -a ≤ a by linarith)
  rw [show a-(-a)=2*a by ring] at H
  have HH:=pow_le_pow_left₀ (norm_nonneg _) H 2
  rw [mul_pow,div_pow,←Real.rpow_mul_natCast (by positivity:0 ≤ 2*a),show (1/2:ℝ)*(2:ℕ)=1 by norm_num,Real.rpow_one] at HH
  unfold B at HH
  rw [Real.sq_sqrt hE] at HH
  convert HH using 1
  ring

theorem min_mass_interpolate {A B k k₀:ℝ}(hA:0 ≤ A)(hB:0 ≤ B)(hk:0 ≤ k)(hk₀:0 ≤ k₀)(hK:k ≤ k₀):
    min (A*k^2) B ≤ (k₀^2)^(2/3:ℝ)*A^(2/3:ℝ)*B^(1/3:ℝ):=by
  let X:=A*k^2
  let m:=min X B
  have hm:0 ≤ m:=le_min (by positivity) hB
  have hx:0 ≤ X:=by positivity
  have hX:m ≤ X:=min_le_left _ _
  have hB':m ≤ B:=min_le_right _ _
  have H:m^(2/3:ℝ)*m^(1/3:ℝ) ≤ X^(2/3:ℝ)*B^(1/3:ℝ):=
    mul_le_mul (Real.rpow_le_rpow hm hX (by norm_num)) (Real.rpow_le_rpow hm hB' (by norm_num)) (Real.rpow_nonneg hm _) (Real.rpow_nonneg hx _)
  rw [←Real.rpow_add_of_nonneg hm (by norm_num:0 ≤ (2/3:ℝ)) (by norm_num:0 ≤ (1/3:ℝ)),show (2/3:ℝ)+1/3=1 by norm_num,Real.rpow_one] at H
  unfold X at H
  rw [Real.mul_rpow hA (sq_nonneg k)] at H
  apply H.trans
  have hPow:=Real.rpow_le_rpow (sq_nonneg k) (pow_le_pow_left₀ hk hK 2) (by norm_num:0 ≤ (2/3:ℝ))
  nlinarith only [mul_le_mul_of_nonneg_right hPow (mul_nonneg (Real.rpow_nonneg hA (2/3:ℝ)) (Real.rpow_nonneg hB (1/3:ℝ)))]

/-- Genuine compact-frequency estimate at bounded smaller scales,
on the same actual localized source and measure. -/
theorem local_small_scale_energy {a k k₀ A B:ℝ}(ha:0<a)(hk:1 ≤ k)(hkK:k ≤ k₀)(hA:0 ≤ A)(hB:0 ≤ B)
    (μ:Measure Plane)[IsFiniteMeasure μ](hMass:μ.real univ ≤ min (A*k^2) B)
    (φ:ℝ → ℝ)(hφ:Measurable φ)(h g:ℝ → ℂ)(hg:Measurable g)(hgLp:MemLp g 2 volume)
    (hgSup:∀ᵐ ξ∂volume,ξ ∈ Icc (-a) a∨g ξ=0)
    (hGood:∀ᵐ z∂μ,‖actualPhaseEvolution φ h (fun _=>1) z‖ ≤ 2*‖actualPhaseEvolution φ g (fun _=>1) z‖):
    ∫z,‖actualPhaseEvolution φ h (fun _=>1) z‖^2∂μ ≤ 
      (4*(2*a)/(2*Real.pi)^2*(k₀^2)^(2/3:ℝ))*A^(2/3:ℝ)*B^(1/3:ℝ)*(∫ξ,‖g ξ‖^2):=by
  let C:=4*(2*a)/(2*Real.pi)^2*(∫ξ,‖g ξ‖^2)
  have hC:0 ≤ C:=by unfold C;positivity [show 0 ≤ ∫ξ:ℝ,‖g ξ‖^2 from integral_nonneg (fun _=>sq_nonneg _)]
  have hLoc:∀ᵐ z∂μ,‖actualPhaseEvolution φ h (fun _=>1) z‖^2 ≤ C:=by
    filter_upwards [hGood] with z hz
    have H:=physical_compact_amplitude_bound φ g hφ hg hgLp ha hgSup z
    have H':=pow_le_pow_left₀ (norm_nonneg _) hz 2
    apply H'.trans
    rw [show (2*‖actualPhaseEvolution φ g (fun _=>1) z‖)^2=4*‖actualPhaseEvolution φ g (fun _=>1) z‖^2 by ring]
    exact (mul_le_mul_of_nonneg_left H (by norm_num)).trans_eq (by unfold C;ring)
  calc
    _ ≤ ∫_ :Plane,C∂μ:=integral_mono_of_nonneg (ae_of_all _ (fun _=>sq_nonneg _)) (integrable_const _) hLoc
    _=C*μ.real univ:=by simp [Measure.real,mul_comm]
    _ ≤ C*min (A*k^2) B:=mul_le_mul_of_nonneg_left hMass hC
    _ ≤ C*((k₀^2)^(2/3:ℝ)*A^(2/3:ℝ)*B^(1/3:ℝ)):=mul_le_mul_of_nonneg_left
      (min_mass_interpolate hA hB (by linarith) (by linarith) hkK) hC
    _=_:=by unfold C;ring

end R532.CFJLZSelection
