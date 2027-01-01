module
public import Gap.Recovery.ActualPhaseLocalizedEnergy
@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Geometry Endpoint InnerProductSpace
open scoped ContDiff InnerProductSpace
set_option maxHeartbeats 2000000
variable {n:ℕ}

/-- The two stationary gradient costs retain exactly the joint cutoff
weight ζ², rather than a constant cost repeated over every row. -/
theorem phase_localized_Xi_intrinsic_bound {A:End n}(hA:∀ z,0≤⟪A z,z⟫_ℝ)
    {E D N Q ζ a b d e:ℝ}(hE:0≤E)(hD:0≤D)(hN:0≤N)(hQ:0≤Q)(hζ:0≤ζ)
    (ha:|a|≤E)(hb:|b|≤E)(hd:|d|≤8*D*Q*ζ)(he:|e|≤8*D*N*ζ)
    (dw dF dM df:Amb n):
    ⟪A ((a • dw+b • dF)+(d • dM+e • df)),(a • dw+b • dF)+(d • dM+e • df)⟫_ℝ≤
      4*(E^2*(⟪A dw,dw⟫_ℝ+⟪A dF,dF⟫_ℝ)+(8*D*Q)^2*ζ^2*⟪A dM,dM⟫_ℝ+
        (8*D*N)^2*ζ^2*⟪A df,df⟫_ℝ):=by
  have ha₂:a^2≤E^2:=by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg a) ha 2
  have hb₂:b^2≤E^2:=by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg b) hb 2
  have hd₂:d^2≤(8*D*Q)^2*ζ^2:=by simpa only [sq_abs,mul_pow] using pow_le_pow_left₀ (abs_nonneg d) hd 2
  have he₂:e^2≤(8*D*N)^2*ζ^2:=by simpa only [sq_abs,mul_pow] using pow_le_pow_left₀ (abs_nonneg e) he 2
  refine (phase_four_vector_energy hA dw dF dM df a b d e).trans ?_
  linarith only [mul_le_mul_of_nonneg_right ha₂ (hA dw),mul_le_mul_of_nonneg_right hb₂ (hA dF),
    mul_le_mul_of_nonneg_right hd₂ (hA dM),mul_le_mul_of_nonneg_right he₂ (hA df)]

/-- Actual normalized-majorant derivative controls the stationary
terms by the original reciprocal multiplier. The coefficient of
each such term vanishes outside the bounded upper-majorant band. -/
theorem phase_localized_Xi_reciprocal_bound
    {E D N Q ζ a b d e m ℓ:ℝ}(hE:0≤E)(hD:0≤D)(hN:0≤N)(hQ:0≤Q)(hζ:0≤ζ)(hm:0<m)(hℓ:0<ℓ)
    (ha:|a|≤E)(hb:|b|≤E)(hd:|d|≤8*D*Q*ζ)(he:|e|≤8*D*N*ζ)(hs:2*ℓ<m→d=0∧e=0)
    (dw dF dM df:Amb n):
    ‖(a • dw+b • dF)+(d • dM+e • df)‖^2≤
      4*(E^2*(‖dw‖^2+‖dF‖^2)+(16*ℓ*D*Q)^2*ζ^2*(‖dM‖^2/m^2)+
        (16*ℓ*D*N)^2*ζ^2*(‖df‖^2/m^2)):=by
  have ha₂:a^2≤E^2:=by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg a) ha 2
  have hb₂:b^2≤E^2:=by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg b) hb 2
  have hbd {q coeff:ℝ}(hq:0≤q)(hc:|coeff|≤8*D*q*ζ)(hz:2*ℓ<m→coeff=0):
      coeff^2≤(16*ℓ*D*q)^2*ζ^2/m^2:=by
    by_cases hh:2*ℓ<m
    · rw [hz hh,zero_pow (by norm_num:2≠0)]
      positivity
    · have hM:m≤2*ℓ:=le_of_not_gt hh
      have hcM:|coeff| * m≤16*ℓ*D*q*ζ:=
        (mul_le_mul hc hM hm.le (by positivity)).trans_eq (by ring)
      have hp:=pow_le_pow_left₀ (mul_nonneg (abs_nonneg _) hm.le) hcM 2
      rw [mul_pow,sq_abs] at hp
      exact (le_div_iff₀ (sq_pos_of_pos hm)).mpr (hp.trans_eq (by ring))
  have hd₂:=hbd hQ hd (fun hh=>(hs hh).1)
  have he₂:=hbd hN he (fun hh=>(hs hh).2)
  refine (phase_four_vector_norm dw dF dM df a b d e).trans ?_
  have hh:=mul_le_mul_of_nonneg_right hd₂ (sq_nonneg ‖dM‖)
  have hi:=mul_le_mul_of_nonneg_right he₂ (sq_nonneg ‖df‖)
  rw [div_mul_eq_mul_div, mul_div_assoc] at hh hi
  linarith only [mul_le_mul_of_nonneg_right ha₂ (sq_nonneg ‖dw‖),mul_le_mul_of_nonneg_right hb₂ (sq_nonneg ‖dF‖),hh,hi]
end YauGap.Recovery
