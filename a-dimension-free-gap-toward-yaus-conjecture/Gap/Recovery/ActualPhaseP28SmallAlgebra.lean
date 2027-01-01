module
public import Gap.Recovery.ActualPhaseLocalizedP28Row
@[expose] public noncomputable section
namespace YauGap.Recovery
open Set Filter MeasureTheory Geometry Endpoint
open scoped ENNReal
set_option maxHeartbeats 3000000

/-- Algebraic transfer of the actual row with ε=ζ and δ≤ζ^4.
The coefficient of leading terms depends only on M38/M40, not the
frequency or upper cutoff. All cutoff-dependent costs retain ζ. -/
theorem phase_P28_small_algebra {R M:ℝ}(hR:1≤R)(hM:0≤M):
    ∃ U≥0,∀ {s b δ ζ D E F J A₀ V X Y:ℝ}
      (hs:0<s)(hb:b∈Ioc 0 1)(hδ:0<δ)(hζ:ζ∈Ioc 0 1)(hδζ:δ≤ζ^4)(hδb:δ≤b^(49/100:ℝ))
      (hD:0≤D)(hE:0≤E)(hF:0≤F)(hJ:0≤J)(hA₀:0≤A₀)(hV:0≤V)(hX:0≤X)(hY:0≤Y),
      4*(s⁻¹*((D+24*E+12*F)+37*(δ*s*J)))+
       2*M*(b^(49/100:ℝ)+δ)*V+162*A₀+
       ζ*X+(9/ζ)*(M*(s⁻¹*(δ*s*J))+M*Real.sqrt (R*δ)*(V+A₀+Y))≤
       U*(s⁻¹*D+s⁻¹*E+s⁻¹*F+A₀+b^(49/100:ℝ)*V+ζ*(V+X+Y+J)):=by
  let U:=148+162+4*M+9*M+9*M*Real.sqrt R+1
  have hR₀:0≤R:=zero_le_one.trans hR
  have hU:0≤U:=by unfold U;positivity
  refine ⟨U,hU,?_⟩
  intro s b δ ζ D E F J A₀ V X Y hs hb hδ hζ hδζ hδb hD hE hF hJ hA₀ hV hX hY
  have hζ₂:0≤ζ^2:=sq_nonneg _
  have hζ₂le:ζ^2≤ζ:=by nlinarith only [mul_nonneg hζ.1.le (sub_nonneg.mpr hζ.2)]
  have hζ₄le:ζ^4≤ζ^2:=by nlinarith only [mul_nonneg hζ₂ (sub_nonneg.mpr (hζ₂le.trans hζ.2))]
  have hδζ':δ≤ζ:=hδζ.trans (hζ₄le.trans hζ₂le)
  have hδζ₂:δ≤ζ^2:=hδζ.trans hζ₄le
  have hδDiv:δ/ζ≤ζ:=(div_le_iff₀ hζ.1).mpr (by simpa only [pow_two] using hδζ₂)
  have hSqrt:Real.sqrt (R*δ)≤Real.sqrt R*ζ^2:=by
    rw [Real.sqrt_mul hR₀]
    exact mul_le_mul_of_nonneg_left ((Real.sqrt_le_sqrt hδζ).trans_eq (by
      rw [show ζ^4=(ζ^2)^2 by ring,Real.sqrt_sq hζ₂])) (Real.sqrt_nonneg _)
  have hq:Real.sqrt (R*δ)/ζ≤Real.sqrt R*ζ:=(div_le_iff₀ hζ.1).mpr (hSqrt.trans_eq (by ring))
  have hq₁:Real.sqrt (R*δ)/ζ≤Real.sqrt R:=
    hq.trans ((mul_le_mul_of_nonneg_left hζ.2 (Real.sqrt_nonneg _)).trans_eq (mul_one _))
  have hEq:s⁻¹*(δ*s*J)=δ*J:=by field_simp [hs.ne']
  have hsD:=mul_nonneg (inv_nonneg.mpr hs.le) hD
  have hsE:=mul_nonneg (inv_nonneg.mpr hs.le) hE
  have hsF:=mul_nonneg (inv_nonneg.mpr hs.le) hF
  have h1:=mul_le_mul_of_nonneg_right (show (4:ℝ)≤U by unfold U;linarith only [hM,mul_nonneg (by positivity:0≤9*M) (Real.sqrt_nonneg R)]) hsD
  have h2:=mul_le_mul_of_nonneg_right (show (96:ℝ)≤U by unfold U;linarith only [hM,mul_nonneg (by positivity:0≤9*M) (Real.sqrt_nonneg R)]) hsE
  have h3:=mul_le_mul_of_nonneg_right (show (48:ℝ)≤U by unfold U;linarith only [hM,mul_nonneg (by positivity:0≤9*M) (Real.sqrt_nonneg R)]) hsF
  have h4:=mul_le_mul_of_nonneg_right (show (148+9*M:ℝ)≤U by unfold U;linarith only [hM,mul_nonneg (by positivity:0≤9*M) (Real.sqrt_nonneg R)]) (mul_nonneg hζ.1.le hJ)
  have h5:=mul_le_mul_of_nonneg_right (show (162+9*M*Real.sqrt R:ℝ)≤U by unfold U;linarith only [hM]) hA₀
  have h6:=mul_le_mul_of_nonneg_right (show (4*M:ℝ)≤U by unfold U;linarith only [hM,mul_nonneg (by positivity:0≤9*M) (Real.sqrt_nonneg R)]) (mul_nonneg (Real.rpow_nonneg hb.1.le (49/100:ℝ)) hV)
  have h7:=mul_le_mul_of_nonneg_right (show (9*M*Real.sqrt R:ℝ)≤U by unfold U;linarith only [hM]) (mul_nonneg hζ.1.le (add_nonneg hV hY))
  have h8:=mul_le_mul_of_nonneg_right (show (1:ℝ)≤U by unfold U;linarith only [hM,mul_nonneg (by positivity:0≤9*M) (Real.sqrt_nonneg R)]) (mul_nonneg hζ.1.le hX)
  have hδJ:=mul_le_mul_of_nonneg_right hδζ' (by positivity:0≤148*J)
  have hδJ':=mul_le_mul_of_nonneg_right hδDiv (by positivity:0≤9*M*J)
  have hδV:=mul_le_mul_of_nonneg_right hδb (by positivity:0≤2*M*V)
  have hS:=mul_le_mul_of_nonneg_right hq (by positivity:0≤9*M*(V+Y))
  have hSa:=mul_le_mul_of_nonneg_right hq₁ (by positivity:0≤9*M*A₀)
  have hL:s⁻¹*((D+24*E+12*F)+37*(δ*s*J))=
      s⁻¹*D+24*(s⁻¹*E)+12*(s⁻¹*F)+37*(δ*J):=by field_simp [hs.ne']
  rw [hL,hEq]
  simp only [div_eq_mul_inv] at hδJ' hS hSa ⊢
  linarith only [h1,h2,h3,h4,h5,h6,h7,h8,hδJ,hδJ',hδV,hS,hSa]
end YauGap.Recovery
