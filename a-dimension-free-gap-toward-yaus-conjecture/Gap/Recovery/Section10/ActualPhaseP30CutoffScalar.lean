module
public import Gap.Recovery.Section10.ActualPhaseP30MajorantSelected
@[expose] public noncomputable section
namespace YauGap.Recovery
open Set Filter MeasureTheory Geometry Heat Endpoint Selection Moving Limit Components Transport
open scoped ENNReal ContDiff NNReal Topology InnerProductSpace

/-- Squared coefficient of the differentiated normalized phase on the
removed majorant band. Since χ vanishes for F≤1/3, the denominator V≥F²
costs a fixed factor, without losing the linear F needed for overlap. -/
theorem phase_P30_removed_phase_coeff {ℓ F V a m D d:ℝ}
    (hℓ:0<ℓ)(hF:F∈Icc (0:ℝ) 1)(hV:F^2≤V)
    (hD:0≤D)(hd:|d|≤D)(hSupport:4 < |a|→d=0):
    let χ:=risingCutoff (1/3) (2/3) F
    let θ:=phaseUpperCutoff ℓ m
    ((1-θ)*χ*d)^2≤
      V*(if |a|≤4∧ℓ<m then 27*D^2*F else 0):=by
  intro χ θ
  have hχ:χ∈Icc (0:ℝ) 1:=⟨risingCutoff_nonneg ..,risingCutoff_le_one ..⟩
  have hθ:=phaseUpperCutoff_bound ℓ m
  by_cases hA:|a|≤4
  · by_cases hm:ℓ<m
    · rw [if_pos ⟨hA,hm⟩]
      by_cases hsmall:F≤1/3
      · have hzero:χ=0:=risingCutoff_zero (by norm_num) hsmall
        rw [hzero,mul_zero,zero_mul,zero_pow (by norm_num)]
        exact mul_nonneg ((sq_nonneg F).trans hV) (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg D)) hF.1)
      · have hBig:1/3<F:=lt_of_not_ge hsmall
        have hF3:1≤27*F^3:=by
          have h:=pow_le_pow_left₀ (by norm_num:0≤(1:ℝ)/3) hBig.le 3
          nlinarith
        have hC:1≤27*V*F:=by
          have he:=mul_le_mul_of_nonneg_right hV hF.1
          nlinarith
        have hc:(1-θ)^2*χ^2≤1:=by
          have hθ2:(1-θ)^2≤1:=pow_le_one₀ (sub_nonneg.mpr hθ.2) (by linarith [hθ.1])
          have hx:χ^2≤1:=pow_le_one₀ hχ.1 hχ.2
          simpa only [one_mul] using mul_le_mul hθ2 hx (sq_nonneg χ) (show (0:ℝ)≤1 by norm_num)
        have hd2:d^2≤D^2:=by
          rw [←sq_abs d];exact pow_le_pow_left₀ (abs_nonneg _) hd 2
        calc
          _=((1-θ)^2*χ^2)*d^2:=by ring
          _≤1*D^2:=mul_le_mul hc hd2 (sq_nonneg _) (by norm_num)
          _≤V*(27*D^2*F):=by
            have he:=mul_le_mul_of_nonneg_right hC (sq_nonneg D)
            nlinarith
    · rw [if_neg (fun h=>hm h.2)]
      have hθ1:θ=1:=by
        change 1-risingCutoff ℓ (2*ℓ) m=1
        rw [risingCutoff_zero (by linarith only [hℓ]) (le_of_not_gt hm),sub_zero]
      simp [hθ1]
  · rw [if_neg (fun h=>hA h.1), hSupport (lt_of_not_ge hA)]
    simp

end YauGap.Recovery
