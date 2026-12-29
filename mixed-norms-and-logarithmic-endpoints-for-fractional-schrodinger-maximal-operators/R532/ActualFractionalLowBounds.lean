module
public import R532.ActualFractionalFullPhase

@[expose] public section
namespace R532
open MeasureTheory Set Filter
open scoped Classical ENNReal NNReal Topology Interval ContDiff
noncomputable section
set_option maxHeartbeats 3000000

def actualFullOscillation (α δ s γ κ τ N lam y:ℝ):ℂ:=
  (actualBesselWeight s γ κ τ N y:ℂ)*actualPhaseExp (fun x=>lam*actualFullFracPhase α δ x) y

theorem actualFullOscillation_continuous {α:ℝ}(hα:0<α)(δ s γ κ τ N lam:ℝ):
    Continuous (actualFullOscillation α δ s γ κ τ N lam):=by
  unfold actualFullOscillation actualPhaseExp
  exact (Complex.continuous_ofReal.comp (actualBesselWeight_smooth s γ κ τ N).continuous).mul
    (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
      (continuous_const.mul (actualFullFracPhase_continuous hα δ))).mul continuous_const))

/-- Genuine normalized low-frequency quotient estimate, at all scaled
positive y≤3/4. It is valid for both signs of the linear phase. -/
theorem actualFullOscillation_low_quotient {α δ s ε C N lam y:ℝ}
    (hα:0<α)(hα1:α<1)(hδ:δ=1∨δ= -1)(hC:0<C)(hN:1≤N)(hlam:0<lam)
    (hy:0<y)(hy1:y≤3/4)(γ κ τ:ℝ)
    (hBound:actualBesselWeight s γ κ τ N y≤C*y^(-s-ε)):
    let c:=actualFullFracLow α
    let D:=|s|+|γ|+|κ|+|τ|
    let v:=actualBesselWeight s γ κ τ N
    let u:=lam*actualFullFracSlope α δ y
    let du:=lam*actualFullFracCurvature α y
    v y/|u|≤C/(lam*c)*y^(1-α-s-ε) ∧
      |deriv v y|/|u|+v y*|du|/|u|^2≤
        (C*D/(lam*c)+C*(α*(1-α))/(lam*c^2))*y^(-s-ε-α):=by
  dsimp only
  let c:=actualFullFracLow α
  let D:=|s|+|γ|+|κ|+|τ|
  let v:=actualBesselWeight s γ κ τ N
  let u:=lam*actualFullFracSlope α δ y
  let du:=lam*actualFullFracCurvature α y
  have hc:0<c:=actualFullFracLow_pos hα hα1
  have hD:0≤D:=by dsimp[D];positivity
  have hV:0<v y:=actualBesselWeight_pos s γ κ τ N y
  have hU:lam*c*y^(α-1)≤|u| :=by
    rw [show u=lam*actualFullFracSlope α δ y from rfl,abs_mul,abs_of_pos hlam,mul_assoc]
    exact mul_le_mul_of_nonneg_left ((actualFullFracSlope_low hα hα1 hy hy1 hδ).trans (le_abs_self _)) hlam.le
  have hU0:0<lam*c*y^(α-1):=mul_pos (mul_pos hlam hc) (Real.rpow_pos_of_pos hy _)
  have hu:0 < |u| :=hU0.trans_le hU
  have hdu:|du| = lam*(α*(1-α)*y^(α-2)):=by
    rw [show du=lam*actualFullFracCurvature α y from rfl,abs_mul,abs_of_pos hlam,actualFullFracCurvature_abs hα hα1 hy]
  have hDV:|deriv v y|≤C*D*y^(-s-ε-1):=by
    refine (actualBesselWeight_deriv_bound s γ κ τ (zero_lt_one.trans_le hN) hy).trans ?_
    change v y*D/y≤_
    calc
      _ ≤ C*y^(-s-ε)*D/y:=div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hBound hD) hy.le
      _ = C*D*(y^(-s-ε)/y^(1:ℝ)):=by rw [Real.rpow_one];ring
      _ = _:=by rw [←Real.rpow_sub hy]
  change v y/|u|≤C/(lam*c)*y^(1-α-s-ε) ∧
      |deriv v y|/|u|+v y*|du|/|u|^2≤(C*D/(lam*c)+C*(α*(1-α))/(lam*c^2))*y^(-s-ε-α)
  constructor
  · calc
      _ ≤ (C*y^(-s-ε))/(lam*c*y^(α-1)):=
        div_le_div_of_nonneg_left hV.le hU0 hU |>.trans (div_le_div_of_nonneg_right hBound hU0.le)
      _ = C/(lam*c)*(y^(-s-ε)/y^(α-1)):=by field_simp <;> ring
      _ = _:=by rw [←Real.rpow_sub hy,show (-s-ε)-(α-1)=1-α-s-ε by ring]
  · have h1:|deriv v y|/|u|≤(C*D/(lam*c))*y^(-s-ε-α):=by
      calc
        _ ≤ (C*D*y^(-s-ε-1))/(lam*c*y^(α-1)):=
          (div_le_div_of_nonneg_left (abs_nonneg _) hU0 hU).trans (div_le_div_of_nonneg_right hDV hU0.le)
        _ = C*D/(lam*c)*(y^(-s-ε-1)/y^(α-1)):=by field_simp <;> ring
        _ = _:=by rw [←Real.rpow_sub hy,show (-s-ε-1)-(α-1)= -s-ε-α by ring]
    have h2:v y*|du|/|u|^2≤(C*(α*(1-α))/(lam*c^2))*y^(-s-ε-α):=by
      have hS:0<(lam*c*y^(α-1))^2:=sq_pos_of_pos hU0
      have hU':(lam*c*y^(α-1))^2≤|u|^2:=pow_le_pow_left₀ hU0.le hU 2
      calc
        _ ≤ C*y^(-s-ε)*|du|/(lam*c*y^(α-1))^2:=
          (div_le_div_of_nonneg_left (mul_nonneg hV.le (abs_nonneg _)) hS hU').trans
            (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hBound (abs_nonneg _)) hS.le)
        _ = (C*(α*(1-α))/(lam*c^2))*
              (y^(-s-ε)*y^(α-2)/y^(2*(α-1))):=by
          have hPow:(y^(α-1))^2=y^(2*(α-1)):=by
            rw [←Real.rpow_natCast,←Real.rpow_mul hy.le]
            norm_num
            rw [mul_comm (α-1)]
          rw [hdu,mul_pow,hPow]
          field_simp [hlam.ne',hc.ne',(Real.rpow_pos_of_pos hy (2*(α-1))).ne'] <;> ring
        _ = _:=by
          rw [←Real.rpow_add hy,←Real.rpow_sub hy,
            show -s-ε+(α-2)-2*(α-1)= -s-ε-α by ring]
    exact (add_le_add h1 h2).trans_eq (by ring)

end
end R532
