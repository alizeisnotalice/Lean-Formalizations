module
public import R532.ActualBesselWeightLimit

@[expose] public section
namespace R532
open MeasureTheory Set Filter
open scoped Classical ENNReal NNReal Topology Interval ContDiff
noncomputable section
set_option maxHeartbeats 3000000

theorem actualBesselWeight_pos (s γ κ τ N y:ℝ):0<actualBesselWeight s γ κ τ N y:=Real.exp_pos _

theorem actualBesselWeight_smooth (s γ κ τ N:ℝ):ContDiff ℝ ∞ (actualBesselWeight s γ κ τ N):=
  (actualWeightAmplitude_smooth s γ κ τ N).comp (contDiff_id.sub contDiff_const)

theorem actualBesselWeight_power_bound {s N y:ℝ}(hs:0<s)(hN:1≤N)(hy:0<y):
    (actualJapanese (N*y)/N)^(-s)≤y^(-s)∧(actualJapanese (N*y)/N)^(-s)≤N^s:=by
  have hN0:0<N:=zero_lt_one.trans_le hN
  have hJ: y≤actualJapanese (N*y)/N:=by
    apply (le_div_iff₀ hN0).2
    rw [mul_comm y N]
    exact (le_abs_self _).trans (actualJapanese_abs_le _)
  have hJ':1/N≤actualJapanese (N*y)/N:=div_le_div_of_nonneg_right (actualJapanese_ge_one _) hN0.le
  refine ⟨Real.rpow_le_rpow_of_nonpos hy hJ (neg_nonpos.mpr hs.le),?_⟩
  have H:=Real.rpow_le_rpow_of_nonpos (one_div_pos.mpr hN0) hJ' (neg_nonpos.mpr hs.le)
  rwa [one_div,←Real.rpow_neg_eq_inv_rpow,neg_neg] at H

/-- The genuine rescaled Bessel weight has a common integrable upper
envelope at zero and a decaying upper envelope at infinity; the low
case N*y<1 uses the actual compact minimum of the original weight. -/
theorem actualBesselWeight_envelope {s ε:ℝ}(hs:0<s)(hε:0<ε)
    (γ κ τ:ℝ):
    ∃C:ℝ,0<C∧∀N≥1,∀y>0,
      (y≤1→actualBesselWeight s γ κ τ N y≤C*y^(-s-ε))∧
      (1≤y→actualBesselWeight s γ κ τ N y≤C*y^(-s+ε)):=by
  obtain ⟨P,hP,hPot⟩:=actualLogWeight_potter γ κ τ hε
  obtain ⟨z,hz,hMin⟩:=isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr (show (0:ℝ)≤1 by norm_num))
    (actualLogWeight_smooth γ κ τ).continuous.continuousOn
  let m:=actualLogWeight γ κ τ z
  have hm:0<m:=actualLogWeight_pos γ κ τ z
  let Q:=P*actualLogWeight γ κ τ 1/m
  have hQ:0<Q:=div_pos (mul_pos hP (actualLogWeight_pos γ κ τ _)) hm
  let C:=max P Q
  have hC:0<C:=hP.trans_le (le_max_left _ _)
  refine ⟨C,hC,fun N hN y hy=>?_⟩
  have hN0:0<N:=zero_lt_one.trans_le hN
  have hA:=actualBesselWeight_power_bound hs hN hy
  let W:=actualLogWeight γ κ τ
  have hW:0<W N/W (N*y):=div_pos (actualLogWeight_pos γ κ τ _) (actualLogWeight_pos γ κ τ _)
  rw [actualBesselWeight_exact s γ κ τ hN]
  change ((y≤1→(actualJapanese (N*y)/N)^(-s)*(W N/W (N*y))≤C*y^(-s-ε))∧
    (1≤y→(actualJapanese (N*y)/N)^(-s)*(W N/W (N*y))≤C*y^(-s+ε)))
  have hRat (hyN:1≤N*y):W N/W (N*y)≤P*max (y⁻¹^ε) (y^ε):=by
    have H:=hPot N (N*y) hN hyN
    have e1:N/(N*y)=y⁻¹:=by field_simp
    have e2:N*y/N=y:=by field_simp
    rw [e1,e2] at H
    exact H
  constructor
  · intro hy1
    by_cases hyN:1≤N*y
    · have hMax:max (y⁻¹^ε) (y^ε)=y^(-ε):=by
        rw [max_eq_left (Real.rpow_le_rpow hy.le ((le_trans hy1 ((one_le_inv₀ hy).2 hy1))) hε.le),
          ←Real.rpow_neg_eq_inv_rpow]
      calc
        _ ≤ y^(-s)*(P*y^(-ε)):=mul_le_mul hA.1 ((hRat hyN).trans_eq (congrArg (P*·) hMax)) hW.le
          (Real.rpow_nonneg hy.le _)
        _ = P*y^(-s-ε):=by rw [Real.rpow_sub hy,Real.rpow_neg hy.le ε];ring
        _ ≤ _:=mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hy.le _)
    · have hyN':N*y<1:=lt_of_not_ge hyN
      have hMin':m≤W (N*y):=hMin ⟨(mul_pos hN0 hy).le,hyN'.le⟩
      have HP:=hPot N 1 hN le_rfl
      rw [div_one,one_div,←Real.rpow_neg_eq_inv_rpow,max_eq_left
        (Real.rpow_le_rpow_of_exponent_le hN (by linarith))] at HP
      have hWn:W N≤P*N^ε*W 1:=(div_le_iff₀ (actualLogWeight_pos γ κ τ _)).mp HP
      have hR:W N/W (N*y)≤Q*N^ε:=by
        calc
          _ ≤ W N/m:=div_le_div_of_nonneg_left (actualLogWeight_pos γ κ τ _).le hm hMin'
          _ ≤ (P*N^ε*W 1)/m:=div_le_div_of_nonneg_right hWn hm.le
          _ = _:=by unfold Q W;ring
      have hNle:N≤y⁻¹:=by rw [←one_div];exact (le_div_iff₀ hy).2 hyN'.le
      calc
        _ ≤ N^s*(Q*N^ε):=mul_le_mul hA.2 hR hW.le (Real.rpow_nonneg hN0.le _)
        _ = Q*N^(s+ε):=by rw [Real.rpow_add hN0];ring
        _ ≤ Q*(y⁻¹)^(s+ε):=mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hN0.le hNle (by linarith)) hQ.le
        _ = Q*y^(-s-ε):=by rw [←Real.rpow_neg_eq_inv_rpow,show -(s+ε)= -s-ε by ring]
        _ ≤ _:=mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hy.le _)
  · intro hy1
    have hyN:1≤N*y:=one_le_mul_of_one_le_of_one_le hN hy1
    have hMax:max (y⁻¹^ε) (y^ε)=y^ε:=by
      apply max_eq_right
      apply Real.rpow_le_rpow (inv_nonneg.mpr hy.le) _ hε.le
      exact (inv_le_one_of_one_le₀ hy1).trans hy1
    calc
      _ ≤ y^(-s)*(P*y^ε):=mul_le_mul hA.1 ((hRat hyN).trans_eq (congrArg (P*·) hMax))
        hW.le (Real.rpow_nonneg hy.le _)
      _ = P*y^(-s+ε):=by rw [Real.rpow_add hy];ring
      _ ≤ _:=mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hy.le _)

end
end R532
