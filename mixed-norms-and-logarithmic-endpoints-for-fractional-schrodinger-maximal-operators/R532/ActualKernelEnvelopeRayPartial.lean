module
public import R532.ActualKernelEnvelopeRay
public import R532.ActualKernelEnvelopeLowPartial
public import R532.ActualKernelEnvelopeStationaryPartial

@[expose] public section
namespace R532
open MeasureTheory Set Filter
open scoped Classical ENNReal NNReal Topology Interval ContDiff
noncomputable section
set_option maxHeartbeats 3000000

theorem actualEnvelopeRay_partial_uniform {α s:ℝ}(hα:0<α)(hα1:α<1)(hs:0<s)(hs1:s<1)(γ κ τ:ℝ):
    ∃A:ℝ,0<A∧∀N≥1,∀T≥0,T≤N^α→∀δ:ℝ,δ=1∨δ= -1→
      ∀R≥0,‖∫y in 0..R,actualEnvelopeOscillation α δ s γ κ τ N T y‖≤A*N^((α/(1-α))*max (1/2-s) 0):=by
  let ε:=min s (1-s)/2
  have hε:0<ε:=by dsimp[ε];positivity
  have hεs:ε<s:=by dsimp[ε];linarith [min_le_left s (1-s)]
  have hsε:s+ε<1:=by dsimp[ε];linarith [min_le_right s (1-s)]
  obtain ⟨C,hC,hEnv⟩:=actualBesselWeight_envelope hs hε γ κ τ
  let p:=1/(1-α)
  have hp:1≤p:=(le_div_iff₀ (sub_pos.mpr hα1)).2 (by linarith)
  let P:=(2:ℝ)^p
  have hP:1≤P:=Real.one_le_rpow (by norm_num) (zero_le_one.trans hp)
  obtain ⟨W,hW,hWcomp⟩:=actualLogWeight_power_compare hP hp γ κ τ
  let K:=(4:ℝ)^p
  let D:=|s|+|γ|+|κ|+|τ|
  let B:=8*C*(1+D/(s-ε))
  let G:=10*W*K^s*(1+D*K)*Real.sqrt (2/(1-α))
  let J:=(2:ℝ)^(max (1/2-s) 0/(1-α))
  let q:=(α/(1-α))*max (1/2-s) 0
  have hK:0<K:=Real.rpow_pos_of_pos (by norm_num) _
  have hD:0≤D:=by dsimp[D];positivity
  have hB:0≤B:=by dsimp[B];positivity
  have hG:0≤G:=mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hW.le)
    (Real.rpow_nonneg hK.le _)) (by nlinarith only [mul_nonneg hD hK.le])) (Real.sqrt_nonneg _)
  have hJ:0≤J:=Real.rpow_nonneg (by norm_num) _
  have hq:0≤q:=by dsimp[q];exact mul_nonneg (div_nonneg hα.le (sub_nonneg.mpr hα1.le)) (le_max_right _ _)
  let A:=C/(1-s-ε)+2*B+G*J
  have hA:0<A:=add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg (div_pos hC (by linarith)) (mul_nonneg (by norm_num) hB)) (mul_nonneg hG hJ)
  refine ⟨A,hA,fun N hN T hT hTN δ hδ R hR=>?_⟩
  have hN0:0<N:=zero_lt_one.trans_le hN
  have hBig:1≤N^q:=Real.one_le_rpow hN hq
  let v:=actualEnvelopeOscillation α δ s γ κ τ N T
  have hv:=actualEnvelopeOscillation_continuous hα δ s γ κ τ N T
  have hE1:‖∫y in (0:ℝ)..1,v y‖≤C/(1-s-ε):=
    actualEnvelope_near_zero hα hsε hC γ κ τ
      (fun y hy=>(hEnv N hN y hy.1).1 hy.2)
  have hBound:∀y≥1,actualBesselWeight s γ κ τ N y≤C*y^(-s+ε):=
    fun y hy=>(hEnv N hN y (zero_lt_one.trans_le hy)).2 hy
  have hSmallBound:C/(1-s-ε)+B≤A*N^q:=
    (by dsimp[A];nlinarith only [hB,mul_nonneg hG hJ] : C/(1-s-ε)+B≤A).trans
      (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hBig hA.le)
  by_cases hR1:R≤1
  · have H:=actualEnvelope_near_zero_partial (T:=T) (δ:=δ) hα hsε hC γ κ τ hR hR1
      (fun y hy=>(hEnv N hN y hy.1).1 (hy.2.trans hR1))
    exact H.trans ((le_add_of_nonneg_right hB).trans hSmallBound)
  have hR1':1≤R:=le_of_not_ge hR1
  have hSplit (a b c:ℝ):(∫ y in a..b,v y)+(∫y in b..c,v y)=∫y in a..c,v y:=
    intervalIntegral.integral_add_adjacent_intervals (hv.intervalIntegrable _ _) (hv.intervalIntegrable _ _)
  have hSimple:‖∫y in 1..R,v y‖≤B→‖∫y in 0..R,v y‖≤A*N^q:=by
    intro H
    rw [←hSplit 0 1 R]
    exact ((norm_add_le _ _).trans (add_le_add hE1 H)).trans hSmallBound
  rcases hδ with rfl|rfl
  · apply hSimple
    have H:=actualEnvelope_nonstationary hα hα1 hT hs hε hεs hC hN le_rfl hR1' γ κ τ
      (fun y hy=>actualEnvelopeSlope_plus hα hT (zero_lt_one.trans_le hy.1)) hBound
    simpa only [Real.one_rpow,mul_one,B] using H
  · by_cases hSmallB:actualEnvelopeRight α T≤1
    · apply hSimple
      have H:=actualEnvelope_nonstationary hα hα1 hT hs hε hεs hC hN le_rfl hR1' γ κ τ
        (fun y hy=>actualEnvelopeSlope_tail hα hα1 hT (Or.inr rfl) hy.1 (hSmallB.trans hy.1)) hBound
      simpa only [Real.one_rpow,mul_one,B] using H
    · have hb:1≤actualEnvelopeRight α T:=(lt_of_not_ge hSmallB).le
      have hT0:0<T:=by
        by_contra! h
        have h0:T=0:=le_antisymm h hT
        subst T
        have H:actualEnvelopeRight α 0=0:=by unfold actualEnvelopeRight;rw [mul_zero,Real.zero_rpow (one_div_pos.mpr (sub_pos.mpr hα1)).ne']
        linarith
      let b:=actualEnvelopeRight α T
      let a:=max 1 (actualEnvelopeLeft α T)
      have ha:1≤a:=le_max_left _ _
      have hab:a≤b:=max_le hb (actualEnvelopeLeft_le_Right hα hα1 hT0)
      have hLower (c:ℝ)(hc:1≤c)(hca:c≤a):‖∫y in 1..c,v y‖≤B:=by
        rcases le_total (actualEnvelopeLeft α T) 1 with h|h
        · have hc1:c=1:=le_antisymm (hca.trans (le_of_eq (max_eq_left h))) hc
          rw [hc1,intervalIntegral.integral_same,norm_zero];exact hB
        · have H:=actualEnvelope_nonstationary hα hα1 hT hs hε hεs hC hN le_rfl hc γ κ τ
            (fun y hy=>actualEnvelopeSlope_low hα hα1 hT0 (zero_lt_one.trans_le hy.1)
              (hy.2.trans (hca.trans (le_of_eq (max_eq_right h))))) hBound
          rw [Real.one_rpow,mul_one] at H
          exact H
      by_cases hRa:R≤a
      · exact hSimple (hLower R hR1' hRa)
      have hRa':a≤R:=le_of_not_ge hRa
      have hW':∀y:ℝ,1≤y→y≤P*N^(p-1)→actualLogWeight γ κ τ N/actualLogWeight γ κ τ (N*y)≤W:=by
        intro y hy hyN
        have H:N*y≤P*N^p:=by
          have HH:=mul_le_mul_of_nonneg_left hyN hN0.le
          rw [Real.rpow_sub hN0,Real.rpow_one] at HH
          exact HH.trans_eq (by field_simp)
        exact hWcomp N (N*y) hN (by nlinarith only [mul_nonneg hN0.le (sub_nonneg.mpr hy)]) H
      have hStation(c:ℝ)(hc:a≤c)(hcb:c≤b):‖∫y in a..c,v y‖≤G*J*N^q:=by
        have hS:=actualEnvelope_stationary_window_partial hα hα1 hs hN hT0 hTN hb γ κ τ hW hW' hc hcb
        change ‖∫y in a..c,v y‖≤G*b^(1/2-s) at hS
        have hPow:=actualEnvelopeRight_normalized_power hα hα1 hT0 hN hTN hb (s:=s)
        exact hS.trans ((mul_le_mul_of_nonneg_left hPow hG).trans_eq (by change G*(J*N^q)=_;ring))
      have hMid(c:ℝ)(hc:a≤c)(hcb:c≤b):‖∫y in 0..c,v y‖≤C/(1-s-ε)+B+G*J*N^q:=by
        rw [←hSplit 0 a c,←hSplit 0 1 a]
        exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add hE1 (hLower a ha le_rfl))) (hStation c hc hcb))
      have hFinal:C/(1-s-ε)+B+G*J*N^q+B≤A*N^q:=by
        have H:C/(1-s-ε)+2*B≤(C/(1-s-ε)+2*B)*N^q:=by
          simpa only [mul_one] using mul_le_mul_of_nonneg_left hBig (add_nonneg (div_nonneg hC.le (by linarith)) (mul_nonneg (by norm_num) hB))
        dsimp only [A]
        nlinarith only [H]
      by_cases hRb:R≤b
      · exact (hMid R hRa' hRb).trans ((le_add_of_nonneg_right hB).trans hFinal)
      have hRb':b≤R:=le_of_not_ge hRb
      have hU:=actualEnvelope_nonstationary hα hα1 hT hs hε hεs hC hN hb hRb' γ κ τ
        (fun y hy=>actualEnvelopeSlope_tail hα hα1 hT (Or.inr rfl) (hb.trans hy.1) hy.1) hBound
      have hUpper:‖∫y in b..R,v y‖≤B:=hU.trans (by
        change B*b^(-s+ε)≤B
        simpa only [mul_one] using mul_le_mul_of_nonneg_left (Real.rpow_le_one_of_one_le_of_nonpos hb (by linarith)) hB)
      rw [←hSplit 0 b R]
      exact ((norm_add_le _ _).trans (add_le_add (hMid b hab le_rfl) hUpper)).trans hFinal

end
end R532
