module
public import R532.ActualKernelEnvelopeStationary

@[expose] public section
namespace R532
open MeasureTheory Set Filter
open scoped Classical ENNReal NNReal Topology Interval ContDiff
noncomputable section
set_option maxHeartbeats 3000000

def actualEnvelopeRay (α δ s γ κ τ N T:ℝ):ℂ:=
  actualImproperPositiveRay (actualEnvelopeOscillation α δ s γ κ τ N T)

theorem actualEnvelopeSlope_tail {α δ T:ℝ}(hα:0<α)(hα1:α<1)(hT:0≤T)(hδ:δ=1∨δ= -1)
    {y:ℝ}(hy:1≤y)(hyB:actualEnvelopeRight α T≤y):
    1/2≤|actualEnvelopeSlope α δ T y|:=by
  have hy0:0<y:=zero_lt_one.trans_le hy
  rcases hδ with rfl|rfl
  · exact actualEnvelopeSlope_plus hα hT hy0
  · rcases eq_or_lt_of_le hT with rfl|hT'
    · norm_num [actualEnvelopeSlope]
    · exact actualEnvelopeSlope_high hα hα1 hT' hy0 hyB

theorem actualEnvelopeRay_exists {α δ s ε C N T:ℝ}(hα:0<α)(hα1:α<1)(hT:0≤T)(hδ:δ=1∨δ= -1)
    (hs:0<s)(hε:0<ε)(hεs:ε<s)(hC:0<C)(hN:1≤N)(γ κ τ:ℝ)
    (hBound:∀y≥1,actualBesselWeight s γ κ τ N y≤C*y^(-s+ε)):
    Tendsto (fun R:ℝ=>∫y in 0..R,actualEnvelopeOscillation α δ s γ κ τ N T y) atTop
      (𝓝 (actualEnvelopeRay α δ s γ κ τ N T)):=by
  let D:=8*C*(1+(|s|+|γ|+|κ|+|τ|)/(s-ε))
  have hD:0≤D:=by dsimp[D];positivity
  apply actualImproperPositiveRay_threshold (T:=max 1 (actualEnvelopeRight α T)) (a:=s-ε) (D:=D)
    _ (actualEnvelopeOscillation_continuous hα δ s γ κ τ N T) hD (by linarith)
  intro R hR S hS
  have hR1:1≤R:=(le_max_left _ _).trans hR
  have hR2:actualEnvelopeRight α T≤R:=(le_max_right _ _).trans hR
  simpa only [neg_sub,show ε-s= -s+ε by ring,D] using
    actualEnvelope_nonstationary hα hα1 hT hs hε hεs hC hN hR1 hS γ κ τ
      (fun y hy=>actualEnvelopeSlope_tail hα hα1 hT hδ (hR1.trans hy.1) (hR2.trans hy.1)) hBound

theorem actualEnvelopeRay_error {α δ s ε C N T R:ℝ}(hα:0<α)(hα1:α<1)(hT:0≤T)(hδ:δ=1∨δ= -1)
    (hs:0<s)(hε:0<ε)(hεs:ε<s)(hC:0<C)(hN:1≤N)(hR:1≤R)(hRB:actualEnvelopeRight α T≤R)(γ κ τ:ℝ)
    (hBound:∀y≥1,actualBesselWeight s γ κ τ N y≤C*y^(-s+ε)):
    ‖actualEnvelopeRay α δ s γ κ τ N T-(∫y in 0..R,actualEnvelopeOscillation α δ s γ κ τ N T y)‖≤
      8*C*(1+(|s|+|γ|+|κ|+|τ|)/(s-ε))*R^(-s+ε):=by
  let D:=8*C*(1+(|s|+|γ|+|κ|+|τ|)/(s-ε))
  have H:=actualImproperPositiveRay_threshold_error (T:=max 1 (actualEnvelopeRight α T)) (a:=s-ε) (D:=D)
    (actualEnvelopeOscillation α δ s γ κ τ N T) (actualEnvelopeOscillation_continuous hα δ s γ κ τ N T)
    (by dsimp[D];positivity) (by linarith)
    (fun a ha b hb=>by
      have ha1:1≤a:=(le_max_left _ _).trans ha
      have ha2:actualEnvelopeRight α T≤a:=(le_max_right _ _).trans ha
      simpa only [neg_sub,show ε-s= -s+ε by ring,D] using
        actualEnvelope_nonstationary hα hα1 hT hs hε hεs hC hN ha1 hb γ κ τ
          (fun y hy=>actualEnvelopeSlope_tail hα hα1 hT hδ (ha1.trans hy.1) (ha2.trans hy.1)) hBound) (max_le hR hRB)
  simpa only [actualEnvelopeRay,neg_sub,show ε-s= -s+ε by ring,D] using H

theorem actualEnvelopeRay_plus_error {α s ε C N T:ℝ}(hα:0<α)(hα1:α<1)(hT:0≤T)
    (hs:0<s)(hε:0<ε)(hεs:ε<s)(hC:0<C)(hN:1≤N)(γ κ τ:ℝ)
    (hBound:∀y≥1,actualBesselWeight s γ κ τ N y≤C*y^(-s+ε)):
    ‖actualEnvelopeRay α 1 s γ κ τ N T-(∫y in 0..1,actualEnvelopeOscillation α 1 s γ κ τ N T y)‖≤
      8*C*(1+(|s|+|γ|+|κ|+|τ|)/(s-ε)):=by
  let D:=8*C*(1+(|s|+|γ|+|κ|+|τ|)/(s-ε))
  have H:=actualImproperPositiveRay_threshold_error (T:=1) (a:=s-ε) (D:=D)
    (actualEnvelopeOscillation α 1 s γ κ τ N T) (actualEnvelopeOscillation_continuous hα 1 s γ κ τ N T)
    (by dsimp[D];positivity) (by linarith)
    (fun a ha b hb=>by
      simpa only [neg_sub,show ε-s= -s+ε by ring,D] using
        actualEnvelope_nonstationary hα hα1 hT hs hε hεs hC hN ha hb γ κ τ
          (fun y hy=>actualEnvelopeSlope_plus hα hT (zero_lt_one.trans_le (ha.trans hy.1))) hBound)
    (R:=1) le_rfl
  simpa only [actualEnvelopeRay,Real.one_rpow,mul_one,D] using H

theorem actualEnvelopeRay_uniform {α s:ℝ}(hα:0<α)(hα1:α<1)(hs:0<s)(hs1:s<1)(γ κ τ:ℝ):
    ∃A:ℝ,0<A∧∀N≥1,∀T≥0,T≤N^α→∀δ:ℝ,δ=1∨δ= -1→
      ‖actualEnvelopeRay α δ s γ κ τ N T‖≤A*N^((α/(1-α))*max (1/2-s) 0):=by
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
  refine ⟨A,hA,fun N hN T hT hTN δ hδ=>?_⟩
  have hN0:0<N:=zero_lt_one.trans_le hN
  have hBig:1≤N^q:=Real.one_le_rpow hN hq
  let v:=actualEnvelopeOscillation α δ s γ κ τ N T
  have hv:=actualEnvelopeOscillation_continuous hα δ s γ κ τ N T
  have hE1:‖∫y in (0:ℝ)..1,v y‖≤C/(1-s-ε):=
    actualEnvelope_near_zero hα hsε hC γ κ τ
      (fun y hy=>(hEnv N hN y hy.1).1 hy.2)
  have hBound:∀y≥1,actualBesselWeight s γ κ τ N y≤C*y^(-s+ε):=
    fun y hy=>(hEnv N hN y (zero_lt_one.trans_le hy)).2 hy
  have Hnorm (x y:ℂ):‖x‖≤‖x-y‖+‖y‖:=by simpa only [sub_add_cancel] using norm_add_le (x-y) y
  have hSmall:‖actualEnvelopeRay α δ s γ κ τ N T‖≤C/(1-s-ε)+B→
      ‖actualEnvelopeRay α δ s γ κ τ N T‖≤A*N^q:=by
    intro H
    exact H.trans ((by dsimp[A];nlinarith only [hB,mul_nonneg hG hJ] :
      C/(1-s-ε)+B≤A).trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hBig hA.le))
  rcases hδ with rfl|rfl
  · apply hSmall
    change ‖actualEnvelopeRay α 1 s γ κ τ N T‖≤_
    exact (Hnorm _ (∫y in 0..1,v y)).trans (by
      have H:=actualEnvelopeRay_plus_error hα hα1 hT hs hε hεs hC hN γ κ τ hBound
      change ‖actualEnvelopeRay α 1 s γ κ τ N T-(∫y in 0..1,v y)‖≤B at H
      linarith only [H,hE1])
  · by_cases hSmallB:actualEnvelopeRight α T≤1
    · apply hSmall
      have H:=actualEnvelopeRay_error hα hα1 hT (Or.inr rfl) hs hε hεs hC hN le_rfl hSmallB γ κ τ hBound
      rw [Real.one_rpow,mul_one] at H
      exact (Hnorm _ (∫y in 0..1,v y)).trans (by change ‖actualEnvelopeRay α (-1) s γ κ τ N T-(∫y in 0..1,v y)‖≤B at H;linarith only [H,hE1])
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
      have hLower:‖∫y in 1..a,v y‖≤B:=by
        rcases le_total (actualEnvelopeLeft α T) 1 with h|h
        · rw [show a=1 from max_eq_left h,intervalIntegral.integral_same,norm_zero];exact hB
        · have H:=actualEnvelope_nonstationary hα hα1 hT hs hε hεs hC hN le_rfl ha γ κ τ
            (fun y hy=>actualEnvelopeSlope_low hα hα1 hT0 (zero_lt_one.trans_le hy.1)
              (hy.2.trans (show a≤actualEnvelopeLeft α T from le_of_eq (max_eq_right h)))) hBound
          rw [Real.one_rpow,mul_one] at H
          exact H
      have hW':∀y:ℝ,1≤y→y≤P*N^(p-1)→actualLogWeight γ κ τ N/actualLogWeight γ κ τ (N*y)≤W:=by
        intro y hy hyN
        have H:N*y≤P*N^p:=by
          have HH:=mul_le_mul_of_nonneg_left hyN hN0.le
          rw [Real.rpow_sub hN0,Real.rpow_one] at HH
          exact HH.trans_eq (by field_simp)
        exact hWcomp N (N*y) hN (by nlinarith only [mul_nonneg hN0.le (sub_nonneg.mpr hy)]) H
      have hS:=actualEnvelope_stationary_window hα hα1 hs hN hT0 hTN hb γ κ τ hW hW'
      change ‖∫y in a..b,v y‖≤G*b^(1/2-s) at hS
      have hPow:=actualEnvelopeRight_normalized_power hα hα1 hT0 hN hTN hb (s:=s)
      have hStation:‖∫y in a..b,v y‖≤G*J*N^q:=hS.trans
        ((mul_le_mul_of_nonneg_left hPow hG).trans_eq (by change G*(J*N^q)=_;ring))
      have hError:=actualEnvelopeRay_error hα hα1 hT (Or.inr rfl) hs hε hεs hC hN hb le_rfl γ κ τ hBound
      have hUpper:‖actualEnvelopeRay α (-1) s γ κ τ N T-(∫y in 0..b,v y)‖≤B:=by
        change ‖actualEnvelopeRay α (-1) s γ κ τ N T-(∫y in 0..b,v y)‖≤B*b^(-s+ε) at hError
        exact hError.trans (by simpa using mul_le_mul_of_nonneg_left (Real.rpow_le_one_of_one_le_of_nonpos hb (by linarith)) hB)
      have hSplit:(∫y in 0..b,v y)=(∫y in 0..1,v y)+(∫y in 1..a,v y)+(∫y in a..b,v y):=by
        rw [intervalIntegral.integral_add_adjacent_intervals (hv.intervalIntegrable _ _) (hv.intervalIntegrable _ _),
          intervalIntegral.integral_add_adjacent_intervals (hv.intervalIntegrable _ _) (hv.intervalIntegrable _ _)]
      have hIntegral:‖∫y in 0..b,v y‖≤C/(1-s-ε)+B+G*J*N^q:=by
        rw [hSplit]
        exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add hE1 hLower)) hStation)
      refine (Hnorm _ (∫y in 0..b,v y)).trans ((add_le_add hUpper hIntegral).trans ?_)
      have H:C/(1-s-ε)+2*B≤(C/(1-s-ε)+2*B)*N^q:=by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hBig (add_nonneg (div_nonneg hC.le (by linarith)) (mul_nonneg (by norm_num) hB))
      dsimp only [A]
      nlinarith only [H]

end
end R532
