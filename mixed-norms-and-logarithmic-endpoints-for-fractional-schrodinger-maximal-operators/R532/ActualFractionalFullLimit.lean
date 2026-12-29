module
public import R532.ActualFractionalCenter

@[expose] public section
namespace R532
open MeasureTheory Set Filter
open scoped Classical ENNReal NNReal Topology Interval ContDiff
noncomputable section
set_option maxHeartbeats 3000000

theorem actualFullOscillation_high_scaled_limit {α δ s ε C:ℝ}
    (hα:0<α)(hα1:α<1)(hδ:δ=1∨δ= -1)(hs:0<s)(hε:0<ε)(hεs:ε<s)(hC:0<C)
    (γ κ τ:ℝ)(N:ℝ→ℝ)(hN:∀L≥1,1≤N L)
    (hBound:∀L≥1,∀y≥1,actualBesselWeight s γ κ τ (N L) y≤C*y^(-s+ε)):
    Tendsto (fun L:ℝ=>(L:ℂ)*(actualFullOscillationRay α δ s γ κ τ (N L) (L^2)-
      (∫y in 0..5/4,actualFullOscillation α δ s γ κ τ (N L) (L^2) y))) atTop (𝓝 0):=by
  let B:=4*C*(1+(|s|+|γ|+|κ|+|τ|)/(s-ε))/(actualFullFracHigh α)*(5/4:ℝ)^(-s+ε)
  have H:Tendsto (fun L:ℝ=>B/L) atTop (𝓝 0):=actualStationary_scale_zero B
  rw [tendsto_zero_iff_norm_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall (fun L=>norm_nonneg _)) _ H
  filter_upwards [eventually_ge_atTop (1:ℝ)] with L hL
  have hL0:0<L:=zero_lt_one.trans_le hL
  have hE:=actualFullOscillationRay_error hα hα1 hδ hs hε hεs hC (hN L hL)
    (sq_pos_of_pos hL0) (show (5/4:ℝ)≤5/4 by norm_num) γ κ τ (hBound L hL)
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hL0]
  refine (mul_le_mul_of_nonneg_left hE hL0.le).trans_eq ?_
  dsimp[B]
  field_simp [hL0.ne',(actualFullFracHigh_pos hα hα1).ne'] <;> ring

theorem actualFullOscillation_plus_scaled_center {α s:ℝ}(hα:0<α)(hα1:α<1)
    (γ κ τ:ℝ)(N:ℝ→ℝ)(hN:∀L≥1,1≤N L):
    Tendsto (fun L:ℝ=>(L:ℂ)*(∫y in 3/4..5/4,actualFullOscillation α 1 s γ κ τ (N L) (L^2) y))
      atTop (𝓝 0):=by
  let D:=|s|+|γ|+|κ|+|τ|
  let M:=Real.exp (2*D)*(1+2*D)
  let B:=4*M*(1+D)/α
  have HT:Tendsto (fun L:ℝ=>B/L) atTop (𝓝 0):=actualStationary_scale_zero B
  rw [tendsto_zero_iff_norm_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall (fun L=>norm_nonneg _)) _ HT
  filter_upwards [eventually_ge_atTop (1:ℝ)] with L hL
  have hL0:0<L:=zero_lt_one.trans_le hL
  have hB:=actualFullOscillation_plus_center (s:=s) hα hα1 (hN L hL) (sq_pos_of_pos hL0) γ κ τ
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hL0]
  refine (mul_le_mul_of_nonneg_left hB hL0.le).trans_eq ?_
  change L*(4*M*(1+D)/(L^2*α))=B/L
  dsimp only [B]
  field_simp [hL0.ne',hα.ne']

def actualFractionalDephase (α L:ℝ):ℂ:=
  Complex.exp (((-(L^2*(1-α)):ℝ):ℂ)*Complex.I)

theorem actualFractionalDephase_norm (α L:ℝ):‖actualFractionalDephase α L‖=1:=
  Complex.norm_exp_ofReal_mul_I _

theorem actualFractionalDephase_mul_zero {g:ℝ→ℂ}(α:ℝ)(hg:Tendsto g atTop (𝓝 0)):
    Tendsto (fun L:ℝ=>actualFractionalDephase α L*g L) atTop (𝓝 0):=by
  rw [tendsto_zero_iff_norm_tendsto_zero] at hg ⊢
  have he:∀L:ℝ,‖actualFractionalDephase α L*g L‖=‖g L‖:=by intro L;rw [norm_mul,actualFractionalDephase_norm,one_mul]
  simp_rw [he]
  exact hg

theorem actualFractional_center_minus_limit {α s:ℝ}(hα:0<α)(hα1:α<1)
    (γ κ τ:ℝ)(N:ℝ→ℝ)(hN:∀L≥1,1≤N L)(hNinf:Tendsto N atTop atTop):
    Tendsto (fun L:ℝ=>actualFractionalDephase α L*
      ((L:ℂ)*(∫y in 3/4..5/4,actualFullOscillation α (-1) s γ κ τ (N L) (L^2) y))) atTop
      (𝓝 ((Real.sqrt (α*(1-α)/2):ℂ)⁻¹*actualFresnelConstant)):=by
  have H:=actual_fractional_weighted_stationary hα hα1 s γ κ τ N hN hNinf
  apply H.congr'
  apply Eventually.of_forall
  intro L
  change (L:ℂ)*(∫x in -1/4..1/4,(actualWeightAmplitude s γ κ τ (N L) x:ℂ)*
      actualPhaseExp (fun y=>L^2*(actualFractionalStationaryRaw α y-(1-α))) x)=_
  rw [←actualFullOscillation_center_dephase α s γ κ τ (N L) L]
  unfold actualFractionalDephase
  ring

theorem actualFractionalFull_exponents {α s:ℝ}(hα:0<α)(hα1:α<1)(hs:0<s)(hs1:s≤1/2):
    ∃ε h:ℝ,0<ε∧ε<s∧s+ε+α/2<1∧0<h∧h<α/2∧s+ε+α≤1+h:=by
  have hG:0<1-s-α/2:=by linarith
  let ε:=min (s/2) ((1-s-α/2)/2)
  have hε:0<ε:=lt_min (by positivity) (by positivity)
  have hεs:ε<s:=by dsimp[ε];linarith [min_le_left (s/2) ((1-s-α/2)/2)]
  have hsε:s+ε+α/2<1:=by dsimp[ε];linarith [min_le_right (s/2) ((1-s-α/2)/2)]
  let m:=max 0 (s+ε+α-1)
  have hm:0≤m:=le_max_left _ _
  have hm':m<α/2:=max_lt_iff.mpr ⟨by positivity,by linarith⟩
  let h:=(m+α/2)/2
  have hh:0<h:=by dsimp[h];positivity
  have hha:h<α/2:=by dsimp[h];linarith
  have hExp:s+ε+α≤1+h:=by dsimp[h];linarith [(le_max_right 0 (s+ε+α-1))]
  exact ⟨ε,h,hε,hεs,hsε,hh,hha,hExp⟩

/-- Whole-frequency stationary phase for the exact weighted normalized
positive and negative frequency rays. Both low and high nonstationary
remainders are genuinely o(L^{-1}). The plus phase has no stationary point. -/
theorem actual_fractional_full_stationary {α s:ℝ}(hα:0<α)(hα1:α<1)(hs:0<s)(hs1:s≤1/2)
    (γ κ τ:ℝ)(N:ℝ→ℝ)(hN:∀L≥1,1≤N L)(hNinf:Tendsto N atTop atTop):
    Tendsto (fun L:ℝ=>actualFractionalDephase α L*((L:ℂ)*
      (actualFullOscillationRay α 1 s γ κ τ (N L) (L^2)+
       actualFullOscillationRay α (-1) s γ κ τ (N L) (L^2)))) atTop
      (𝓝 ((Real.sqrt (α*(1-α)/2):ℂ)⁻¹*actualFresnelConstant)):=by
  obtain ⟨ε,h,hε,hεs,hsε,hh,hha,hExp⟩:=actualFractionalFull_exponents hα hα1 hs hs1
  obtain ⟨C,hC,hEnv⟩:=actualBesselWeight_envelope hs hε γ κ τ
  have low(δ:ℝ)(hδ:δ=1∨δ= -1):Tendsto (fun L:ℝ=>(L:ℂ)*
      (∫y in 0..3/4,actualFullOscillation α δ s γ κ τ (N L) (L^2) y)) atTop (𝓝 0):=
    actualFullOscillation_low_limit hα hα1 hδ hC hsε hh hha hExp γ κ τ N hN
      (fun L hL y hy=>(hEnv (N L) (hN L hL) y hy.1).1 (hy.2.trans (by norm_num)))
  have high(δ:ℝ)(hδ:δ=1∨δ= -1):Tendsto (fun L:ℝ=>(L:ℂ)*
    (actualFullOscillationRay α δ s γ κ τ (N L) (L^2)-
     (∫y in 0..5/4,actualFullOscillation α δ s γ κ τ (N L) (L^2) y))) atTop (𝓝 0):=
    actualFullOscillation_high_scaled_limit hα hα1 hδ hs hε hεs hC γ κ τ N hN
      (fun L hL y hy=>(hEnv (N L) (hN L hL) y (zero_lt_one.trans_le hy)).2 hy)
  have hp:=actualFullOscillation_plus_scaled_center hα hα1 (s:=s) γ κ τ N hN
  have hm:=actualFractional_center_minus_limit hα hα1 (s:=s) γ κ τ N hN hNinf
  let K:=actualFractionalDephase α
  have h1:=actualFractionalDephase_mul_zero α (low 1 (Or.inl rfl))
  have h2:=actualFractionalDephase_mul_zero α (low (-1) (Or.inr rfl))
  have h3:=actualFractionalDephase_mul_zero α (high 1 (Or.inl rfl))
  have h4:=actualFractionalDephase_mul_zero α (high (-1) (Or.inr rfl))
  have h5:=actualFractionalDephase_mul_zero α hp
  have H:=(((((h1.add h2).add h3).add h4).add h5).add hm)
  simp only [zero_add] at H
  apply H.congr'
  apply Eventually.of_forall
  intro L
  let f:=actualFullOscillation α 1 s γ κ τ (N L) (L^2)
  let g:=actualFullOscillation α (-1) s γ κ τ (N L) (L^2)
  have hF:=actualFullOscillation_continuous hα 1 s γ κ τ (N L) (L^2)
  have hG:=actualFullOscillation_continuous hα (-1) s γ κ τ (N L) (L^2)
  have hFsplit:(∫y in 0..5/4,f y)=(∫y in 0..3/4,f y)+(∫y in 3/4..5/4,f y):=
    (intervalIntegral.integral_add_adjacent_intervals (hF.intervalIntegrable _ _) (hF.intervalIntegrable _ _)).symm
  have hGsplit:(∫y in 0..5/4,g y)=(∫y in 0..3/4,g y)+(∫y in 3/4..5/4,g y):=
    (intervalIntegral.integral_add_adjacent_intervals (hG.intervalIntegrable _ _) (hG.intervalIntegrable _ _)).symm
  let A:=actualFullOscillationRay α 1 s γ κ τ (N L) (L^2)
  let B:=actualFullOscillationRay α (-1) s γ κ τ (N L) (L^2)
  change K L*((L:ℂ)*(∫y in 0..3/4,f y))+K L*((L:ℂ)*(∫y in 0..3/4,g y))+
    K L*((L:ℂ)*(A-(∫y in 0..5/4,f y)))+
    K L*((L:ℂ)*(B-(∫y in 0..5/4,g y)))+
    K L*((L:ℂ)*(∫y in 3/4..5/4,f y))+
    K L*((L:ℂ)*(∫y in 3/4..5/4,g y))=K L*((L:ℂ)*(A+B))
  rw [hFsplit,hGsplit]
  ring

end
end R532
