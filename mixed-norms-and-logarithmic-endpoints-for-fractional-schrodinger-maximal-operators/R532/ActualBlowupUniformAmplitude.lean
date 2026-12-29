module
public import R532.ActualBlowupPhysicalScale
public import R532.ActualKernelFarEnvelope

@[expose] public section
namespace R532
open MeasureTheory Set Filter
open scoped Classical ENNReal NNReal Topology Interval ContDiff
noncomputable section
set_option maxHeartbeats 3000000

abbrev BlowupParam:=ℝ×ℝ×ℝ×ℝ×ℝ

def actualBlowupAmplitude (p:BlowupParam):ℝ:=
  actualPhysicalAmplitude p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2

theorem actualBlowupAmplitude_continuous:Continuous actualBlowupAmplitude:=by
  have H(j:ℕ):Continuous (fun p:BlowupParam=>Real.log (actualLogLevel j p.2.2.2.2)):=
    ((actualLogLevel_smooth j).continuous.comp (by fun_prop)).log
      (fun p=>(actualLogLevel_pos _ _).ne')
  unfold actualBlowupAmplitude
  simp_rw [actualPhysicalAmplitude_exp,actualPhysicalLogAmplitude]
  exact Real.continuous_exp.comp (by fun_prop)

def actualBlowupSlope (p:BlowupParam):ℝ:=
  actualPhysicalLogSlope p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2

theorem actualBlowupSlope_continuous:Continuous actualBlowupSlope:=by
  have H(j:ℕ):Continuous (fun p:BlowupParam=>actualLevelLogSlope j p.2.2.2.2):=
    (actualLevelLogSlope_smooth j).continuous.comp (by fun_prop)
  unfold actualBlowupSlope actualPhysicalLogSlope
  fun_prop

def actualBlowupSlopeD (p:BlowupParam):ℝ:=
  deriv (actualPhysicalLogSlope p.1 p.2.1 p.2.2.1 p.2.2.2.1) p.2.2.2.2

theorem actualBlowupSlopeD_continuous:Continuous actualBlowupSlopeD:=by
  have H(j:ℕ):Continuous (fun p:BlowupParam=>deriv (actualLevelLogSlope j) p.2.2.2.2):=
    ((contDiff_infty_iff_deriv.mp (actualLevelLogSlope_smooth j)).2.continuous).comp (by fun_prop)
  have E:actualBlowupSlopeD=(fun p:BlowupParam=>
    -p.1*deriv (actualLevelLogSlope 0) p.2.2.2.2-
    p.2.1*deriv (actualLevelLogSlope 1) p.2.2.2.2-
    p.2.2.1*deriv (actualLevelLogSlope 2) p.2.2.2.2-
    p.2.2.2.1*deriv (actualLevelLogSlope 3) p.2.2.2.2):=by
      funext p
      exact (actualPhysicalLogSlope_hasDeriv _ _ _ _ _).deriv
  rw [E]
  fun_prop

theorem actualBlowup_cutoff_compact_bounds {slo D:ℝ}(hslo1:slo≤1/2)(hD:0≤D)
    (χ:ℝ→ℝ)(hχ:ContDiff ℝ ∞ χ):
    ∃C:ℝ,0<C∧∀s∈Icc slo (1/2),∀γ∈Icc (-D) D,∀κ∈Icc (-D) D,∀τ∈Icc (-D) D,
      ∀x∈Icc (0:ℝ) 4, let w:=χ*actualPhysicalAmplitude s γ κ τ;
      |w x|≤C∧|deriv w x|≤C∧|deriv (deriv w) x|≤C:=by
  let S:Set BlowupParam:=Icc slo (1/2) ×ˢ (Icc (-D) D ×ˢ (Icc (-D) D ×ˢ (Icc (-D) D ×ˢ Icc (0:ℝ) 4)))
  have hS:IsCompact S:=isCompact_Icc.prod (isCompact_Icc.prod (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)))
  have hn:S.Nonempty:=⟨(slo,0,0,0,0),⟨le_rfl,hslo1⟩,⟨by linarith,hD⟩,⟨by linarith,hD⟩,⟨by linarith,hD⟩,⟨le_rfl,by norm_num⟩⟩
  let x:=fun p:BlowupParam=>p.2.2.2.2
  let w (p:BlowupParam):ℝ:=χ (x p)*actualBlowupAmplitude p
  let w1(p:BlowupParam):ℝ:=deriv χ (x p)*actualBlowupAmplitude p+χ (x p)*actualBlowupAmplitude p*actualBlowupSlope p
  let w2(p:BlowupParam):ℝ:=deriv (deriv χ) (x p)*actualBlowupAmplitude p+
    2*deriv χ (x p)*actualBlowupAmplitude p*actualBlowupSlope p+
    χ (x p)*actualBlowupAmplitude p*(actualBlowupSlope p^2+actualBlowupSlopeD p)
  have hd:ContDiff ℝ ∞ (deriv χ):=(contDiff_infty_iff_deriv.mp hχ).2
  have hχ0:Continuous (fun p:BlowupParam=>χ (x p)):=hχ.continuous.comp (by dsimp[x];fun_prop)
  have hχ1:Continuous (fun p:BlowupParam=>deriv χ (x p)):=hd.continuous.comp (by dsimp[x];fun_prop)
  have hχ2:Continuous (fun p:BlowupParam=>deriv (deriv χ) (x p)):=
    (contDiff_infty_iff_deriv.mp hd).2.continuous.comp (by dsimp[x];fun_prop)
  have hw:Continuous w:=hχ0.mul actualBlowupAmplitude_continuous
  have hw1:Continuous w1:= (hχ1.mul actualBlowupAmplitude_continuous).add
    ((hχ0.mul actualBlowupAmplitude_continuous).mul actualBlowupSlope_continuous)
  have hw2:Continuous w2:=((hχ2.mul actualBlowupAmplitude_continuous).add
    (((continuous_const.mul hχ1).mul actualBlowupAmplitude_continuous).mul actualBlowupSlope_continuous)).add
    ((hχ0.mul actualBlowupAmplitude_continuous).mul ((actualBlowupSlope_continuous.pow 2).add actualBlowupSlopeD_continuous))
  obtain ⟨p₀,hp₀,H₀⟩:=hS.exists_isMaxOn hn hw.abs.continuousOn
  obtain ⟨p₁,hp₁,H₁⟩:=hS.exists_isMaxOn hn hw1.abs.continuousOn
  obtain ⟨p₂,hp₂,H₂⟩:=hS.exists_isMaxOn hn hw2.abs.continuousOn
  let C:=1+|w p₀|+|w1 p₁|+|w2 p₂|
  refine ⟨C,by dsimp[C];positivity,fun s hs γ hγ κ hκ τ hτ y hy=>?_⟩
  let p:BlowupParam:=(s,γ,κ,τ,y)
  have hp:p∈S:=⟨hs,hγ,hκ,hτ,hy⟩
  have H0:|w p|≤C:=(H₀ hp).trans (by dsimp[C];linarith [abs_nonneg (w1 p₁),abs_nonneg (w2 p₂)])
  have H1:|w1 p|≤C:=(H₁ hp).trans (by dsimp[C];linarith [abs_nonneg (w p₀),abs_nonneg (w2 p₂)])
  have H2:|w2 p|≤C:=(H₂ hp).trans (by dsimp[C];linarith [abs_nonneg (w p₀),abs_nonneg (w1 p₁)])
  let v:=actualPhysicalAmplitude s γ κ τ
  have hv:ContDiff ℝ ∞ v:=actualBesselWeight_smooth _ _ _ _ _
  have hdv:= (contDiff_infty_iff_deriv.mp hv).2
  let u:=χ*v
  have hD1:(deriv u)=fun z=>deriv χ z*v z+χ z*deriv v z:=by
    funext z
    exact ((hχ.differentiable (by simp) z).hasDerivAt.mul (hv.differentiable (by simp) z).hasDerivAt).deriv
  have hD2:deriv (deriv u) y = deriv (deriv χ) y*v y+2*deriv χ y*deriv v y+χ y*deriv (deriv v) y:=by
    rw [hD1]
    have H:=(((hd.differentiable (by simp) y).hasDerivAt.mul
      (hv.differentiable (by simp) y).hasDerivAt).add
      ((hχ.differentiable (by simp) y).hasDerivAt.mul (hdv.differentiable (by simp) y).hasDerivAt)).deriv
    change deriv (deriv χ*v+χ*deriv v) y=_
    rw [H];ring
  have E1:deriv u y=w1 p:=by
    rw [hD1]
    simp only [w1,p,x,v,actualBlowupAmplitude,actualBlowupSlope,actualPhysicalAmplitude_derivative,Pi.mul_apply]
    ring
  have E2:deriv (deriv u) y=w2 p:=by
    rw [hD2]
    simp only [w2,p,x,v,actualBlowupAmplitude,actualBlowupSlope,actualBlowupSlopeD]
    rw [actualPhysicalAmplitude_second,actualPhysicalAmplitude_derivative,Pi.mul_apply]
    ring
  change |u y|≤C∧|deriv u y|≤C∧|deriv (deriv u) y|≤C
  exact ⟨H0,by rwa[E1],by rwa[E2]⟩

end
end R532
