module
public import R532.ActualFractionalTTstarKernel
public import R532.ActualRowIntegral
public import R532.ActualDiagonalPartition
@[expose] public section
namespace R532
open MeasureTheory Set Filter Function
open scoped Classical ENNReal NNReal Topology Interval ContDiff
noncomputable section
set_option maxHeartbeats 3000000

theorem otherEdge_fractionalIntegrand_split {α:ℝ}(hα:0≤α)(χ:ℝ→ℂ)(hχ:Continuous χ)
    (hs:tsupport χ⊆{ξ:ℝ|1/4≤|ξ|∧|ξ|≤4})(X Y:ℝ):
    (∫ξ:ℝ,actualFractionalIntegrand α χ X Y ξ)=
      (∫ξ in (1/8:ℝ)..8,actualFractionalIntegrand α χ X Y ξ)+
      (∫ξ in (-8:ℝ)..(-1/8),actualFractionalIntegrand α χ X Y ξ):=by
  let E:=Ioc (1/8:ℝ) 8
  let F:=Ioc (-8:ℝ) (-1/8)
  let g:=actualFractionalIntegrand α χ X Y
  have hE:MeasurableSet E:=measurableSet_Ioc
  have hF:MeasurableSet F:=measurableSet_Ioc
  have hEF:Disjoint E F:=by
    apply Set.disjoint_left.mpr
    intro x hx hy
    change 1/8<x∧x≤8 at hx
    change -8<x∧x≤ -1/8 at hy
    linarith
  have hSupp:∀x∉E∪F,g x=0:=by
    intro x hx
    have hNZ:χ x=0:=by
      by_contra h
      have H:=hs (subset_closure (show x∈Function.support χ from h))
      change 1/4≤|x|∧|x|≤4 at H
      rcases le_or_gt 0 x with h₀|h₀
      · rw [abs_of_nonneg h₀] at H
        exact hx (Or.inl ⟨by linarith [H.1],by linarith [H.2]⟩)
      · rw [abs_of_neg h₀] at H
        exact hx (Or.inr ⟨by linarith [H.2],by linarith [H.1]⟩)
    unfold g actualFractionalIntegrand actualCutoffSquare
    simp [hNZ]
  have hEq:(E∪F).indicator g=g:=by
    funext x
    by_cases h:x∈E∪F
    · exact indicator_of_mem h _
    · rw [indicator_of_notMem h,hSupp x h]
  have hG:=actualFractionalIntegrand_continuous hα χ hχ X Y
  have hIE:IntegrableOn g E volume:=(hG.continuousOn.intervalIntegrable_of_Icc
    (show (1/8:ℝ)≤8 by norm_num)).1
  have hIF:IntegrableOn g F volume:=(hG.continuousOn.intervalIntegrable_of_Icc
    (show (-8:ℝ)≤ -1/8 by norm_num)).1
  change (∫ξ,g ξ)=(∫ξ in (1/8:ℝ)..8,g ξ)+(∫ξ in (-8:ℝ)..(-1/8),g ξ)
  rw [←hEq,integral_indicator (hE.union hF)]
  rw [hEq]
  rw [setIntegral_union hEF hF hIE hIF,intervalIntegral.integral_of_le (by norm_num:(1/8:ℝ)≤8),
    intervalIntegral.integral_of_le (by norm_num:(-8:ℝ)≤ -1/8)]

theorem otherEdge_fractionalTTstar_envelope {α:ℝ}(hα:0<α)(hα1:α<1)
    (χ:ℝ→ℂ)(hχ:ContDiff ℝ ∞ χ)(hs:tsupport χ⊆{ξ:ℝ|1/4≤|ξ|∧|ξ|≤4}):
    ∃c C M:ℝ,0<c∧0<C∧0≤M∧∀N>0,∀T:ℝ→ℝ,∀x y,x≠y→
      ‖actualFractionalTTstarKernel α N χ T x y‖≤
        M*actualQuadraticEnvelope T (N^(1-α)) c C N 1 x y:=by
  let P:=actualFractionalPhase (a:=1/8) (b:=8) (by norm_num) (by norm_num) hα hα1
  have hn₁:(1/8:ℝ)∉tsupport χ:=by intro h;have H:=hs h;norm_num at H
  have hn₂:(8:ℝ)∉tsupport χ:=by intro h;have H:=hs h;norm_num at H
  have hn₃:(-(1/8):ℝ)∉tsupport χ:=by intro h;have H:=hs h;norm_num at H
  have hn₄:(-8:ℝ)∉tsupport χ:=by intro h;have H:=hs h;norm_num at H
  obtain ⟨A,hA,_,_⟩:=actualAnnulusAmplitude_of_smooth (a:=1/8) (b:=8) (by norm_num)
    (actualCutoffSquare χ) (actualCutoffSquare_smooth χ hχ) (actualCutoffSquare_notMem hn₁) (actualCutoffSquare_notMem hn₂)
  obtain ⟨B,hB,_,_⟩:=actualAnnulusAmplitude_of_smooth (a:=1/8) (b:=8) (by norm_num)
    (fun x=>actualCutoffSquare χ (-x)) ((actualCutoffSquare_smooth χ hχ).comp contDiff_id.neg)
    (actualCutoffSquare_neg_notMem hn₃) (actualCutoffSquare_neg_notMem hn₄)
  let M:ℝ:=(P.globalConstant A+P.globalConstant B)/(2*Real.pi)
  have hPi:0<2*Real.pi:=mul_pos (by norm_num) Real.pi_pos
  refine ⟨P.lowRatio,P.highRatio,M,P.lowRatio_pos,P.highRatio_pos,
    div_nonneg (add_nonneg (P.globalConstant_nonneg A (by norm_num)) (P.globalConstant_nonneg B (by norm_num))) hPi.le,?_⟩
  intro N hN T x y hxy
  let R:=N^α
  have hR:0<R:=Real.rpow_pos_of_pos hN _
  let X:=N*(x-y)
  let Y:=R*(T x-T y)
  have hPos:(∫ξ in (1/8:ℝ)..8,actualFractionalIntegrand α χ X Y ξ)=P.integral A X Y:=by
    unfold ActualAnnulusPhase.integral
    apply intervalIntegral.integral_congr
    intro ξ hξ
    have hξ':ξ∈Icc (1/8:ℝ) 8:=by rw [uIcc_of_le (by norm_num:(1/8:ℝ)≤8)] at hξ;exact hξ
    change actualFractionalIntegrand α χ X Y ξ=A.A ξ*actualPhaseExp (P.phase X Y) ξ
    rw [hA,actualFractionalIntegrand,actualPhaseExp,actualPhaseExp]
    congr 2
    unfold ActualAnnulusPhase.phase
    rw [actualFractionalPhase_value (by norm_num) (by norm_num) hα hα1 ξ hξ']
  have hNeg:(∫ξ in (-8:ℝ)..(-1/8),actualFractionalIntegrand α χ X Y ξ)=P.integral B (-X) Y:=by
    have he:∫ξ in (1/8:ℝ)..8,actualFractionalIntegrand α χ X Y (-ξ)=∫ξ in (-8:ℝ)..(-1/8),actualFractionalIntegrand α χ X Y ξ:=
      by simpa only [show -(1/8:ℝ)=(-1/8:ℝ) by ring] using
        (intervalIntegral.integral_comp_neg (a:=1/8) (b:=8) (actualFractionalIntegrand α χ X Y))
    rw [←he]
    unfold ActualAnnulusPhase.integral
    apply intervalIntegral.integral_congr
    intro ξ hξ
    have hξ':ξ∈Icc (1/8:ℝ) 8:=by rw [uIcc_of_le (by norm_num:(1/8:ℝ)≤8)] at hξ;exact hξ
    change actualFractionalIntegrand α χ X Y (-ξ)=B.A ξ*actualPhaseExp (P.phase (-X) Y) ξ
    rw [hB,actualFractionalIntegrand,actualPhaseExp,actualPhaseExp]
    congr 2
    unfold ActualAnnulusPhase.phase
    rw [actualFractionalPhase_value (by norm_num) (by norm_num) hα hα1 ξ hξ',abs_neg]
    ring
  have hPA:=P.physicalKernel_envelope A (by norm_num) hN hR T hxy.symm
  let T':ℝ→ℝ:=fun t=> -T t
  have hPB:=P.physicalKernel_envelope B (by norm_num) hN hR T' hxy
  have hScale:N/R=N^(1-α):=actualFractionalScale_ratio hN
  have hT' : actualQuadraticEnvelope T' (N/R) P.lowRatio P.highRatio N 1 x y=
      actualQuadraticEnvelope T (N/R) P.lowRatio P.highRatio N 1 x y:=by
    unfold actualQuadraticEnvelope actualStationarySet T'
    congr 1
    congr 1
    ext z
    simp only [neg_sub_neg,abs_sub_comm]
  rw [actualQuadraticEnvelope_swap T (N/R) P.lowRatio P.highRatio N 1 y x] at hPA
  rw [hT'] at hPB
  unfold ActualAnnulusPhase.physicalKernel at hPA hPB
  change ‖(Real.sqrt N:ℂ)*P.integral A X Y‖≤_ at hPA
  have hYX:R*(T' y-T' x)=Y:=by unfold T' Y;ring
  have hXX:N*(y-x)= -X:=by unfold X;ring
  rw [hYX,hXX] at hPB
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg N)] at hPA hPB
  unfold actualFractionalTTstarKernel
  change ‖((Real.sqrt N/(2*Real.pi):ℝ):ℂ)*(∫ξ,actualFractionalIntegrand α χ X Y ξ)‖≤_
  rw [otherEdge_fractionalIntegrand_split hα.le χ hχ.continuous hs X Y,hPos,hNeg,norm_mul,
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (div_nonneg (Real.sqrt_nonneg N) hPi.le)]
  rw [←hScale]
  refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)).trans ?_
  unfold M
  have hC:=add_le_add hPA hPB
  calc
    _=(Real.sqrt N*‖P.integral A X Y‖+Real.sqrt N*‖P.integral B (-X) Y‖)/(2*Real.pi):=by ring
    _≤(P.globalConstant A*actualQuadraticEnvelope T (N/R) P.lowRatio P.highRatio N 1 x y+
      P.globalConstant B*actualQuadraticEnvelope T (N/R) P.lowRatio P.highRatio N 1 x y)/(2*Real.pi):=
      div_le_div_of_nonneg_right hC hPi.le
    _=_:=by ring

end
end R532
