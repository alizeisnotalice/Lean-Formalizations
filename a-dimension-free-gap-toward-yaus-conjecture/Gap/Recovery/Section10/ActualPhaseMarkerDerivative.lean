module

public import Gap.Recovery.ActualPhaseSecondMarkerGraph
public import Gap.Recovery.PhysicalRecoveryBoundedChain

@[expose] public noncomputable section

namespace YauGap.Recovery

open Set Filter MeasureTheory Geometry Heat Endpoint Selection Moving Limit Components Transport
open scoped ENNReal ContDiff NNReal Topology InnerProductSpace

variable {I:ℕ→Input}{B:ℝ}{r:CommonTestResponses I B}
  {p:∀k,RoundDensityBounds (I k).ρ}{L:NNReal}{Nmin:ℕ→ℕ}
  {j J k:ℕ}{K T α:ℝ}{c:ℕ→ℝ}{hc:∀j,0<c j}
  {P:RecoveryRetainedSelection I r p L Nmin j J k K T α c hc}
  {δ C:ℝ}{hδ:0<δ}

namespace ActualPhaseSecondMarkerData

variable (D:ActualPhaseSecondMarkerData P δ C hδ)

def displacementMarker (φ:ℝ→ℝ)(i:ℕ)(t:ℝ)(x:Amb (I k).dim):ℝ:=
  risingCutoff (1/3) (2/3) (D.F i (t,x))*φ (P.list.f i x)

def displacementMarkerGradient (φ:ℝ→ℝ)(i:ℕ)(t:ℝ)(x:Amb (I k).dim):Amb (I k).dim:=
  φ (P.list.f i x) • (deriv (risingCutoff (1/3) (2/3)) (D.F i (t,x)) • D.G i (t,x))+
    (risingCutoff (1/3) (2/3) (D.F i (t,x))) • gradS (φ ∘ P.list.f i) x

/-- True weak jet of rδ=χ0(F)φ(f), from the exact jointly measurable F
and G of P18. -/
theorem displacementMarker_jet {φ:ℝ→ℝ}(hφ:ContDiff ℝ ∞ φ) (i:ℕ)(hi:i∈P.indices)(t:ℝ):
    VolumeHOne (D.displacementMarker φ i t) (D.displacementMarkerGradient φ i t):=by
  exact volumeHOne_mul_smooth
    (recovery_rising_jet (a:=(1/3:ℝ)) (b:=(2/3:ℝ)) (by norm_num) (D.domain_firstJet i hi t))
    (hφ.comp (P.list.f_smooth i))

theorem displacementMarkerGradient_measurable {φ:ℝ→ℝ}(hφ:ContDiff ℝ ∞ φ)
    (i:ℕ)(hi:i∈P.indices):
    Measurable (Function.uncurry (D.displacementMarkerGradient φ i)):=by
  have hF:Measurable (D.F i):=(D.fields i hi).1
  have hG:Measurable (D.G i):=(D.fields i hi).2.1
  have hχ:ContDiff ℝ ∞ (risingCutoff (1/3) (2/3)):=risingCutoff_smooth _ _
  have hDχ:Continuous (deriv (risingCutoff (1/3) (2/3))):=
    ((show ContDiff ℝ ((∞:ℕ∞ω)+1) (risingCutoff (1/3) (2/3)) by simpa using hχ).deriv').continuous
  have hφf:ContDiff ℝ ∞ (φ ∘ P.list.f i):=hφ.comp (P.list.f_smooth i)
  exact (hφf.continuous.measurable.comp measurable_snd).smul
    ((hDχ.measurable.comp hF).smul hG) |>.add
      ((hχ.continuous.measurable.comp hF).smul ((contDiff_gradS hφf).continuous.measurable.comp measurable_snd))

/-- Physical volume gradient cost of the marker rδ. The second derivative
term is controlled by actual P18 overlap, not by a false support
restriction after the resolvent has spread outside the initial band. -/
theorem displacementMarkerGradient_point {φ:ℝ→ℝ}(hφ:ContDiff ℝ ∞ φ)
    (hφB:∀x,φ x∈Icc 0 1)
    {A₀ A₁:ℝ}(hA₀:0≤A₀)(hA₁:0≤A₁)
    (hDχ:∀v,|deriv (risingCutoff (1/3) (2/3)) v|≤A₀)
    (hDφ:∀v,|deriv φ v|≤A₁)
    (i:ℕ)(hi:i∈P.indices)(t:ℝ)(x:Amb (I k).dim):
    ‖D.displacementMarkerGradient φ i t x‖^2≤
      2*A₀^2*‖D.G i (t,x)‖^2+
      6*A₁^2*D.F i (t,x)*((amplitudeLevel i)⁻¹)^2*‖gradS (r.a k) x‖^2:=by
  let f:=P.list.f i
  let F:=D.F i (t,x)
  let G:=D.G i (t,x)
  let χ:=risingCutoff (1/3) (2/3)
  let X:=φ (f x) • (deriv χ F • G)
  let Y:=χ F • gradS (φ ∘ f) x
  have hF:F∈Icc (0:ℝ) 1:=(D.fields i hi).2.2.2.2.1 (t,x)
  have hχF:0≤χ F:=risingCutoff_nonneg _ _ _
  have hχF₁:χ F≤1:=risingCutoff_le_one _ _ _
  have hχF2:(χ F)^2≤3*F:=by
    by_cases hsmall:F≤1/3
    · rw [show χ F=0 from risingCutoff_zero (by norm_num) hsmall]
      simpa using (mul_nonneg (by norm_num : (0:ℝ)≤3) hF.1)
    · have hbig:1<3*F:=by linarith
      exact (pow_le_one₀ hχF hχF₁).trans hbig.le
  have hX:‖X‖^2≤A₀^2*‖G‖^2:=by
    unfold X
    rw [norm_smul,norm_smul,Real.norm_of_nonneg (hφB _).1,mul_pow,mul_pow,Real.norm_eq_abs]
    apply (mul_le_of_le_one_left (by positivity) (pow_le_one₀ (hφB _).1 (hφB _).2)).trans
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hDχ _) 2) (sq_nonneg _)
  have hf:ContDiff ℝ ∞ f:=P.list.f_smooth i
  have hda:gradS f x=(amplitudeLevel i)⁻¹ • gradS (r.a k) x:=by
    change gradS ((amplitudeLevel i)⁻¹ • r.a k) x=_
    rw [gradS_smul _ (r.smooth k).2.1,Pi.smul_apply]
  have hY:‖Y‖^2≤3*A₁^2*F*((amplitudeLevel i)⁻¹)^2*‖gradS (r.a k) x‖^2:=by
    unfold Y
    rw [round_gradient_chain (hf.differentiable (by simp)) (hφ.differentiable (by simp))]
    change ‖χ F • (deriv φ (f x) • gradS f x)‖^2≤_
    rw [hda,
      norm_smul,norm_smul,norm_smul,Real.norm_of_nonneg hχF,Real.norm_eq_abs,Real.norm_eq_abs,
      mul_pow,mul_pow,mul_pow,sq_abs]
    have hA:=pow_le_pow_left₀ (abs_nonneg _) (hDφ (f x)) 2
    rw [sq_abs] at hA
    simp only [sq_abs]
    let Z:=((amplitudeLevel i)⁻¹)^2*‖gradS (r.a k) x‖^2
    have hZ:0≤Z:=mul_nonneg (sq_nonneg _) (sq_nonneg _)
    calc
      _ = (χ F)^2*(deriv φ (f x))^2*Z:=by dsimp [Z];ring
      _ ≤ (3*F)*A₁^2*Z:=mul_le_mul_of_nonneg_right
        (mul_le_mul hχF2 hA (sq_nonneg _) (mul_nonneg (by norm_num) hF.1)) hZ
      _ = _:=by dsimp [Z];ring
  have htri:=pow_le_pow_left₀ (norm_nonneg _) (norm_add_le X Y) 2
  change ‖X+Y‖^2≤_
  nlinarith only [htri,hX,hY,sq_nonneg (‖X‖-‖Y‖)]

end ActualPhaseSecondMarkerData

end YauGap.Recovery
