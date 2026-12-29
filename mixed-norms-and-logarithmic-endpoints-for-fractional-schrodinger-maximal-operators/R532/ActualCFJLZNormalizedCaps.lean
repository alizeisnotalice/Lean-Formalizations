module
public import R532.ActualCFJLZLocalPhaseGeometry

@[expose] public section
namespace R532.Decoupling
open MeasureTheory Set Finset FourierTransform
open scoped Classical BigOperators ENNReal NNReal FourierTransform SchwartzMap
noncomputable section
set_option maxHeartbeats 2000000

def phaseHorizontalNormalizer (X:ℝ):ℝ:=4*(3+X)

theorem phaseHorizontalNormalizer_pos {X:ℝ}(hX:0 ≤ X):0 < phaseHorizontalNormalizer X:=by
  unfold phaseHorizontalNormalizer; positivity

def phaseFrequencyMap (φ:ℝ→ℝ)(a A X:ℝ)(hA:0 < A)(hX:0 ≤ X)(hc:iteratedDeriv 2 φ a ≠ 0):Plane≃L[ℝ]Plane:=
  lowerShear (deriv φ a) (phaseHorizontalNormalizer X/A)
    ((phaseHorizontalNormalizer X)^2*iteratedDeriv 2 φ a/(2*A^2))
    (div_ne_zero (phaseHorizontalNormalizer_pos hX).ne' hA.ne')
    (div_ne_zero (mul_ne_zero (pow_ne_zero _ (phaseHorizontalNormalizer_pos hX).ne') hc) (by positivity))

def phaseFrequencyCenter (φ:ℝ→ℝ)(a:ℝ):Plane:=planePair a (φ a)

theorem phaseFrequencyMap_U (φ:ℝ→ℝ)(a A X:ℝ)(hA:0 < A)(hX:0 ≤ X)(hc:iteratedDeriv 2 φ a ≠ 0)(ξ:Plane):
    phaseU a A (phaseFrequencyMap φ a A X hA hX hc ξ+phaseFrequencyCenter φ a)=phaseHorizontalNormalizer X*ξ 0:=by
  simp [phaseU,phaseFrequencyMap,phaseFrequencyCenter,PiLp.add_apply]
  field_simp

theorem phaseFrequencyMap_V (φ:ℝ→ℝ)(a A X:ℝ)(hA:0 < A)(hX:0 ≤ X)(hc:iteratedDeriv 2 φ a ≠ 0)(ξ:Plane):
    phaseV φ a A (phaseFrequencyMap φ a A X hA hX hc ξ+phaseFrequencyCenter φ a)=
      (phaseHorizontalNormalizer X)^2*iteratedDeriv 2 φ a*ξ 1/2:=by
  simp [phaseV,phaseFrequencyMap,phaseFrequencyCenter,PiLp.add_apply]
  field_simp
  ring

def normalizedCenter (a A X ν:ℝ):ℝ:=A*(ν-a)/phaseHorizontalNormalizer X
def normalizedWidth (X:ℝ):ℝ:=(X+1)/phaseHorizontalNormalizer X
def normalizedThickness (X Y M₂ M₃ c:ℝ):ℝ:=2*localParabolaBudget X Y M₂ M₃/((phaseHorizontalNormalizer X)^2*c)

theorem normalized_width_nonneg {X:ℝ}(hX:0 ≤ X):0 ≤ normalizedWidth X:=
  div_nonneg (by linarith) (phaseHorizontalNormalizer_pos hX).le

theorem normalized_thickness_nonneg {X Y M₂ M₃ c:ℝ}
    (hX:0 ≤ X)(hY:0 ≤ Y)(hM₂:0 ≤ M₂)(hM₃:0 ≤ M₃)(hc:0 < c):
    0 ≤ normalizedThickness X Y M₂ M₃ c:=by
  unfold normalizedThickness localParabolaBudget; positivity

theorem normalizedCenter_spacing {a A X ν ν' L:ℝ}(hA:0 < A)(hX:0 ≤ X)(hL:0 < L)
    (hs:4/(A*L) ≤ |ν-ν'|):
    (4/phaseHorizontalNormalizer X)/L ≤ |normalizedCenter a A X ν-normalizedCenter a A X ν'|:=by
  let R:=phaseHorizontalNormalizer X
  have hR:0 < R:=phaseHorizontalNormalizer_pos hX
  unfold normalizedCenter
  change (4/R)/L ≤ |A*(ν-a)/R-A*(ν'-a)/R|
  rw [show A*(ν-a)/R-A*(ν'-a)/R=(A/R)*(ν-ν') by ring,abs_mul,abs_of_nonneg (by positivity)]
  calc
    _ = (A/R)*(4/(A*L)):=by field_simp [hA.ne',hR.ne',hL.ne']
    _ ≤ _:=mul_le_mul_of_nonneg_left hs (by positivity)

theorem phase_normalized_geometric_cap {φ:ℝ→ℝ}{a A X Y ν L M₂ M₃ c:ℝ}
    (hA:0 < A)(hX:0 ≤ X)(hL:0 < L)(hc:0 < c)
    (hcurv:c ≤ |iteratedDeriv 2 φ a|)(hcn:iteratedDeriv 2 φ a ≠ 0)
    (ξ:Plane)
    (hU:|phaseU a A (phaseFrequencyMap φ a A X hA hX hcn ξ+phaseFrequencyCenter φ a)| ≤ 3+X)
    (hcen:|phaseU a A (phaseFrequencyMap φ a A X hA hX hcn ξ+phaseFrequencyCenter φ a)-A*(ν-a)| ≤ (X+1)/L)
    (hV:|phaseV φ a A (phaseFrequencyMap φ a A X hA hX hcn ξ+phaseFrequencyCenter φ a)-
      iteratedDeriv 2 φ a*(phaseU a A (phaseFrequencyMap φ a A X hA hX hcn ξ+phaseFrequencyCenter φ a))^2/2|
      ≤ localParabolaBudget X Y M₂ M₃/L^2):
    |ξ 0| ≤ 1/4 ∧ |ξ 1-(ξ 0)^2| ≤ normalizedThickness X Y M₂ M₃ c/L^2 ∧
      |ξ 0-normalizedCenter a A X ν| ≤ normalizedWidth X/L:=by
  let R:=phaseHorizontalNormalizer X
  have hR:0 < R:=phaseHorizontalNormalizer_pos hX
  rw [phaseFrequencyMap_U] at hU hcen
  rw [phaseFrequencyMap_U,phaseFrequencyMap_V] at hV
  change |R*ξ 0| ≤ 3+X at hU
  change |R*ξ 0-A*(ν-a)| ≤ (X+1)/L at hcen
  change |R^2*iteratedDeriv 2 φ a*ξ 1/2-iteratedDeriv 2 φ a*(R*ξ 0)^2/2| ≤ _ at hV
  rw [abs_mul,abs_of_pos hR] at hU
  refine ⟨?_,?_,?_⟩
  · have hh:|ξ 0| ≤ (3+X)/R:=(le_div_iff₀ hR).2 (by linarith)
    convert hh using 1
    unfold R phaseHorizontalNormalizer
    field_simp
  · have hcoef:0 < R^2*c/2:=by positivity
    have he:|R^2*iteratedDeriv 2 φ a*ξ 1/2-iteratedDeriv 2 φ a*(R*ξ 0)^2/2|=
      (R^2*|iteratedDeriv 2 φ a|/2)*|ξ 1-(ξ 0)^2|:=by
      rw [show R^2*iteratedDeriv 2 φ a*ξ 1/2-iteratedDeriv 2 φ a*(R*ξ 0)^2/2=
        (R^2*iteratedDeriv 2 φ a/2)*(ξ 1-(ξ 0)^2) by ring,abs_mul,abs_div,abs_mul,
        abs_of_nonneg (sq_nonneg R),abs_of_nonneg (by norm_num:0 ≤ (2:ℝ))]
    rw [he] at hV
    have hh:R^2*c/2*|ξ 1-(ξ 0)^2| ≤ _:= (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hcurv (sq_nonneg R)) (by norm_num)) (abs_nonneg _)).trans hV
    apply (le_div_iff₀ (sq_pos_of_pos hL)).2
    unfold normalizedThickness
    change |ξ 1-(ξ 0)^2| * L^2 ≤ 2*localParabolaBudget X Y M₂ M₃/(R^2*c)
    apply (le_div_iff₀ (mul_pos (sq_pos_of_pos hR) hc)).2
    have hh':R^2*c/2*|ξ 1-(ξ 0)^2| * L^2 ≤ localParabolaBudget X Y M₂ M₃:=(le_div_iff₀ (sq_pos_of_pos hL)).1 hh
    nlinarith
  · unfold normalizedCenter normalizedWidth
    change |ξ 0-A*(ν-a)/R| ≤ (X+1)/R/L
    rw [show ξ 0-A*(ν-a)/R=(R*ξ 0-A*(ν-a))/R by field_simp [hR.ne']]
    rw [abs_div,abs_of_pos hR]
    calc
      _ ≤ ((X+1)/L)/R:=div_le_div_of_nonneg_right hcen hR.le
      _ = _:=by ring

theorem child_freq_inside_phaseDomain {φ:ℝ→ℝ}{ν A L X Y:ℝ}
    (hA:0 < A)(hL:1 ≤ L)(hAL:L^2 ≤ A)(hLarge:X+2 ≤ L)(hX:0 ≤ X)(hν:|ν| ≤ 2)
    {ζ:Plane}(hζ:ζ∈phaseBox φ ν (A*L) X Y):ζ 0∈phaseDomain:=by
  have hLp:0 < L:=zero_lt_one.trans_le hL
  have hA':1 ≤ A:=(one_le_pow₀ hL).trans hAL
  have hx':X/(A*L) < 1:=(div_lt_one (mul_pos hA hLp)).2 (by nlinarith [mul_le_mul_of_nonneg_right hA' hLp.le])
  have hx:|ζ 0| < 3:=by
    rw [show ζ 0=ζ 0-ν+ν by ring]
    exact (abs_add_le _ _).trans_lt (by linarith [hζ.1])
  exact abs_lt.mp hx

/-- Complete literal Fourier support producer for the normalized
localized child packets in the interior recursion. No direct
parabola-strip or Taylor remainder hypothesis is assumed. -/
theorem physical_child_normalized_support {φ:ℝ→ℝ}{a ν A L X Y M₂ M₃ c:ℝ}
    (hf:ContDiffOn ℝ 3 φ phaseDomain)(ha:a∈phaseDomain)
    (hA:0 < A)(hL:1 ≤ L)(hAL:L^2 ≤ A)(hLarge:X+2 ≤ L)(hX:0 ≤ X)(hY:0 ≤ Y)
    (hM₂:0 ≤ M₂)(hM₃:0 ≤ M₃)(hc:0 < c)(hcurv:c ≤ |iteratedDeriv 2 φ a|)
    (hcn:iteratedDeriv 2 φ a ≠ 0)
    (h₂:∀x∈phaseDomain,|iteratedDeriv 2 φ x| ≤ M₂)(h₃:∀x∈phaseDomain,|iteratedDeriv 3 φ x| ≤ M₃)
    (hν:|ν-a| ≤ 2/A)(hνbound:|ν| ≤ 2){Ychild:Packet}
    (hYchild:ForwardSupport Ychild (phaseBox φ ν (A*L) X Y))
    (z₀:Plane):
    ForwardSupport (affinePacket (phaseFrequencyMap φ a A X hA hX hcn) (phaseFrequencyCenter φ a)
      (physicalLocalPacket (localizationKernel positiveKernel (deriv φ a) A L hA (zero_lt_one.trans_le hL)) Ychild z₀))
      {ξ| |ξ 0| ≤ 1/4 ∧ |ξ 1-(ξ 0)^2| ≤ normalizedThickness X Y M₂ M₃ c/L^2 ∧
        |ξ 0-normalizedCenter a A X ν| ≤ normalizedWidth X/L}:=by
  have hνdom:ν∈phaseDomain:=abs_lt.mp (hνbound.trans_lt (by norm_num))
  have hψ:=localizationKernel_forwardSupport positiveKernel_support (deriv φ a) A L hA (zero_lt_one.trans_le hL)
  have h:=forwardSupport_mul (forwardSupport_translate hψ z₀) hYchild
  intro ξ hξ
  have hn:𝓕 (physicalLocalPacket (localizationKernel positiveKernel (deriv φ a) A L hA (zero_lt_one.trans_le hL)) Ychild z₀)
      (phaseFrequencyMap φ a A X hA hX hcn ξ+phaseFrequencyCenter φ a) ≠ 0:=by
    intro hz
    apply hξ
    change 𝓕 (affinePacket (phaseFrequencyMap φ a A X hA hX hcn) (phaseFrequencyCenter φ a)
      (physicalLocalPacket (localizationKernel positiveKernel (deriv φ a) A L hA (zero_lt_one.trans_le hL)) Ychild z₀)) ξ=0
    rw [affinePacket_fourier,hz]
  rcases h hn with ⟨τ,hτ,ζ,hζ,he⟩
  have hz:=child_freq_inside_phaseDomain hA hL hAL hLarge hX hνbound hζ
  have hg:=physical_localized_cap_geometry hf ha hνdom hA hL hAL hX hY hM₂ hM₃ h₂ h₃ hν hz hζ hτ
  rw [add_comm ζ τ,he] at hg
  exact phase_normalized_geometric_cap hA hX (zero_lt_one.trans_le hL) hc hcurv hcn ξ hg.1 hg.2.1 hg.2.2

end
end R532.Decoupling
