module
public import R532.ActualAnnularPhysicalProjection

@[expose] public section
namespace R532.CFJLZSelection
open Set MeasureTheory Filter Function FourierTransform
open scoped ENNReal NNReal FourierTransform
noncomputable section

/-- Exact inverse transform of the already-selected physical dyadic
frequency under parabolic modulation and dilation. -/
theorem actualScaledFrequency_inv (h:ℝ→ℂ)(a b ν:ℝ){S:ℝ}(hS:0<S)(y:ℝ):
    𝓕⁻ (actualScaledFrequency h a b ν S) y=
      linePhase (-ν) (S*y)*𝓕⁻ ((Ico a b).indicator h) (S*y):=by
  simp only[lineFourierInv_function]
  rw[←integral_const_mul]
  let F:=fun ξ=>linePhase (-ν) (S*y)*(linePhase ξ (S*y)*(Ico a b).indicator h ξ)
  have he:(fun ξ=>linePhase ξ y*actualScaledFrequency h a b ν S ξ)=
      fun ξ=>(1/(S:ℂ))*F (ν+ξ/S):=by
    funext ξ
    unfold actualScaledFrequency F
    have hPhase:linePhase ξ y=linePhase (-ν) (S*y)*linePhase (ν+ξ/S) (S*y):=by
      unfold linePhase
      rw[←Complex.exp_add]
      congr 2;push_cast;field_simp[hS.ne'];ring
    rw[hPhase]
    ring
  rw[he,integral_const_mul,real_affine_frequency_integral _ ν hS,Complex.real_smul]
  field_simp [show (S:ℂ)≠0 by exact_mod_cast hS.ne']
  apply integral_congr_ae
  exact ae_of_all _ fun ξ=>by dsimp[F];ring

def scaledFreqVector (h:ℝ→ℂ)(hh:Measurable h)(hLp:MemLp h 2)(a b ν S:ℝ)(hS:0<S):LineL2:=
  (actualScaledFrequency_memLp h hh hLp a b ν hS).toLp _

theorem scaledFreqVector_ae (h:ℝ→ℂ)(hh:Measurable h)(hLp:MemLp h 2)(a b ν S:ℝ)(hS:0<S):
    (scaledFreqVector h hh hLp a b ν S hS:ℝ→ℂ)=ᵐ[volume]actualScaledFrequency h a b ν S:=
  MemLp.coeFn_toLp _

theorem scaledFreqVector_energy (h:ℝ→ℂ)(hh:Measurable h)(hLp:MemLp h 2)(a b ν S:ℝ)(hS:0<S):
    ‖scaledFreqVector h hh hLp a b ν S hS‖^2=S⁻¹*(∫ξ in Ico a b,‖h ξ‖^2):=by
  rw[frequencyL2_norm_sq]
  have hE:(fun ξ=>‖scaledFreqVector h hh hLp a b ν S hS ξ‖^2)=ᵐ[volume]
      fun ξ=>‖actualScaledFrequency h a b ν S ξ‖^2:=by
    filter_upwards[scaledFreqVector_ae h hh hLp a b ν S hS] with ξ hx
    rw[hx]
  rw[integral_congr_ae hE,actualScaledFrequency_energy _ _ _ _ hS]

theorem scaledFreqVector_support (h:ℝ→ℂ)(hh:Measurable h)(hLp:MemLp h 2)(a b ν S:ℝ)(hS:0<S)
    (hν:ν=(a+b)/2)(hWidth:S*(b-a)≤1):
    ∀ᵐξ∂volume,ξ∈Icc (-(1/2):ℝ) (1/2)∨scaledFreqVector h hh hLp a b ν S hS ξ=0:=by
  filter_upwards[scaledFreqVector_ae h hh hLp a b ν S hS] with ξ hx
  by_cases H:ξ∈Icc (-(1/2):ℝ) (1/2)
  · exact Or.inl H
  · right;rw[hx];by_contra H'
    exact H (actualScaledFrequency_support h hS hν hWidth H')

theorem scaledFreqVector_inverse_ae (h:ℝ→ℂ)(hh:Measurable h)(hLp:MemLp h 2)(a b ν S:ℝ)(hS:0<S)
    (hν:ν=(a+b)/2)(hWidth:S*(b-a)≤1):
    ∀ᵐy∂volume,(𝓕⁻ (scaledFreqVector h hh hLp a b ν S hS):LineL2) y=
      linePhase (-ν) (S*y)*𝓕⁻ ((Ico a b).indicator h) (S*y):=by
  have hI:Integrable (actualScaledFrequency h a b ν S):=by
    exact (integrableOn_iff_integrable_of_support_subset (actualScaledFrequency_support h hS hν hWidth)).mp
      (((actualScaledFrequency_memLp h hh hLp a b ν hS).locallyIntegrable (by norm_num)).integrableOn_isCompact isCompact_Icc)
  filter_upwards[lineInv_toLp (actualScaledFrequency_memLp h hh hLp a b ν hS) hI] with y hy
  change (𝓕⁻ (scaledFreqVector h hh hLp a b ν S hS):LineL2) y=_ at hy
  rw[hy,actualScaledFrequency_inv _ _ _ _ hS]

end
end R532.CFJLZSelection
