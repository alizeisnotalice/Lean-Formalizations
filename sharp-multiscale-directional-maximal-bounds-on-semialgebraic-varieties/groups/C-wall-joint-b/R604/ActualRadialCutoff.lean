module
public import R604.ActualRadialSeedFourier
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
@[expose] public section
namespace R604
open Set Metric MeasureTheory FourierTransform
open scoped ENNReal ContDiff FourierTransform SchwartzMap InnerProductSpace Convolution
noncomputable section
set_option maxHeartbeats 1000000

def actualRadialDiskCutoff (d:ℕ):AmbientPacket d:=
  SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ) (actualRadialSeed d) (actualRadialSeed d)

theorem actualRadialDiskCutoff_apply {d:ℕ}(x:Ambient d):
    actualRadialDiskCutoff d x=∫t,actualRadialSeed d t*actualRadialSeed d (x-t):=by
  rw [actualRadialDiskCutoff,SchwartzMap.convolution_apply,MeasureTheory.convolution_def]
  rfl

theorem actualRadialDiskCutoff_zero {d:ℕ}{x:Ambient d}(hx:1/8≤‖x‖):actualRadialDiskCutoff d x=0:=by
  rw [actualRadialDiskCutoff_apply]
  apply integral_eq_zero_of_ae
  filter_upwards [] with t
  by_cases ht:1/16≤‖t‖
  · rw [actualRadialSeed_zero ht,zero_mul];rfl
  · have H:1/16≤‖x-t‖:=by
      have H':‖x‖≤‖t‖+‖x-t‖:=by simpa only [show t+(x-t)=x by abel] using norm_add_le t (x-t)
      linarith
    rw [actualRadialSeed_zero H,mul_zero];rfl

theorem actualRadialDiskCutoff_radial (d:ℕ):JointPsiRadial (actualRadialDiskCutoff d):=by
  intro x y h
  let A:Ambient d≃ₗᵢ[ℝ]Ambient d:=(ℝ ∙ (x-y))ᗮ.reflection
  have hA:A x=y:=Submodule.reflection_sub h
  rw [←hA,actualRadialDiskCutoff_apply,actualRadialDiskCutoff_apply]
  symm
  rw [←A.measurePreserving.integral_comp A.toHomeomorph.measurableEmbedding]
  apply integral_congr_ae
  filter_upwards [] with t
  change actualRadialSeed d (A t)*actualRadialSeed d (A x-A t)=actualRadialSeed d t*actualRadialSeed d (x-t)
  rw [←map_sub,actualRadialSeed_radial d (A t) t (A.norm_map _),actualRadialSeed_radial d (A (x-t)) (x-t) (A.norm_map _)]

theorem actualRadialDiskCutoff_inverse {d:ℕ}(x:Ambient d):
    (𝓕⁻ (actualRadialDiskCutoff d)) x=((𝓕⁻ (actualRadialSeed d)) x)^2:=by
  rw [←SchwartzMap.fourierInv_coe,Real.fourierInv_eq_fourier_neg,SchwartzMap.fourier_coe,
    actualRadialDiskCutoff,SchwartzMap.fourier_convolution,SchwartzMap.pairing_apply_apply,pow_two]
  rw [←SchwartzMap.fourier_coe,←Real.fourierInv_eq_fourier_neg,SchwartzMap.fourierInv_coe]
  rfl

theorem actualRadialDiskCutoff_inverse_positive {d:ℕ}(x:Ambient d):
    ((𝓕⁻ (actualRadialDiskCutoff d)) x).im=0∧0≤((𝓕⁻ (actualRadialDiskCutoff d)) x).re:=by
  have hSeed:(𝓕⁻ (actualRadialSeed d)) x=(((𝓕⁻ (actualRadialSeed d)) x).re:ℂ):=by
    apply Complex.ext <;> simp [actualRadialSeed_inverse_im]
  rw [actualRadialDiskCutoff_inverse,hSeed,←Complex.ofReal_pow,Complex.ofReal_im,Complex.ofReal_re]
  exact ⟨rfl,sq_nonneg _⟩

theorem actualRadialDiskCutoff_inverse_ball_lower {d:ℕ}{x:Ambient d}(hx:‖x‖≤1):
    (actualRadialSeedMass d/2)^2≤((𝓕⁻ (actualRadialDiskCutoff d)) x).re:=by
  have hSeed:(𝓕⁻ (actualRadialSeed d)) x=(((𝓕⁻ (actualRadialSeed d)) x).re:ℂ):=by
    apply Complex.ext <;> simp [actualRadialSeed_inverse_im]
  rw [actualRadialDiskCutoff_inverse,hSeed,←Complex.ofReal_pow,Complex.ofReal_re]
  exact pow_le_pow_left₀ (by positivity [actualRadialSeedMass_pos d]) (actualRadialSeed_inverse_re_lower hx) 2

theorem actual_radial_disk_cutoff (d:ℕ):
    ∃Ψ:AmbientPacket d,∃c:ℝ,0<c∧JointPsiRadial Ψ∧JointPsiUnitSupport Ψ∧
      (∀x,1≤‖x‖→Ψ x=0)∧(∀x,((𝓕⁻ Ψ) x).im=0∧0≤((𝓕⁻ Ψ) x).re)∧
      (∀x,‖x‖≤1→c≤((𝓕⁻ Ψ) x).re):=by
  refine ⟨actualRadialDiskCutoff d,(actualRadialSeedMass d/2)^2,by positivity [actualRadialSeedMass_pos d],
    actualRadialDiskCutoff_radial d,?_,fun x hx=>actualRadialDiskCutoff_zero (by linarith),
    actualRadialDiskCutoff_inverse_positive,fun x hx=>actualRadialDiskCutoff_inverse_ball_lower hx⟩
  intro x hx i
  have H:‖x‖<1/8:=lt_of_not_ge (fun h=>hx (actualRadialDiskCutoff_zero h))
  have hi:|x i|≤‖x‖:=by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x i
  linarith
end
end R604
