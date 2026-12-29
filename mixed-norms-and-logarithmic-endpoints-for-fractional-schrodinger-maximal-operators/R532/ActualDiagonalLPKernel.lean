module
public import R532.ActualDiagonalLPFinal
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
@[expose] public section
namespace R532
open Set MeasureTheory Filter Function FourierTransform R532.CFJLZSelection
open scoped ENNReal NNReal Classical FourierTransform ContDiff SchwartzMap BigOperators Topology
noncomputable section

theorem diagonal_kernel_L1 (f:LinePacket)(A B:ℝ)(hA:0≤A)(hB:0≤B)
    (h0:(∫ξ,‖f ξ‖)≤A)(h2:(∫ξ,‖iteratedDeriv 2 f ξ‖)≤B):
    (∫x,‖𝓕⁻ f x‖)≤(A+B/(2*Real.pi)^2)*Real.pi:=by
  have hpt(x:ℝ):‖𝓕⁻ f x‖≤(A+B/(2*Real.pi)^2)*(1+x^2)⁻¹:=by
    have H:‖𝓕⁻ f x‖≤A:=(lineFourierInv_norm_le_L1 f x).trans h0
    have H2:((2*Real.pi*|x|)^2)*‖𝓕⁻ f x‖≤B:=(lineFourierInv_derivative_bound f 2 x).trans h2
    have H3:x^2*‖𝓕⁻ f x‖≤B/(2*Real.pi)^2:=by
      apply (le_div_iff₀ (by positivity)).mpr
      rw[mul_pow,sq_abs] at H2
      nlinarith only[H2]
    rw[←div_eq_mul_inv]
    apply (le_div_iff₀ (by positivity)).mpr
    nlinarith only[H,H3]
  calc
    _≤∫x,(A+B/(2*Real.pi)^2)*(1+x^2)⁻¹:=integral_mono (𝓕⁻ f).integrable.norm
      (integrable_inv_one_add_sq.const_mul (A+B/(2*Real.pi)^2)) hpt
    _=_:=by rw[integral_const_mul,integral_univ_inv_one_add_sq]

theorem diagonal_cutoff_L1 (χ:ℝ→ℂ)(hs:ContDiff ℝ ∞ χ)(hc:HasCompactSupport χ)
    (A B:ℝ)(hA:0≤A)(hB:0≤B)(h0:(∫ξ,‖χ ξ‖)≤A)(h2:(∫ξ,‖iteratedDeriv 2 χ ξ‖)≤B):
    (∫x,‖𝓕⁻ χ x‖)≤(A+B/(2*Real.pi)^2)*Real.pi:=by
  let f:LinePacket:=hc.toSchwartzMap hs
  have H:=diagonal_kernel_L1 f A B hA hB h0 h2
  rw[←SchwartzMap.fourierInv_coe] at H
  exact H

theorem diagonal_support_integral_le (f:ℝ→ℂ)(hI:Integrable f)(D:ℝ)(_hD:0≤D)
    (hB:∀x,‖f x‖≤D)(hS:∀x∉Icc (-2:ℝ) 2,f x=0):
    (∫x,‖f x‖)≤4*D:=by
  have he:(fun x=>‖f x‖)=(Icc (-2:ℝ) 2).indicator (fun x=>‖f x‖):=by
    funext x
    by_cases h:x∈Icc (-2:ℝ) 2 <;> simp[h,hS x]
  rw[he,integral_indicator measurableSet_Icc]
  calc
    _≤∫x in Icc (-2:ℝ) 2,D:=setIntegral_mono_on hI.norm.integrableOn
      (integrableOn_const (measure_Icc_lt_top.ne)) measurableSet_Icc (fun x _=>hB x)
    _=_:=by rw[setIntegral_const,smul_eq_mul,Measure.real,Real.volume_Icc,ENNReal.toReal_ofReal (by norm_num)];ring

theorem diagonal_cutoff_deriv_zero (χ:ℝ→ℂ)(hS:∀x∉Icc (-2:ℝ) 2,χ x=0)
    (k:ℕ){x:ℝ}(hx:x∉Icc (-2:ℝ) 2):iteratedDeriv k χ x=0:=by
  have he:χ=ᶠ[𝓝 x] (fun _=>0):=by filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hx] with y hy;exact hS y hy
  rw[he.iteratedDeriv_eq k]
  simp

theorem diagonal_cutoff_uniform_L1 (χ:ℝ→ℂ)(hs:ContDiff ℝ ∞ χ)
    (D:ℝ)(hD:0≤D)(hS:∀x∉Icc (-2:ℝ) 2,χ x=0)
    (h0:∀x,‖χ x‖≤D)(h2:∀x,‖iteratedDeriv 2 χ x‖≤D):
    (∫x,‖𝓕⁻ χ x‖)≤(4*D+4*D/(2*Real.pi)^2)*Real.pi:=by
  have hc:HasCompactSupport χ:=HasCompactSupport.of_support_subset_isCompact
    (K:=Icc (-2:ℝ) 2) isCompact_Icc (fun x hx=>not_not.mp (fun h=>hx (hS x h)))
  let f:LinePacket:=hc.toSchwartzMap hs
  have hd:Integrable (iteratedDeriv 2 χ):=by
    have H:Integrable (lineDiffPacket f 2):=(lineDiffPacket f 2).integrable
    have he:(lineDiffPacket f 2:ℝ→ℂ)=iteratedDeriv 2 χ:=funext fun x=>lineDiffPacket_apply f 2 x
    rw[←he]
    exact H
  have H:=diagonal_cutoff_L1 χ hs hc (4*D) (4*D) (by positivity) (by positivity)
    (diagonal_support_integral_le χ f.integrable D hD h0 hS)
    (diagonal_support_integral_le _ hd D hD h2 (fun _ hx=>diagonal_cutoff_deriv_zero χ hS 2 hx))
  linarith
end
end R532
