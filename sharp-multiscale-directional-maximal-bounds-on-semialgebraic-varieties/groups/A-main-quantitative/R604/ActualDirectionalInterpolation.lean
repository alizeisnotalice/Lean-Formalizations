module
public import R604.PublicPaperVocabulary
public import R604.ActualInterpolationEndpoints
public import R604.HelperMixedAE
@[expose] public section
namespace R604
open Set MeasureTheory Filter
open scoped Classical ENNReal
noncomputable section
set_option maxHeartbeats 1200000

theorem actual_line_strong_interpolation (n:ℕ)(V:Finset (Ambient (n+1)))(N:ℕ)
    (hN:1≤N)(hCard:V.card≤N){B p:ℝ}(hB:0<B)(hp:1<p)(hp2:p<2)
    (hL2:strongOperatorNorm 2 (lineMaximal V)≤ENNReal.ofReal B):
    strongOperatorNorm (ENNReal.ofReal p) (lineMaximal V)≤
      ENNReal.ofReal ((actualInterpPowerConstant p)^(1/p:ℝ))*
        (ENNReal.ofReal (3*(N:ℝ)))^(2/p-1:ℝ)*(ENNReal.ofReal B)^(2-2/p:ℝ):=by
  have hCongr:∀{f g:Ambient (n+1)→ℂ},f=ᵐ[volume]g→lineMaximal V f=ᵐ[volume]lineMaximal V g:=
    fun {_ _} h=>actual_line_finite_ae_congr n V h
  exact actual_interp_strong_operator (lineMaximal V) _ _ _ (by positivity) hB hp hp2
    (actual_line_weak_endpoint n V N hCard)
    (actual_interp_strong_endpoint_from_norm _ B hB hL2
      (fun g hg hG=>(line_finite_strong_two n V g hg.aestronglyMeasurable hG).1) hCongr (lineMaximal_zero_input n V))
    (actual_line_finite_mixed n V) hCongr

theorem actual_hilbert_strong_interpolation (n:ℕ)(V:Finset (Ambient (n+1)))(hV:∀v∈V,v≠0)(N:ℕ)
    (hN:1≤N)(hCard:V.card≤N){B p:ℝ}(hB:0<B)(hp:1<p)(hp2:p<2)
    (hL2:strongOperatorNorm 2 (lineHilbertMaximal V)≤ENNReal.ofReal B):
    strongOperatorNorm (ENNReal.ofReal p) (lineHilbertMaximal V)≤
      ENNReal.ofReal ((actualInterpPowerConstant p)^(1/p:ℝ))*
        (ENNReal.ofReal (400000*(N:ℝ)))^(2/p-1:ℝ)*(ENNReal.ofReal B)^(2-2/p:ℝ):=by
  have hCongr:∀{f g:Ambient (n+1)→ℂ},f=ᵐ[volume]g→lineHilbertMaximal V f=ᵐ[volume]lineHilbertMaximal V g:=
    fun {_ _} h=>actual_hilbert_finite_ae_congr n V hV h
  have hZero:lineHilbertMaximal V 0=0:=by funext x;simp [lineHilbertMaximal,lineHilbertTruncation]
  exact actual_interp_strong_operator (lineHilbertMaximal V) _ _ _ (by positivity) hB hp hp2
    (actual_hilbert_weak_endpoint n V hV N hCard)
    (actual_interp_strong_endpoint_from_norm _ B hB hL2
      (fun g hg hG=>(lineHilbert_finite_strong_two n V hV g hg.aestronglyMeasurable hG).1) hCongr hZero)
    (actual_hilbert_finite_mixed n V hV) hCongr

-- Source declaration relocated unchanged to PublicPaperVocabulary: actualPlaneWeakConstant

theorem actual_plane_weak_endpoint {n d:ℕ}(hd:0<d)(V:Finset (PlaneMatrix n))(hV:∀P∈V,IsPlaneProjection d P)
    (N:ℕ)(hN:V.card≤N)(g:Ambient n→ℂ)(hg:Measurable g)(hG:(∫⁻x,ENNReal.ofReal ‖g x‖)≠⊤)(t:ℝ)(ht:0<t):
    ENNReal.ofReal t*volume {x|ENNReal.ofReal t<planeMaximal d V g x}≤
      ENNReal.ofReal (actualPlaneWeakConstant d*(N:ℝ))*(∫⁻x,ENNReal.ofReal ‖g x‖):=by
  have H:=plane_finite_weak_one hd V hV g hg.aestronglyMeasurable hG (ENNReal.ofReal_pos.mpr ht) ENNReal.ofReal_ne_top
  have H':volume {x|ENNReal.ofReal t<planeMaximal d V g x}*ENNReal.ofReal t≤_
    :=(ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.mpr ht).ne') (Or.inl ENNReal.ofReal_ne_top)).mp H
  rw [mul_comm] at H'
  apply H'.trans
  unfold actualPlaneWeakConstant
  rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal (HL.unitVolume_ne_top d),ENNReal.ofReal_pow (by norm_num),ENNReal.ofReal_ofNat,ENNReal.ofReal_natCast,
    mul_comm (HL.unitVolume d*(3:ℝ≥0∞)^d)]
  exact mul_le_mul' (mul_le_mul' (by exact_mod_cast hN) le_rfl) le_rfl

theorem actual_plane_strong_interpolation {n d:ℕ}(hd:0<d)(V:Finset (PlaneMatrix n))
    (hV:∀P∈V,IsPlaneProjection d P)(N:ℕ)(hN:1≤N)(hCard:V.card≤N)
    {B p:ℝ}(hB:0<B)(hp:1<p)(hp2:p<2)
    (hL2:strongOperatorNorm 2 (planeMaximal d V)≤ENNReal.ofReal B):
    strongOperatorNorm (ENNReal.ofReal p) (planeMaximal d V)≤
      ENNReal.ofReal ((actualInterpPowerConstant p)^(1/p:ℝ))*
        (ENNReal.ofReal (actualPlaneWeakConstant d*(N:ℝ)))^(2/p-1:ℝ)*(ENNReal.ofReal B)^(2-2/p:ℝ):=by
  have hCongr:∀{f g:Ambient n→ℂ},f=ᵐ[volume]g→planeMaximal d V f=ᵐ[volume]planeMaximal d V g:=
    fun {_ _} h=>actual_plane_finite_ae_congr V hV h
  have hZero:planeMaximal d V 0=0:=by funext x;simp [planeMaximal,planeAverage]
  have hA:0<actualPlaneWeakConstant d*(N:ℝ):=by
    unfold actualPlaneWeakConstant
    exact mul_pos (mul_pos (ENNReal.toReal_pos (HL.unitVolume_pos d).ne' (HL.unitVolume_ne_top d)) (by positivity)) (by positivity)
  exact actual_interp_strong_operator (planeMaximal d V) _ _ _ hA hB hp hp2
    (actual_plane_weak_endpoint hd V hV N hCard)
    (actual_interp_strong_endpoint_from_norm _ B hB hL2
      (fun g hg hG=>(plane_finite_strong_two hd V hV g hg.aestronglyMeasurable hG).1) hCongr hZero)
    (actual_plane_finite_mixed hd V hV) hCongr
end
end R604
