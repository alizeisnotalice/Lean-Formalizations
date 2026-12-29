module
public import R532.ActualAnnularIntervalL4
public import R532.ActualCFJLZLocalPairing

@[expose] public section
namespace R532.CFJLZSelection
open Set MeasureTheory Filter Function FourierTransform
open scoped ENNReal NNReal FourierTransform SchwartzMap ComplexConjugate InnerProductSpace ContDiff
noncomputable section

def lineSmoothDual (χ:ℝ→ℂ)(x:ℝ):ℝ→ℂ:=fun ξ=>conj (χ ξ*linePhase ξ x)

theorem lineSmoothDual_compact {χ:ℝ→ℂ}(hc:HasCompactSupport χ)(x:ℝ):
    HasCompactSupport (lineSmoothDual χ x):=by
  have H:HasCompactSupport (fun ξ=>χ ξ*linePhase ξ x):=hc.mul_right
  exact H.comp_left (map_zero (starRingEnd ℂ))

theorem lineSmoothDual_smooth {χ:ℝ→ℂ}(hs:ContDiff ℝ ∞ χ)(x:ℝ):
    ContDiff ℝ ∞ (lineSmoothDual χ x):=by
  have H:ContDiff ℝ ∞ (fun ξ=>linePhase ξ x):=by
    unfold linePhase
    exact Complex.contDiff_exp.comp ((Complex.ofRealCLM.contDiff.comp ((contDiff_const.mul contDiff_id).mul contDiff_const)).mul contDiff_const)
  exact Complex.conjCLE.contDiff.comp (hs.mul H)

def lineSmoothPacket (χ:ℝ→ℂ)(hc:HasCompactSupport χ)(hs:ContDiff ℝ ∞ χ)(x:ℝ):LinePacket:=
  (lineSmoothDual_compact hc x).toSchwartzMap (lineSmoothDual_smooth hs x)

theorem lineSmoothPacket_inv (χ:ℝ→ℂ)(hc:HasCompactSupport χ)(hs:ContDiff ℝ ∞ χ)(x y:ℝ):
    conj (𝓕⁻ (lineSmoothPacket χ hc hs x) y)=𝓕⁻ χ (x-y):=by
  rw[lineFourierInv_integral,lineFourierInv_function,←integral_conj]
  apply integral_congr_ae
  exact ae_of_all _ fun ξ=>by
    change conj (linePhase ξ y*conj (χ ξ*linePhase ξ x))=linePhase ξ (x-y)*χ ξ
    simp only [map_mul,Complex.conj_conj]
    rw[show conj (linePhase ξ y)*(χ ξ*linePhase ξ x)=(conj (linePhase ξ y)*linePhase ξ x)*χ ξ by ring]
    have H:conj (linePhase ξ y)*linePhase ξ x=linePhase ξ (x-y):=by
      unfold linePhase
      rw[←Complex.exp_conj,←Complex.exp_add]
      simp only [map_mul,Complex.conj_ofReal,Complex.conj_I]
      congr 2
      push_cast;ring
    rw[H]

theorem lineSmooth_convolution (χ:ℝ→ℂ)(hc:HasCompactSupport χ)(hs:ContDiff ℝ ∞ χ)
    (f:LineL2)(x:ℝ):
    𝓕⁻ (fun ξ=>χ ξ*(𝓕 f:LineL2) ξ) x=∫y,(𝓕⁻ χ (x-y))*f y:=by
  let q:=lineSmoothPacket χ hc hs x
  have hI:inner ℂ (q.toLp 2) (𝓕 f:LineL2)=𝓕⁻ (fun ξ=>χ ξ*(𝓕 f:LineL2) ξ) x:=by
    rw[L2.inner_def,lineFourierInv_function]
    apply integral_congr_ae
    filter_upwards [q.coeFn_toLp (p:=2) (by norm_num) volume] with ξ hξ
    rw[hξ,RCLike.inner_apply']
    change conj (conj (χ ξ*linePhase ξ x))*(𝓕 f:LineL2) ξ=_
    rw[Complex.conj_conj]
    ring
  rw[←hI]
  have H:=Lp.inner_fourier_eq (𝓕⁻ (q.toLp 2):LineL2) f
  rw[fourier_fourierInv_eq,SchwartzMap.toLp_fourierInv_eq] at H
  rw[H,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(𝓕⁻ q).coeFn_toLp (p:=2) (by norm_num) volume] with y hy
  rw[hy,RCLike.inner_apply',lineSmoothPacket_inv]

end
end R532.CFJLZSelection
