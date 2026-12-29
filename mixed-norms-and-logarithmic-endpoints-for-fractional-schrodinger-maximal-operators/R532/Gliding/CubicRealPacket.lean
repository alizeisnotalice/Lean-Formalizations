module
public import R532.Gliding.CubicPacketIdentity

@[expose] public section
namespace R532
open MeasureTheory Set Filter FourierTransform
open scoped Classical ENNReal Topology Interval ContDiff SchwartzMap FourierTransform ComplexConjugate
noncomputable section

def cubicSymSpectrumFn (α s γ κ N lam h δ X σ η:ℝ):ℂ:=
  cubicPositiveSpectrumFn α s γ κ N lam h δ X σ η+
    conj (cubicPositiveSpectrumFn α s γ κ N lam h δ X σ (-η))

theorem cubicSymSpectrumFn_smooth {α s γ κ N lam h δ X σ:ℝ}(hN:0<N)(hlam:1≤lam):
    ContDiff ℝ (⊤:ℕ∞) (cubicSymSpectrumFn α s γ κ N lam h δ X σ):=by
  have H:=cubicPositiveSpectrumFn_smooth (α:=α) (s:=s) (γ:=γ) (κ:=κ) (δ:=δ) (h:=h) (X:=X) (σ:=σ) hN hlam
  exact H.add (Complex.conjCLE.contDiff.comp (H.comp contDiff_id.neg))

theorem cubicSymSpectrumFn_compact {α s γ κ N lam h δ X σ:ℝ}(hh:0<h)(hδ:0<δ):
    HasCompactSupport (cubicSymSpectrumFn α s γ κ N lam h δ X σ):=by
  have H:=cubicPositiveSpectrumFn_compact (α:=α) (s:=s) (γ:=γ) (κ:=κ) (N:=N) (lam:=lam) (X:=X) (σ:=σ) hh hδ
  have Hneg:HasCompactSupport (fun η=>cubicPositiveSpectrumFn α s γ κ N lam h δ X σ (-η)):=
    H.comp_homeomorph (Homeomorph.neg ℝ)
  exact H.add (Hneg.comp_left (map_zero _))

def cubicSymSpectrum (α s γ κ N lam h δ X σ:ℝ)(hN:0<N)(hlam:1≤lam)(hh:0<h)(hδ:0<δ):GlideSchwartz:=
  (cubicSymSpectrumFn_compact (α:=α) (s:=s) (γ:=γ) (κ:=κ) (N:=N) (lam:=lam) (X:=X) (σ:=σ) hh hδ).toSchwartzMap
    (cubicSymSpectrumFn_smooth hN hlam)

theorem cubicSymSpectrum_apply (α s γ κ N lam h δ X σ:ℝ)(hN:0<N)(hlam:1≤lam)(hh:0<h)(hδ:0<δ)(η:ℝ):
    cubicSymSpectrum α s γ κ N lam h δ X σ hN hlam hh hδ η=
      cubicSymSpectrumFn α s γ κ N lam h δ X σ η:=rfl

def cubicWeightedPacket (α s γ κ N lam h δ X σ:ℝ)(hN:0<N)(hlam:1≤lam)(hh:0<h)(hδ:0<δ):GlideSchwartz:=
  𝓕⁻ (cubicSymSpectrum α s γ κ N lam h δ X σ hN hlam hh hδ)

def cubicRawPacket (α s γ κ N lam h δ X σ:ℝ)(hN:0<N)(hlam:1≤lam)(hh:0<h)(hδ:0<δ):GlideSchwartz:=
  SchwartzMap.fourierMultiplierCLM ℂ (glidePaperSymbol (-s) 0 (-γ) (-κ))
    (cubicWeightedPacket α s γ κ N lam h δ X σ hN hlam hh hδ)

theorem cubicWeightedPacket_fourier (α s γ κ N lam h δ X σ:ℝ)(hN:0<N)(hlam:1≤lam)(hh:0<h)(hδ:0<δ):
    𝓕 (cubicWeightedPacket α s γ κ N lam h δ X σ hN hlam hh hδ)=
      cubicSymSpectrum α s γ κ N lam h δ X σ hN hlam hh hδ:=by unfold cubicWeightedPacket;exact fourier_fourierInv_eq _

theorem cubicRawPacket_fourier (α s γ κ N lam h δ X σ:ℝ)(hN:0<N)(hlam:1≤lam)(hh:0<h)(hδ:0<δ)(η:ℝ):
    (𝓕 (cubicRawPacket α s γ κ N lam h δ X σ hN hlam hh hδ)) η=
      glidePaperSymbol (-s) 0 (-γ) (-κ) η*cubicSymSpectrumFn α s γ κ N lam h δ X σ η:=by
  unfold cubicRawPacket
  rw [SchwartzMap.fourierMultiplierCLM_apply,fourier_fourierInv_eq,cubicWeightedPacket_fourier,
    SchwartzMap.smulLeftCLM_apply_apply (glidePaperSymbol_temperate _ _ _ _),smul_eq_mul,cubicSymSpectrum_apply]

theorem cubicRawPacket_weighted (α s γ κ N lam h δ X σ:ℝ)(hN:0<N)(hlam:1≤lam)(hh:0<h)(hδ:0<δ):
    SchwartzMap.fourierMultiplierCLM ℂ (glidePaperSymbol s 0 γ κ)
      (cubicRawPacket α s γ κ N lam h δ X σ hN hlam hh hδ)=
      cubicWeightedPacket α s γ κ N lam h δ X σ hN hlam hh hδ:=by
  unfold cubicRawPacket
  rw [SchwartzMap.fourierMultiplierCLM_fourierMultiplierCLM_apply (glidePaperSymbol_temperate _ _ _ _) (glidePaperSymbol_temperate _ _ _ _)]
  have hEq:(glidePaperSymbol s 0 γ κ)*(glidePaperSymbol (-s) 0 (-γ) (-κ))=fun _=>1:=by
    funext η;simpa only [Pi.mul_apply,neg_zero] using glidePaperSymbol_neg_inverse s 0 γ κ η
  rw [hEq]
  simp

theorem cubicSymSpectrum_conj (α s γ κ N lam h δ X σ η:ℝ):
    cubicSymSpectrumFn α s γ κ N lam h δ X σ (-η)=conj (cubicSymSpectrumFn α s γ κ N lam h δ X σ η):=by
  unfold cubicSymSpectrumFn
  simp only [neg_neg,map_add,Complex.conj_conj]
  ring

theorem cubicRawPacket_real (α s γ κ N lam h δ X σ:ℝ)(hN:0<N)(hlam:1≤lam)(hh:0<h)(hδ:0<δ):
    glideReal (cubicRawPacket α s γ κ N lam h δ X σ hN hlam hh hδ):=by
  let f:=cubicRawPacket α s γ κ N lam h δ X σ hN hlam hh hδ
  have H:∀η,(𝓕 f) (-η)=conj ((𝓕 f) η):=by
    intro η
    unfold f
    rw [cubicRawPacket_fourier,cubicRawPacket_fourier,glidePaperSymbol_conj,cubicSymSpectrum_conj,map_mul]
  simpa using glideInverse_real_of_conj (𝓕 f) H

theorem cubicSymSpectrumFn_support {α s γ κ N lam h δ X σ η:ℝ}
    (hN:0<N)(hlam:1≤lam)(hh:0<h)(hδ:0<δ)(hδ₁:δ≤1/4)(hhN:h*N=lam)
    (hη:|2*Real.pi*η|≤N/2∨2*N≤|2*Real.pi*η|):
    cubicSymSpectrumFn α s γ κ N lam h δ X σ η=0:=by
  have hZero:∀ξ:ℝ, (|2*Real.pi*ξ|≤N/2∨2*N≤|2*Real.pi*ξ|)→cubicPositiveSpectrumFn α s γ κ N lam h δ X σ ξ=0:=by
    intro ξ H
    apply cubicPositiveSpectrumFn_zero hδ
    by_contra! hXi
    have hArg:=cubicScaleCoordinate_argument hN (zero_lt_one.trans_le hlam) hh hhN (η:=ξ)
    have hx:|cubicScaleCoordinate N h ξ|≤1/4:=hXi.le.trans hδ₁
    have hBound:=cubicPacketSmall_base hlam (hx.trans (by norm_num))
    have hX:0<2*Real.pi*ξ:=hArg ▸ mul_pos hN ((by norm_num : (0:ℝ)<1/2).trans_le hBound.1)
    rw [abs_of_pos hX] at H
    have hT:|cubicScaleCoordinate N h ξ/lam|≤1/4:=by rw [abs_div,abs_of_pos (zero_lt_one.trans_le hlam)];exact (div_le_self (abs_nonneg _) hlam).trans hx
    have hLower:(3/4:ℝ)*N≤2*Real.pi*ξ:=by
      rw [← hArg,mul_comm (3/4:ℝ) N]
      exact mul_le_mul_of_nonneg_left (show (3/4:ℝ)≤1+cubicScaleCoordinate N h ξ/lam by linarith [(abs_le.mp hT).1]) hN.le
    have hUpper:2*Real.pi*ξ≤(5/4:ℝ)*N:=by
      rw [← hArg,mul_comm (5/4:ℝ) N]
      exact mul_le_mul_of_nonneg_left (show 1+cubicScaleCoordinate N h ξ/lam≤(5/4:ℝ) by linarith [(abs_le.mp hT).2]) hN.le
    rcases H with H|H <;> linarith only [H,hLower,hUpper,hN]
  unfold cubicSymSpectrumFn
  rw [hZero _ hη,hZero _ (by simpa only [mul_neg,abs_neg] using hη),map_zero,add_zero]

end
end R532
