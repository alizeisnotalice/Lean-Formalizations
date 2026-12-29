module
public import R532.Gliding.CubicStageFinal

@[expose] public section
namespace R532
open FourierTransform
open scoped Classical FourierTransform SchwartzMap
noncomputable section

theorem cubic_raw_support_of_weighted {s γ κ η:ℝ}(g:GlideSchwartz)
    (h:(𝓕 (SchwartzMap.fourierMultiplierCLM ℂ (glidePaperSymbol s 0 γ κ) g)) η=0):
    (𝓕 g) η=0:=by
  rw [SchwartzMap.fourierMultiplierCLM_apply,fourier_fourierInv_eq,
    SchwartzMap.smulLeftCLM_apply_apply (glidePaperSymbol_temperate _ _ _ _),smul_eq_mul] at h
  have H:=glidePaperSymbol_neg_inverse s 0 γ κ η
  have hn:glidePaperSymbol s 0 γ κ η≠0:=by intro he;rw [he,zero_mul] at H;norm_num at H
  exact (mul_eq_zero.mp h).resolve_left hn

end
end R532
