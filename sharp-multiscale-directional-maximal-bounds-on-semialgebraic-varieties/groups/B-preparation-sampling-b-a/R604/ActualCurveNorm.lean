module
public import R604.ActualCurvePhysicalTest

@[expose] public section
namespace R604
open MeasureTheory Set Filter
open scoped ENNReal
noncomputable section

def curveLogConstant (n:ℕ):ℝ:=(1/(1280*Real.pi^2*(n:ℝ)*2^n))^(1/2:ℝ)

theorem curveLogConstant_pos {n:ℕ} (hn:0<n):0<curveLogConstant n:=by
  unfold curveLogConstant
  positivity

theorem curveLog_ratio {n m J:ℕ} (hn:0<n) (hm:1<(m:ℝ)) (hlog:100≤Real.log (m:ℝ))
    (hCount:m≤n*J) {A:ℝ≥0∞} (hA:0<A) (hAf:A≠⊤):
    ENNReal.ofReal (curveLogConstant n*Real.log (m:ℝ))≤
      ((A*ENNReal.ofReal ((J:ℝ)*(Real.log (m:ℝ))^3/(320*Real.pi^2*(m:ℝ))))^(1/2:ℝ)) /
      (((2:ℝ≥0∞)^n*A*ENNReal.ofReal (4*Real.log (m:ℝ)))^(1/2:ℝ)):=by
  have hM:0<(m:ℝ):=by linarith
  have hN:0<(n:ℝ):=by exact_mod_cast hn
  have hC:(m:ℝ)≤(n:ℝ)*(J:ℝ):=by exact_mod_cast hCount
  have hJL:1/(n:ℝ)≤(J:ℝ)/(m:ℝ):=(div_le_div_iff₀ hN hM).mpr (by simpa [mul_comm] using hC)
  let l:=Real.log (m:ℝ)
  have hl:0<l:=by dsimp [l];linarith
  have h1:l^3/(320*Real.pi^2*(n:ℝ))≤(J:ℝ)*l^3/(320*Real.pi^2*(m:ℝ)):=by
    have H:=mul_le_mul_of_nonneg_left hJL (show 0≤l^3/(320*Real.pi^2) by positivity)
    convert H using 1 <;> ring
  have hDen:0<(2:ℝ)^n*(4*l):=by positivity
  have hE:ENNReal.ofReal (l^3/(320*Real.pi^2*(n:ℝ)))≤ENNReal.ofReal ((J:ℝ)*l^3/(320*Real.pi^2*(m:ℝ))):=
    ENNReal.ofReal_le_ofReal h1
  change _≤((A*ENNReal.ofReal ((J:ℝ)*l^3/(320*Real.pi^2*(m:ℝ))))^(1/2:ℝ)) /
      (((2:ℝ≥0∞)^n*A*ENNReal.ofReal (4*l))^(1/2:ℝ))
  rw [←ENNReal.div_rpow_of_nonneg _ _ (by norm_num:0≤(1/2:ℝ)),
    show (2:ℝ≥0∞)^n*A*ENNReal.ofReal (4*l)=A*((2:ℝ≥0∞)^n*ENNReal.ofReal (4*l)) by ac_rfl,
    ENNReal.mul_div_mul_left _ _ hA.ne' hAf]
  apply (ENNReal.rpow_le_rpow (ENNReal.div_le_div hE le_rfl) (by norm_num:0≤(1/2:ℝ))).trans'
  rw [←ENNReal.ofReal_ofNat,←ENNReal.ofReal_pow (by norm_num:0≤(2:ℝ)),←ENNReal.ofReal_mul (by positivity),←ENNReal.ofReal_div_of_pos hDen,
    ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num:0≤(1/2:ℝ))]
  apply ENNReal.ofReal_le_ofReal
  change curveLogConstant n*l≤(l^3/(320*Real.pi^2*(n:ℝ))/((2:ℝ)^n*(4*l)))^(1/2:ℝ)
  rw [show l^3/(320*Real.pi^2*(n:ℝ))/((2:ℝ)^n*(4*l))=
      (1/(1280*Real.pi^2*(n:ℝ)*2^n))*l^2 by field_simp <;> ring,
    Real.mul_rpow (by positivity) (by positivity),←Real.rpow_natCast_mul hl.le]
  norm_num [curveLogConstant,Real.rpow_one]

theorem actual_curve_large_lower (n m:ℕ) (hm:1<(m:ℝ)) (hlog:100≤Real.log (m:ℝ))
    (Z:Set (Ambient (n+1))) (hRep:∀v∈Z,IsProjectiveRep v) (hDim:hasCoordinateInterior Z 1):
    ENNReal.ofReal (curveLogConstant (n+1)*Real.log (m:ℝ))≤worstSubsetNorm Z m lineMaximal 2 ∧
    ENNReal.ofReal (curveLogConstant (n+1)*Real.log (m:ℝ))≤worstSubsetNorm Z m lineHilbertMaximal 2:=by
  obtain ⟨V,f,A,hV,hCard,hCount,hA,hAf,hf,hF,hUpper,hPos,hHil⟩:=
    actual_projective_curve_test hm hlog Z hRep hDim
  have hFin:(∫⁻x,ENNReal.ofReal (‖f x‖^2) ∂volume)≠⊤:=ne_top_of_le_ne_top
    (ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofNat_ne_top) hAf) ENNReal.ofReal_ne_top) hUpper
  have hF':(∫⁻x,ENNReal.ofReal (‖f x‖^(2:ℝ)) ∂volume)≠⊤:=by simpa only [Real.rpow_two] using hFin
  have hL:MemLp f 2 volume:=by simpa using memLp_of_finite_power hf (by norm_num:0<(2:ℝ)) hF'
  have hInput:eLpNorm f 2 volume=(∫⁻x,ENNReal.ofReal (‖f x‖^2) ∂volume)^(1/2:ℝ):=by
    simpa only [Real.rpow_two,ENNReal.ofReal_ofNat] using eLpNorm_ofReal_power hf.aestronglyMeasurable (by norm_num:0<(2:ℝ))
  have hNe:eLpNorm f 2 volume≠0:=by
    rw [hInput]
    exact (ENNReal.rpow_pos_of_nonneg hF (by norm_num)).ne'
  have hIn:eLpNorm f 2 volume≤((2:ℝ≥0∞)^(n+1)*A*ENNReal.ofReal (4*Real.log (m:ℝ)))^(1/2:ℝ):=by
    rw [hInput]
    exact ENNReal.rpow_le_rpow hUpper (by norm_num)
  have hPV:=line_finite_strong_two n V f hf.aestronglyMeasurable hFin
  have hV0:∀v∈V,v≠0:=by
    intro v hv h0
    obtain ⟨i,hi,_,_⟩:=hRep v (hV hv)
    simp [h0] at hi
  have hHV:=lineHilbert_finite_strong_two n V hV0 f hf.aestronglyMeasurable hFin
  have hLower (J:Ambient (n+1)→ℝ≥0∞) (hJ:AEMeasurable J volume)
      (hM:A*ENNReal.ofReal ((V.card:ℝ)*(Real.log (m:ℝ))^3/(320*Real.pi^2*(m:ℝ)))≤∫⁻x,(J x)^2 ∂volume):
      (A*ENNReal.ofReal ((V.card:ℝ)*(Real.log (m:ℝ))^3/(320*Real.pi^2*(m:ℝ))))^(1/2:ℝ)≤eLpNorm J 2 volume:=by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hJ.aestronglyMeasurable]
    simp only [ENNReal.toReal_ofNat,ENNReal.rpow_natCast,enorm_eq_self]
    exact ENNReal.rpow_le_rpow (by simpa only [ENNReal.rpow_two] using hM) (by norm_num)
  have H:=curveLog_ratio (Nat.succ_pos n) hm hlog hCount hA hAf
  constructor
  · apply H.trans
    apply (ENNReal.div_le_div (hLower _ hPV.1 hPos) hIn).trans
    unfold worstSubsetNorm strongOperatorNorm
    exact le_iSup_of_le V (le_iSup_of_le hV (le_iSup_of_le hCard
      (le_iSup_of_le f (le_iSup_of_le hL (le_iSup_of_le hNe le_rfl)))))
  · apply H.trans
    apply (ENNReal.div_le_div (hLower _ hHV.1 hHil) hIn).trans
    unfold worstSubsetNorm strongOperatorNorm
    exact le_iSup_of_le V (le_iSup_of_le hV (le_iSup_of_le hCard
      (le_iSup_of_le f (le_iSup_of_le hL (le_iSup_of_le hNe le_rfl)))))

end
end R604
