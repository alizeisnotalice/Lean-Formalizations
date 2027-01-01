module
public import R604.ActualLowerNormWitness

@[expose] public section
namespace R604
open Set MeasureTheory
open scoped ENNReal
noncomputable section

def lowerDimensionConstant (n k:ℕ) (p:ℝ):ℝ:=
  (1/(60*Real.pi))*((1/((n:ℝ)*5^k*2^n))^(1/p:ℝ))

theorem lowerDimensionConstant_pos {n k:ℕ} (hn:0<n) {p:ℝ} (hp:0<p):
    0<lowerDimensionConstant n k p:=by
  unfold lowerDimensionConstant
  positivity

theorem lowerMassRatio_real {n k m J:ℕ} (hn:0<n) (hm:0<m) (hCount:m^k≤n*J):
    let δ:ℝ:=1/(10*(m:ℝ))
    (m:ℝ)^(k+1)/((n:ℝ)*5^k*2^n)≤
      (J:ℝ)*(2*δ)^k/(2^n*(6*δ)^(k+1)) := by
  intro δ
  have hmR:0<(m:ℝ):=by exact_mod_cast hm
  have hnR:0<(n:ℝ):=by exact_mod_cast hn
  have hd:0<δ:=by positivity
  have h2:2*δ=(1:ℝ)/(5*(m:ℝ)):=by dsimp [δ];ring
  have h6:6*δ≤(1:ℝ)/(m:ℝ):=by
    dsimp [δ]
    field_simp [hmR.ne']
    norm_num
  have hc:(m:ℝ)^k≤(n:ℝ)*(J:ℝ):=by exact_mod_cast hCount
  have hB:1/((n:ℝ)*5^k)≤(J:ℝ)*(2*δ)^k:=by
    rw [h2,div_pow,one_pow,mul_pow,mul_one_div]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    have H:=mul_le_mul_of_nonneg_right hc (show 0≤(5:ℝ)^k by positivity)
    convert H using 1 <;> ring
  have hC:2^n*(6*δ)^(k+1)≤(2:ℝ)^n/((m:ℝ)^(k+1)):=by
    have H:=pow_le_pow_left₀ (show 0≤6*δ by positivity) h6 (k+1)
    rw [div_pow,one_pow] at H
    simpa only [mul_one_div] using mul_le_mul_of_nonneg_left H (show 0≤(2:ℝ)^n by positivity)
  calc _=(1/((n:ℝ)*5^k))/((2:ℝ)^n/((m:ℝ)^(k+1)))  :=by field_simp
       _≤((J:ℝ)*(2*δ)^k)/((2:ℝ)^n/((m:ℝ)^(k+1))):=div_le_div_of_nonneg_right hB (by positivity)
       _≤_:=div_le_div_of_nonneg_left (by positivity) (by positivity) hC

theorem lowerMassRatio_ennreal {n k m J:ℕ} (hn:0<n) (hm:0<m) (hCount:m^k≤n*J):
    let δ:ℝ:=1/(10*(m:ℝ))
    ENNReal.ofReal ((m:ℝ)^(k+1)/((n:ℝ)*5^k*2^n))≤
      ((J:ℝ≥0∞)*ENNReal.ofReal (2*δ)^k)/((2:ℝ≥0∞)^n*ENNReal.ofReal (6*δ)^(k+1)) := by
  intro δ
  have hd:0<δ:=by positivity
  have H:=ENNReal.ofReal_le_ofReal (lowerMassRatio_real hn hm hCount)
  change _ ≤ ENNReal.ofReal ((J:ℝ)*(2*δ)^k/(2^n*(6*δ)^(k+1))) at H
  rw [ENNReal.ofReal_div_of_pos (show 0<(2:ℝ)^n*(6*δ)^(k+1) by positivity),ENNReal.ofReal_mul (by positivity:(0:ℝ)≤J),
    ENNReal.ofReal_pow (by positivity:0≤2*δ),ENNReal.ofReal_mul (by positivity:0≤(2:ℝ)^n),
    ENNReal.ofReal_pow (by norm_num:0≤(2:ℝ)),ENNReal.ofReal_pow (by positivity:0≤6*δ),
    ENNReal.ofReal_natCast,ENNReal.ofReal_ofNat] at H
  exact H

theorem lowerRate_formula {n k m J:ℕ} (hn:0<n) (hm:0<m) (hCount:m^k≤n*J)
    {p:ℝ} (hp:0<p) {A:ℝ≥0∞} (hA:0<A) (hAf:A≠⊤)
    {Lw:ℝ} (hLw:1/(60*Real.pi*(m:ℝ))≤Lw):
    let δ:ℝ:=1/(10*(m:ℝ))
    ENNReal.ofReal (lowerDimensionConstant n k p*(m:ℝ)^(((k:ℝ)+1)/p-1))≤
      (ENNReal.ofReal Lw*(A*(J:ℝ≥0∞)*ENNReal.ofReal (2*δ)^k)^(1/p:ℝ))/
        (((2:ℝ≥0∞)^n*A*ENNReal.ofReal (6*δ)^(k+1))^(1/p:ℝ)) := by
  intro δ
  have ha:0≤1/p:=by positivity
  have hmR:0<(m:ℝ):=by exact_mod_cast hm
  have hnR:0<(n:ℝ):=by exact_mod_cast hn
  have hC:0<(n:ℝ)*5^k*2^n:=by positivity
  have hSplit:
      (A*(J:ℝ≥0∞)*ENNReal.ofReal (2*δ)^k)/((2:ℝ≥0∞)^n*A*ENNReal.ofReal (6*δ)^(k+1))=
      ((J:ℝ≥0∞)*ENNReal.ofReal (2*δ)^k)/((2:ℝ≥0∞)^n*ENNReal.ofReal (6*δ)^(k+1)):=by
    rw [mul_assoc,show (2:ℝ≥0∞)^n*A*ENNReal.ofReal (6*δ)^(k+1)=A*((2:ℝ≥0∞)^n*ENNReal.ofReal (6*δ)^(k+1)) by ac_rfl,
      ENNReal.mul_div_mul_left _ _ hA.ne' hAf]
  rw [mul_div_assoc,←ENNReal.div_rpow_of_nonneg _ _ ha,hSplit]
  have H:=ENNReal.rpow_le_rpow (lowerMassRatio_ennreal hn hm hCount) ha
  have hLw':ENNReal.ofReal (1/(60*Real.pi*(m:ℝ)))≤ENNReal.ofReal Lw:=ENNReal.ofReal_le_ofReal hLw
  refine (mul_le_mul' hLw' H).trans' ?_
  rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) ha,←ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  unfold lowerDimensionConstant
  rw [Real.div_rpow (show 0≤(m:ℝ)^(k+1) by positivity) hC.le,←Real.rpow_natCast_mul hmR.le]
  have hR:(m:ℝ)^(((k:ℝ)+1)/p-1) =
      (m:ℝ)^(((k:ℝ)+1)/p) / m:=by rw [Real.rpow_sub hmR,Real.rpow_one]
  rw [hR,Real.div_rpow zero_le_one hC.le,Real.one_rpow,Nat.cast_add,Nat.cast_one]
  rw [show ((k:ℝ)+1)*(1/p)=((k:ℝ)+1)/p by ring]
  exact le_of_eq (by ring)

theorem lowerRate_weak_formula {n k m J:ℕ} (hn:0<n) (hm:0<m) (hCount:m^k≤n*J)
    {A:ℝ≥0∞} (hA:0<A) (hAf:A≠⊤) {Lw:ℝ} (hLw:1/(60*Real.pi*(m:ℝ))≤Lw):
    let δ:ℝ:=1/(10*(m:ℝ))
    ENNReal.ofReal (lowerDimensionConstant n k 1*(m:ℝ)^k)≤
      (ENNReal.ofReal Lw*(A*(J:ℝ≥0∞)*ENNReal.ofReal (2*δ)^k)) /
        ((2:ℝ≥0∞)^n*A*ENNReal.ofReal (6*δ)^(k+1)) := by
  have H:=lowerRate_formula hn hm hCount (p:=1) zero_lt_one hA hAf hLw
  simpa only [div_one,add_sub_cancel_right,Real.rpow_natCast,ENNReal.rpow_one] using H

theorem actual_projective_grid_rate (n k m:ℕ) (hm:0<m) (Z:Set (Ambient (n+1)))
    (hRep:∀v∈Z,IsProjectiveRep v) (hDim:hasCoordinateInterior Z k) {p:ℝ} (hp:0<p):
    ENNReal.ofReal (lowerDimensionConstant (n+1) k p*(m:ℝ)^(((k:ℝ)+1)/p-1))≤
      worstSubsetNorm Z (m^k) lineMaximal (ENNReal.ofReal p) ∧
    ENNReal.ofReal (lowerDimensionConstant (n+1) k p*(m:ℝ)^(((k:ℝ)+1)/p-1))≤
      worstSubsetNorm Z (m^k) lineHilbertMaximal (ENNReal.ofReal p) ∧
    ENNReal.ofReal (lowerDimensionConstant (n+1) k 1*(m:ℝ)^k)≤
      worstSubsetWeakOne Z (m^k) lineMaximal ∧
    ENNReal.ofReal (lowerDimensionConstant (n+1) k 1*(m:ℝ)^k)≤
      worstSubsetWeakOne Z (m^k) lineHilbertMaximal := by
  obtain ⟨V,J,A,hV,hJ,hJm,hCount,hA,hAf,h1,h2,h3,h4⟩:=actual_projective_normWitness n k m hm Z hRep hDim hp
  have hN:0<n+1:=Nat.succ_pos n
  have hCard:V.card≤m^k:=hJ.trans_le hJm
  let δ:ℝ:=1/(10*(m:ℝ))
  have hmR:0<(m:ℝ):=by exact_mod_cast hm
  have hLw:1/(60*Real.pi*(m:ℝ))≤δ/6:=by
    unfold δ
    rw [show (1/(10*(m:ℝ)))/6=1/(60*(m:ℝ)) by ring]
    exact one_div_le_one_div_of_le (by positivity) (by
      have hp:1≤Real.pi:=by linarith [Real.pi_gt_three]
      nlinarith [mul_le_mul_of_nonneg_right hp hmR.le])
  have hLw':1/(60*Real.pi*(m:ℝ))≤δ/(3*Real.pi):=by
    unfold δ
    rw [show (1/(10*(m:ℝ)))/(3*Real.pi)=1/(30*Real.pi*(m:ℝ)) by ring]
    exact one_div_le_one_div_of_le (by positivity) (by nlinarith [mul_pos Real.pi_pos hmR])
  have hδ:0<δ:=by positivity
  refine ⟨?_,?_,?_,?_⟩
  · apply (lowerRate_formula hN hm hCount hp hA hAf (hLw.trans (by linarith :δ/6≤δ/3))).trans
    apply h1.trans
    unfold worstSubsetNorm
    exact le_iSup_of_le V (le_iSup_of_le hV (le_iSup_of_le hCard le_rfl))
  · apply (lowerRate_formula hN hm hCount hp hA hAf (hLw'.trans (show δ/(3*Real.pi)≤(2*δ)/(3*Real.pi) from div_le_div_of_nonneg_right (by linarith) (by positivity)))).trans
    apply h2.trans
    unfold worstSubsetNorm
    exact le_iSup_of_le V (le_iSup_of_le hV (le_iSup_of_le hCard le_rfl))
  · apply (lowerRate_weak_formula hN hm hCount hA hAf hLw).trans
    apply h3.trans
    unfold worstSubsetWeakOne
    exact le_iSup_of_le V (le_iSup_of_le hV (le_iSup_of_le hCard le_rfl))
  · apply (lowerRate_weak_formula hN hm hCount hA hAf hLw').trans
    apply h4.trans
    unfold worstSubsetWeakOne
    exact le_iSup_of_le V (le_iSup_of_le hV (le_iSup_of_le hCard le_rfl))

end
end R604
