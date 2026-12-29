module
public import R532.CFJLZ36AdjointAnnulusFormula

@[expose] public section
namespace R532.CFJLZ36
open MeasureTheory Set Filter FourierTransform
open scoped Classical ENNReal Topology FourierTransform SchwartzMap
noncomputable section
set_option maxHeartbeats 4000000

def adjointSpectralFactor (χ:ℝ→ℝ)(s σ N η:ℝ):ℝ:=
  N^(s-σ)*χ (2*Real.pi*η/N)*actualJapanese (2*Real.pi*η)^(σ-s)

theorem truncatedAdjointSpectrum_factor (χ:ℝ→ℝ)(α s σ N:ℝ)(T:ℝ→ℝ)(g:ℝ→ℂ)(η:ℝ):
    truncatedAdjointSpectrum χ α s σ N T g η=
      (adjointSpectralFactor χ s σ N η:ℂ)*adjointFrequency α σ T g η:=by
  unfold truncatedAdjointSpectrum adjointSpectralFactor truncatedAdjointAmplitude adjointFrequency
  have hJ:0<actualJapanese (2*Real.pi*η):=zero_lt_one.trans_le (actualJapanese_ge_one _)
  have H:=Real.rpow_add hJ (σ-s) (-σ)
  rw [show σ-s+(-σ)= -s by ring] at H
  push_cast
  rw [H]
  push_cast
  ring

theorem adjointDyadic_nonzero_bounds {ξ:ℝ}{j:ℕ}
    (h:dyadicCutoff (ξ/(2:ℝ)^j)≠0):
    (2:ℝ)^j/2 < |ξ| ∧ |ξ|≤3*(2:ℝ)^j:=by
  have hN:0<(2:ℝ)^j:=by positivity
  have h1:1/2 < |ξ/(2:ℝ)^j|:=lt_of_not_ge (fun h' => h (dyadicCutoff_zero_small h'))
  have h2:|ξ/(2:ℝ)^j|≤3:=le_of_not_gt (fun h'=>h (dyadicCutoff_zero_large h'))
  rw [abs_div,abs_of_pos hN] at h1 h2
  exact ⟨by linarith [(lt_div_iff₀ hN).mp h1],(div_le_iff₀ hN).mp h2⟩

theorem adjointDyadic_factor_bound {s σ:ℝ}(hss:σ≤ s)(j:ℕ)(η:ℝ):
    |adjointSpectralFactor dyadicCutoff s σ ((2:ℝ)^j) η|≤2^(s-σ):=by
  by_cases h0:dyadicCutoff (2*Real.pi*η/(2:ℝ)^j)=0
  · simp [adjointSpectralFactor,h0,Real.rpow_nonneg]
  have hN:0<(2:ℝ)^j:=by positivity
  have hJ:0<actualJapanese (2*Real.pi*η):=zero_lt_one.trans_le (actualJapanese_ge_one _)
  have hbound:((2:ℝ)^j)/actualJapanese (2*Real.pi*η)≤2:=by
    apply (div_le_iff₀ hJ).mpr
    linarith [(adjointDyadic_nonzero_bounds h0).1,actualJapanese_abs_le (2*Real.pi*η)]
  have hE:((2:ℝ)^j) ^ (s-σ)*actualJapanese (2*Real.pi*η)^(σ-s)=
      (((2:ℝ)^j)/actualJapanese (2*Real.pi*η))^(s-σ):=by
    rw [show σ-s= -(s-σ) by ring,Real.rpow_neg hJ.le,Real.div_rpow hN.le hJ.le,div_eq_mul_inv]
  unfold adjointSpectralFactor
  rw [abs_mul,abs_mul,abs_of_nonneg (Real.rpow_nonneg hN.le _),abs_of_nonneg (Real.rpow_nonneg hJ.le _)]
  calc
    _=|dyadicCutoff (2*Real.pi*η/(2:ℝ)^j)| *(((2:ℝ)^j)/actualJapanese (2*Real.pi*η))^(s-σ):=by
      rw [←hE];ring
    _≤1*2^(s-σ):=mul_le_mul (dyadicCutoff_bound _) (Real.rpow_le_rpow (by positivity) hbound (sub_nonneg.mpr hss))
      (Real.rpow_nonneg (by positivity) _) (by norm_num)
    _=_:=one_mul _

theorem adjointDyadic_card (I:Finset ℕ)(ξ:ℝ):
    (I.filter (fun j=>dyadicCutoff (ξ/(2:ℝ)^j)≠0)).card≤4:=by
  let J:=I.filter (fun j=>dyadicCutoff (ξ/(2:ℝ)^j)≠0)
  by_cases hJ:J.Nonempty
  · let j₀:=J.min' hJ
    have hj₀:j₀∈J:=J.min'_mem hJ
    have H₀:|ξ|≤3*(2:ℝ)^j₀:=(adjointDyadic_nonzero_bounds (Finset.mem_filter.mp hj₀).2).2
    have H:J⊆Finset.Icc j₀ (j₀+3):=by
      intro j hj
      have H₁: (2:ℝ)^j/2 < |ξ|:=(adjointDyadic_nonzero_bounds (Finset.mem_filter.mp hj).2).1
      have hjmin:j₀≤j:=J.min'_le j hj
      refine Finset.mem_Icc.mpr ⟨hjmin,?_⟩
      by_contra hh
      have hh':j₀+3≤j:=by omega
      have hpow:(2:ℝ)^(j₀+3)≤(2:ℝ)^j:=pow_le_pow_right₀ (by norm_num:1≤(2:ℝ)) hh'
      rw [pow_add] at hpow
      norm_num at hpow
      have hpos:0<(2:ℝ)^j₀:=by positivity
      linarith
    exact (Finset.card_le_card H).trans (by simp;omega)
  · have h:J=∅:=Finset.not_nonempty_iff_eq_empty.mp hJ
    simp [←show J=I.filter (fun j=>dyadicCutoff (ξ/(2:ℝ)^j)≠0) by rfl,h]

theorem adjointAnnulus_pointwise_square {s σ:ℝ}(hss:σ≤ s)(α:ℝ)(T:ℝ→ℝ)(g:ℝ→ℂ)
    (I:Finset ℕ)(η:ℝ):
    (∑j∈I,‖adjointAnnulusSpectrum α s σ ((2:ℝ)^j) T g η‖ₑ^(2:ℝ))≤
      ENNReal.ofReal (4*(2^(s-σ):ℝ)^2)*‖adjointFrequency α σ T g η‖ₑ^(2:ℝ):=by
  let J:=I.filter (fun j=>dyadicCutoff ((2*Real.pi*η)/(2:ℝ)^j)≠0)
  let Z:=adjointFrequency α σ T g η
  let A:=fun j:ℕ=>‖adjointAnnulusSpectrum α s σ ((2:ℝ)^j) T g η‖ₑ^(2:ℝ)
  have hEq:∑j∈J,A j=∑j∈I,A j:=by
    apply Finset.sum_filter_of_ne
    intro j hj hn
    by_contra h
    apply hn
    unfold A adjointAnnulusSpectrum truncatedAdjointSpectrum truncatedAdjointAmplitude
    simp [show dyadicCutoff (2*Real.pi*η/(2:ℝ)^j)=0 from h]
  have hB:∀j, A j≤ENNReal.ofReal ((2^(s-σ):ℝ)^2)*‖Z‖ₑ^(2:ℝ):=by
    intro j
    unfold A adjointAnnulusSpectrum
    rw [truncatedAdjointSpectrum_factor,eNorm_mul,ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
    apply mul_le_mul_left
    rw [←ofReal_norm,Complex.norm_real,Real.norm_eq_abs,←Real.rpow_two,
      ←ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (by norm_num) _) (by norm_num)]
    exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (adjointDyadic_factor_bound hss j η)) (by norm_num)
  have hcard:J.card≤4:=adjointDyadic_card I (2*Real.pi*η)
  rw [←hEq]
  calc
    _≤∑j∈J,ENNReal.ofReal ((2^(s-σ):ℝ)^2)*‖Z‖ₑ^(2:ℝ):=Finset.sum_le_sum (fun j _=>hB j)
    _=(J.card:ℝ≥0∞)*(ENNReal.ofReal ((2^(s-σ):ℝ)^2)*‖Z‖ₑ^(2:ℝ)):=by simp
    _≤4*(ENNReal.ofReal ((2^(s-σ):ℝ)^2)*‖Z‖ₑ^(2:ℝ)):=mul_le_mul_left (by exact_mod_cast hcard) _
    _=_:=by rw [ENNReal.ofReal_mul (by norm_num :0≤(4:ℝ)),ENNReal.ofReal_ofNat,mul_assoc]

end
end R532.CFJLZ36
