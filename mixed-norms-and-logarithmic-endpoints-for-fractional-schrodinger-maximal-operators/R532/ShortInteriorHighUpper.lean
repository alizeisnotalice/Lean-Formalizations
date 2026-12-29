module
public import R532.ShortInteriorHighPhysical

@[expose] public section
namespace R532
open MeasureTheory Set Filter FourierTransform
open scoped Classical ENNReal Topology FourierTransform SchwartzMap
noncomputable section
set_option maxHeartbeats 4000000

def ShortInteriorUnitBound (α s₀ p q:ℝ):Prop:=
  ∃ C>0,∀ f:GlideSchwartz,shortInteriorMaxNorm α 1 q f≤ENNReal.ofReal C*shortInteriorLpNorm p (shortWeightedInput s₀ 0 f)

theorem shortInterior_high_upper {α s s₀ γ p q:ℝ}(hp:1<p)(hq:0<q)
    (hs:0<s-s₀∨s=s₀∧0≤γ)(hUnit:ShortInteriorUnitBound α s₀ p q):
    ∃ C>0,∀ᶠ A:ℝ in atTop,∀ hA:0<A,∀ f:GlideSchwartz,
      shortInteriorMaxNorm α (A^(-α)) q (shortInteriorHighpass A hA f)≤
      ENNReal.ofReal (C*A^(1/p-1/q-s)*shortInteriorLog A^(-γ))*shortInteriorLpNorm p (shortWeightedInput s γ f):=by
  obtain ⟨B,hB,hbudget⟩:=shortInteriorHighSymbol_budget hs
  obtain ⟨C,hC,hUnit⟩:=hUnit
  let K:=1+4*shortInteriorKernelMass*B
  have hK:0<K:=by unfold K;positivity [shortInteriorKernelMass_nonneg]
  refine ⟨C*K,by positivity,?_⟩
  filter_upwards [hbudget] with A hbudget
  obtain ⟨hA1,hI,hAbs,hInf,hD⟩:=hbudget
  intro hA f
  let g:=shortInteriorDilation A⁻¹ (inv_pos.mpr hA) (shortWeightedInput s γ f)
  let h:=shortInteriorDilation A⁻¹ (inv_pos.mpr hA) (shortInteriorHighpass A hA f)
  let m:=shortInteriorHighSymbol s s₀ γ A
  let d:=shortInteriorHighLimit (s-s₀) γ
  let b:=A^(-s)*shortInteriorLog A^(-γ)
  have hb:0<b:=by unfold b;positivity [shortInteriorLog_pos A]
  have hm:ContDiffOn ℝ 2 m (Ioi 0):=(shortInteriorHighSymbol_smooth _ _ _ _).of_le (by simp)
  have hM:=shortInteriorMultiplier_scale_bound (B:=2*Real.pi) (by positivity) hp m d hm hI hInf hD g
    (shortInteriorMultiplier_measurable (shortInteriorHighSymbol_measurable _ _ _ _) _)
  have hd:|d|≤1:=by unfold d shortInteriorHighLimit;split <;> norm_num
  have hCap:|d|+4*shortInteriorKernelMass*(∫u in Ioi 0,|shortInteriorTriangleDensity m u|)≤K:=by
    unfold K;gcongr <;> positivity [shortInteriorKernelMass_nonneg]
  have hM':shortInteriorLpNorm p (shortInteriorMultiplier (fun u=>m (2*Real.pi*u)) g)≤ENNReal.ofReal K*shortInteriorLpNorm p g:=
    hM.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal hCap) _)
  have hMeas:Measurable (shortInteriorMultiplier (fun u=>m (2*Real.pi*u)) g):=
    shortInteriorMultiplier_measurable ((shortInteriorHighSymbol_measurable _ _ _ _).comp (by fun_prop)) g
  have hW:shortInteriorLpNorm p (shortWeightedInput s₀ 0 h)≤ENNReal.ofReal (b*K)*shortInteriorLpNorm p g:=by
    unfold h
    rw [shortInteriorHighpass_weighted_dilate hA,shortInteriorLpNorm_scalar p (by linarith) _ _ hMeas,Complex.norm_real,Real.norm_of_nonneg hb.le]
    exact (mul_le_mul_right hM' _).trans_eq (by rw [←mul_assoc,←ENNReal.ofReal_mul hb.le])
  have hU:=hUnit h
  have hU':shortInteriorMaxNorm α 1 q h≤ENNReal.ofReal (C*(b*K))*shortInteriorLpNorm p g:=
    hU.trans ((mul_le_mul_right hW _).trans_eq (by rw [←mul_assoc,←ENNReal.ofReal_mul hC.le]))
  unfold h g at hU'
  have hE:1*(A⁻¹)^α=A^(-α):=by rw [one_mul,Real.inv_rpow hA.le,Real.rpow_neg hA.le]
  rw [shortInteriorDilation_maxnorm (inv_pos.mpr hA) hq,shortInteriorLpNorm_dilation (inv_pos.mpr hA) (by linarith),hE,
    Real.inv_rpow hA.le,Real.inv_rpow hA.le,←Real.rpow_neg hA.le,←Real.rpow_neg hA.le,neg_div,neg_neg,neg_div,neg_neg] at hU'
  have hAQ:0<A^(1/q):=Real.rpow_pos_of_pos hA _
  have hAP:0<A^(1/p):=Real.rpow_pos_of_pos hA _
  have hCancel:ENNReal.ofReal ((A^(1/q))⁻¹)*ENNReal.ofReal (A^(1/q))=1:=by
    rw [←ENNReal.ofReal_mul (inv_nonneg.mpr hAQ.le),inv_mul_cancel₀ hAQ.ne',ENNReal.ofReal_one]
  have H:=mul_le_mul_right hU' (ENNReal.ofReal ((A^(1/q))⁻¹))
  rw [←mul_assoc,hCancel,one_mul] at H
  have hS:(A^(1/q))⁻¹*(C*(b*K)*A^(1/p))=C*K*A^(1/p-1/q-s)*shortInteriorLog A^(-γ):=by
    unfold b
    rw [←Real.rpow_neg hA.le]
    calc
      _=C*K*(A^(1/p)*A^(-(1/q))*A^(-s))*shortInteriorLog A^(-γ):=by ring
      _=_:=by rw [←Real.rpow_add hA,←Real.rpow_add hA] <;> congr 2 <;> ring
  refine H.trans_eq ?_
  rw [←mul_assoc,←ENNReal.ofReal_mul (by positivity),←mul_assoc,←ENNReal.ofReal_mul (by positivity),mul_assoc ((A^(1/q))⁻¹),hS]

end
end R532
