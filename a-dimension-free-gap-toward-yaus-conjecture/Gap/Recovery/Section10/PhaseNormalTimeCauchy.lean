module
public import Gap.Recovery.Section10.ActualCommonM21Residence
public import Gap.Recovery.AnnulusScoreTime
@[expose] public noncomputable section
namespace YauGap.Recovery
open Set Filter MeasureTheory Geometry Heat Endpoint Selection Moving Limit Components Transport Comparison
open scoped ENNReal ContDiff NNReal Topology InnerProductSpace TensorProduct Moving
set_option maxHeartbeats 1900000 in
theorem phase_normal_time_cauchy {n:ℕ}(hn:0<n){ρ:Amb n→ℝ}{A:Amb n→End n}(pair:SmoothPair ρ A)
    {x:Amb n}(hx:‖x‖=Real.sqrt n){μ:Measure ℝ}{X:ℝ→RoundBivector n}{d q:ℝ→ℝ}
    (hX:Integrable X μ)(hd:Integrable d μ)(hq:Integrable q μ)(hd₀:∀ᵐt∂μ,0<d t)(hq₀:0≤ᵐ[μ]q)
    (hB:∀ᵐt∂μ,roundBivectorStressQuad n A x (X t)≤d t*q t):
    roundBivectorStressQuad n A x (∫t,X t∂μ)≤(∫t,d t∂μ)*(∫t,q t∂μ):=by
  let z:{x:Amb n//‖x‖=Real.sqrt n}:=⟨x,hx⟩
  obtain ⟨p,ν,_,hS⟩:=smoothPair_normal_sampling hn pair
  obtain ⟨hp,hMass,hν,hMom⟩:=hS z
  let e(a:Fin (n+2)):=sphereBivector n x (ν z a)
  let Y(a:Fin (n+2))(t:ℝ):=lineComplement (e a) (X t)
  let b(a:Fin (n+2))(t:ℝ):=p z a*‖Y a t‖^2/d t
  have hSum(t:ℝ): (∑a,p z a*‖Y a t‖^2)=roundBivectorStressQuad n A x (X t):=
    (roundBivectorStressQuad_eq_normal_sum hn hx (p z) (ν z) hν hMass hMom _).symm
  have hbi(a:Fin (n+2)):Integrable (b a) μ:=by
    have hmY:AEStronglyMeasurable (Y a) μ:=((lineComplement (e a)).integrable_comp hX).aestronglyMeasurable
    have hm:AEMeasurable (b a) μ:=((hmY.aemeasurable.norm.pow_const 2).const_mul (p z a)).div hd.aestronglyMeasurable.aemeasurable
    apply hq.mono' hm.aestronglyMeasurable
    filter_upwards [hB,hd₀] with t hbt hdt
    have h₀:0≤b a t:=div_nonneg (mul_nonneg (hp a) (sq_nonneg _)) hdt.le
    rw [Real.norm_of_nonneg h₀]
    apply (div_le_iff₀ hdt).mpr
    rw [mul_comm (q t) (d t)]
    exact (Finset.single_le_sum (f:=fun j=>p z j*‖Y j t‖^2) (fun j _=>mul_nonneg (hp j) (sq_nonneg _)) (Finset.mem_univ a)).trans ((hSum t).le.trans hbt)
  have hb₀(a:Fin (n+2)):0≤ᵐ[μ] b a:=hd₀.mono fun t ht=>div_nonneg (mul_nonneg (hp a) (sq_nonneg _)) ht.le
  have hBound(a:Fin (n+2)):p z a*‖lineComplement (e a) (∫t,X t∂μ)‖^2≤(∫t,d t∂μ)*(∫t,b a t∂μ):=by
    let V(t:ℝ):=Real.sqrt (p z a) • Y a t
    have hY:Integrable (Y a) μ:=(lineComplement (e a)).integrable_comp hX
    have hv:∀ᵐt∂μ,‖V t‖^2≤(1:ℝ)^2*d t*b a t:=by
      filter_upwards [hd₀] with t ht
      unfold V b
      rw [norm_smul,Real.norm_of_nonneg (Real.sqrt_nonneg _),mul_pow,Real.sq_sqrt (hp a),one_pow,one_mul]
      field_simp <;> rfl
    have H:=projected_score_integral_sq μ (C:=1) (by norm_num) hd (hbi a) (hd₀.mono fun _ h=>h.le) (hb₀ a) hv
    rw [one_pow,one_mul] at H
    unfold V at H
    rw [integral_smul,show (∫t,Y a t∂μ)=lineComplement (e a) (∫t,X t∂μ) from ((lineComplement (e a)).integral_comp_comm hX),
      norm_smul,Real.norm_of_nonneg (Real.sqrt_nonneg _),mul_pow,Real.sq_sqrt (hp a)] at H
    exact H
  rw [roundBivectorStressQuad_eq_normal_sum hn hx (p z) (ν z) hν hMass hMom]
  refine (Finset.sum_le_sum fun a _=>hBound a).trans ?_
  rw [←Finset.mul_sum,←integral_finsetSum _ (fun a _=>hbi a)]
  apply mul_le_mul_of_nonneg_left _ (integral_nonneg_of_ae (hd₀.mono fun _ h=>h.le))
  refine integral_mono_ae (integrable_finsetSum _ (fun a _=>hbi a)) hq ?_
  filter_upwards [hB,hd₀] with t ht hdt
  unfold b
  rw [←Finset.sum_div,hSum]
  exact (div_le_iff₀ hdt).mpr (by simpa [mul_comm] using ht)
end YauGap.Recovery
