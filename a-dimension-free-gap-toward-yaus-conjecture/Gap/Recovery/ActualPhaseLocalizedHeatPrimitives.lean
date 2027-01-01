module
public import Gap.Recovery.ActualPhaseLocalizedResidualSupport
public import Gap.Endpoint.PositivePrimitiveReal
@[expose] public noncomputable section
namespace YauGap.Recovery
open Set Filter MeasureTheory Geometry Heat Endpoint Selection Moving Limit Components Transport
open scoped ContDiff ENNReal NNReal Topology InnerProductSpace
set_option maxHeartbeats 2500000
open ActualPhaseP18Data

/-- True P19 positive and residual real heat primitive readouts at
every fraction b≤1, uniformly in the regularizer and original input. -/
theorem selected_phase_localized_heat_primitives
    (L:NNReal)(j:ℕ)(hj:2≤j)(c:ℕ→ℝ)(hc:∀j,0<c j){K:ℝ}(hK:0<K):
    ∃ R≥0,∀ (I:ℕ→Input){B:ℝ}(r:CommonTestResponses I B)
      (p:∀k,RoundDensityBounds (I k).ρ)(Nmin:ℕ→ℕ){J k:ℕ}{T α:ℝ}
      (hJ:j≤J)(P:RecoveryRetainedSelection I r p L Nmin j J k K T α c hc)
      (IN:∀i∈P.indices,Transport.Range (P.Q i) (1/8) 16 T)
      {δ C:ℝ}{hδ:0<δ}(S:ActualPhaseP18Data P δ C hδ)
      (i:ℕ)(hi:i∈P.indices){t b:ℝ}(ht:t∈Ioc 0 T)(hb:b∈Ioc 0 1),
      let n:=(I k).dim
      let V:=S.second.enlargedValue i t
      let e:=S.localizedError i t
      (∀ᵐx∂round n,Endpoint.roundHeatPrimitive n (b*t) ((I k).ρ*V) x≤r.s k*(R*(b^(49/100:ℝ)+δ))) ∧
      (∀ᵐx∂round n,Endpoint.roundHeatPrimitive n (b*t) (fun y=>(I k).ρ y*e y^2) x≤R*δ*r.s k):=by
  obtain ⟨H,hH,hHeat⟩:=selected_retained_marker_heat_jets L j hj c hc hK
  obtain ⟨H₀,hH₀,hRes⟩:=selected_actual_residual_multiplier L j hj c hc hK
  let R:=H+H₀
  have hR:0≤R:=by unfold R;positivity
  refine ⟨R,hR,?_⟩
  intro I B r p Nmin J k T α hJ P IN δ C hδ S i hi t b ht hb n V e
  have hn:0<n:=zero_lt_two.trans_le (I k).dim_ge
  let ρ:=(I k).ρ
  let W:=S.second.W i t
  have hW:W=ᵐ[weighted ρ] P.sec10w i t:=by
    change W=ᵐ[weighted ρ] (fun x=>activationWeight K (P.ctx i t x))
    exact (S.second.fields i hi).2.2.2.2.2.2.1 t
  obtain ⟨A,hA,hI,hF,hCost⟩:=hHeat I r p Nmin hJ P IN i hi ht W hW hδ
  obtain ⟨_,_,_,hRHeat,_⟩:=hRes I r p Nmin hJ P IN S i hi ht
  have hFrep:(roundH2Value (S.second.domain i t):Amb n→ℝ)=ᵐ[round n] (fun x=>S.second.F i (t,x)):=((S.second.fields i hi).2.2.2.2.2.2.2 t).1
  have hb₀:0<b*t:=mul_pos hb.1 ht.1
  have hbt:b*t≤t:=mul_le_of_le_one_left ht.1.le hb.2
  have hNorm:∀ᵐ y∂round n,ρ y*V y≥0:=(round_support n).mono fun y hy=>
    mul_nonneg ((I k).pair.2.2.2 y hy).1.le (add_nonneg (activationEnlargement_between K _).1 (sq_nonneg _))
  have hNormE:∀ᵐy∂round n,0≤ρ y*e y^2:=(round_support n).mono fun y hy=>
    mul_nonneg ((I k).pair.2.2.2 y hy).1.le (sq_nonneg _)
  refine ⟨?_,?_⟩
  · filter_upwards [round_support n] with x hx
    have hV:(fun y=>ρ y*V y)=ᵐ[round n] (r.s k) • (fun y=>ρ y*(P.sec10Psi i t y+(roundH2Value (S.second.domain i t) y)^2)/r.s k):=by
      filter_upwards [hFrep] with y hy
      change ρ y*(P.sec10Psi i t y+(S.second.F i (t,y))^2)=
        r.s k*(ρ y*(P.sec10Psi i t y+(roundH2Value (S.second.domain i t) y)^2)/r.s k)
      rw [hy]
      field_simp [(r.scale_pos k).ne']
    have hR₀:0≤R*(b^(49/100:ℝ)+δ):=mul_nonneg hR (add_nonneg (Real.rpow_nonneg hb.1.le _) hδ.le)
    apply real_primitive_le_of_positive_heat hn hNorm hb₀ (mul_nonneg (r.scale_pos k).le hR₀) hx
    rw [positiveHeatPrimitive_ae_eq hV,positiveHeatPrimitive_smul n (r.scale_pos k).le,ENNReal.ofReal_mul (r.scale_pos k).le]
    have hB:0≤b^(49/100:ℝ)+δ:=add_nonneg (Real.rpow_nonneg hb.1.le _) hδ.le
    apply mul_le_mul' le_rfl
    exact ((hCost x hx).2.2.2.2.2 b hb).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right hH₀) hB))
  · filter_upwards [round_support n,hRHeat] with x hx hp
    apply real_primitive_le_of_positive_heat hn hNormE hb₀ (mul_nonneg (mul_nonneg hR hδ.le) (r.scale_pos k).le) hx
    have hm:positiveHeatPrimitive n (b*t) (fun y=>ρ y*e y^2) x≤positiveHeatPrimitive n t (fun y=>ρ y*e y^2) x:=by
      unfold positiveHeatPrimitive
      exact lintegral_mono' (Measure.restrict_mono (Ioc_subset_Ioc_right hbt) le_rfl) le_rfl
    exact hm.trans (hp.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hH) hδ.le) (r.scale_pos k).le)))
end YauGap.Recovery
