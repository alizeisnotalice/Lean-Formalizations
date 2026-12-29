module
public import R532.MixedNecessityGlobalFamily

@[expose] public section
namespace R532
open MeasureTheory Set Filter
open scoped Classical ENNReal Topology
noncomputable section
set_option maxHeartbeats 4000000

theorem mixedNecessity_reciprocal_strict {p q:ℝ≥0∞}(hq:1≤q)(hqp:q<p):
    (1/p).toReal<(1/q).toReal:=by
  have hq0:q≠0:=(zero_lt_one.trans_le hq).ne'
  have hp0:p≠0:=(zero_lt_one.trans_le (hq.trans hqp.le)).ne'
  rw [one_div,one_div,ENNReal.toReal_lt_toReal (ENNReal.inv_ne_top.mpr hp0) (ENNReal.inv_ne_top.mpr hq0)]
  exact ENNReal.inv_lt_inv.mpr hqp

/-- No global weak inequality at any smoothness or logarithmic weight
when q<p. In fact the obstruction already occurs at t=0. -/
theorem actualMixed_q_lt_p_global_failure {α:ℝ}(hα:0<α)(s γ κ τ:ℝ)
    {p q:ℝ≥0∞}(hq:1≤q)(hqp:q<p):
    ¬actualMixedWeakBound α s γ κ τ p q univ:=by
  intro hWeak
  let u:=(1/p).toReal
  let v:=(1/q).toReal
  have huv:u<v:=mixedNecessity_reciprocal_strict hq hqp
  have hp:1≤p:=hq.trans hqp.le
  obtain ⟨L,B,hL,hB,hFam⟩:=mixedNecessity_global_family hα s γ κ τ hp
  obtain ⟨C,hC,hTest⟩:=actualMixedWeak_real_test hWeak
  let D:=L*(1/4:ℝ)^v
  have hD:0<D:=by unfold D;positivity
  let K:=C*B/D
  have hAll:∀m:ℕ,0<m→(m:ℝ)^(v-u)≤K:=by
    intro m hm
    have hm0:0<(m:ℝ):=by exact_mod_cast hm
    obtain ⟨f,G,hG,hGpos,hGfin,hGL,hNorm,hGood⟩:=hFam m hm
    have hMax:∀x∈G,ENNReal.ofReal L≤actualEndpointMaximal α s γ κ τ f x:=by
      intro x hx
      refine (ENNReal.ofReal_le_ofReal (hGood x hx)).trans ?_
      have hh:actualEndpointTime ((0:ℚ):ℝ)=0:=by norm_num [actualEndpointTime]
      rw [←hh]
      exact le_iSup (fun t:ℚ=>ENNReal.ofReal ‖actualEndpointMultiplier α s γ κ τ (actualEndpointTime (t:ℝ)) x f‖) 0
    have H:=hTest f G hG (subset_univ _) hGpos hGfin L hL hMax
    have hLower:((m:ℝ)/4)^v≤(volume.real G)^v:=
      Real.rpow_le_rpow (by positivity) hGL ENNReal.toReal_nonneg
    have HH: L*((m:ℝ)/4)^v≤C*(B*(m:ℝ)^u):=
      (mul_le_mul_of_nonneg_left hLower hL.le).trans (H.trans (mul_le_mul_of_nonneg_left hNorm hC.le))
    have hFact:D*(m:ℝ)^v=L*((m:ℝ)/4)^v:=by
      unfold D
      rw [show (m:ℝ)/4=(1/4:ℝ)*(m:ℝ) by ring,Real.mul_rpow (by norm_num) hm0.le]
      ring
    apply (le_div_iff₀ hD).2
    change (m:ℝ)^(v-u)*D≤C*B
    apply le_of_mul_le_mul_right _ (Real.rpow_pos_of_pos hm0 u)
    rw [mul_comm ((m:ℝ)^(v-u)) D,mul_assoc,←Real.rpow_add hm0,sub_add_cancel,hFact]
    exact HH.trans_eq (by ring)
  have hAt:Tendsto (fun m:ℕ=>(m:ℝ)^(v-u)) atTop atTop:=
    (tendsto_rpow_atTop (sub_pos.mpr huv)).comp tendsto_natCast_atTop_atTop
  obtain ⟨m,hm,hLarge⟩:=((eventually_ge_atTop (1:ℕ)).and
    (hAt.eventually (eventually_gt_atTop K))).exists
  exact (not_lt_of_ge (hAll m (by omega))) hLarge

end
end R532
