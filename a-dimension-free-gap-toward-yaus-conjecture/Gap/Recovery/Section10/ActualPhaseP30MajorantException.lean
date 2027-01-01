module
public import Gap.Recovery.Section10.ActualPhaseP29Complete
public import Gap.Endpoint.GradientClippingLoss

@[expose] public noncomputable section
namespace YauGap.Recovery
open Set Filter MeasureTheory Geometry Heat Endpoint Selection Moving Limit Components Transport
open scoped ENNReal ContDiff NNReal Topology InnerProductSpace

set_option maxHeartbeats 1300000 in
/-- Actual C6 small-gradient exceptional region at threshold 4*majorant/ell.
One global set covers every retained row, so summing the P18 time overlap
does not multiply the smallness by the number of row indices. -/
theorem selected_phase_P30_majorant_exception (I:ℕ→Input){B:ℝ}(r:CommonTestResponses I B)
    (p:∀k,RoundDensityBounds (I k).ρ):
    ∃ C≥0,∀ ℓ>0,∀ ε>0,∀ᶠ k in atTop,
      let n:=(I k).dim;let τ:=weighted (I k).ρ;let s:=r.s k
      let M:=weightedH2Value (p k) (recoverySelectedMajorant I r p k)
      ∃ U:Set (Amb n),MeasurableSet U∧
        (∀ᵐ x∂τ, x∉U→|M x|≤(ℓ/4)*|r.a k x|)∧
        responseGradientLaw (I k).ρ (I k).A s (r.a k) U≤ENNReal.ofReal (C/ℓ+ε):=by
  obtain ⟨A,hA,hMaj⟩:=selected_clipping_majorant I r p
  obtain ⟨D,hD,e,he,hE,hClip⟩:=selected_smooth_gradient_clipping I r
  let C:=4*D*A
  have hC:0≤C:=by unfold C;positivity
  refine ⟨C,hC,?_⟩
  intro ℓ hℓ ε hε
  have hNear:∀ᶠ k in atTop,e k*(1+A/(ℓ/4))≤ε:=by
    have he' := hE.mul_const (1+A/(ℓ/4))
    have he'' : Tendsto (fun k=>e k*(1+A/(ℓ/4))) atTop (𝓝 0):=by
      simpa only [zero_mul] using he'
    exact (he''.eventually_lt_const hε).mono fun _ hx=>hx.le
  filter_upwards [hMaj,hClip,hNear] with k hk hc₀ hε₀
  intro n τ s M
  have hn:0<n:=zero_lt_two.trans_le (I k).dim_ge
  let pair:=(I k).pair
  let m:=recoverySelectedMajorant I r p k
  have hnorm:graphClipNorm (p k) pair s m≤A:=hk.1
  let idx:Finset Unit:={()}
  let u:Unit→RoundDomain n:=fun _=>m
  have hη:0<ℓ/4:=by positivity
  obtain ⟨U,hU,hUoutside,hUcost⟩:=graphList_gradient_exception hn (p k) pair (r.scale_pos k).le hD (he k) hη
    (r.smooth k).2.1 idx u hc₀
  refine ⟨U,hU,?_,?_⟩
  · filter_upwards [hUoutside] with x hx hNot
    exact hx hNot () (by simp [idx])
  · have hNorm:Real.sqrt (∑ i∈idx,(graphClipNorm (p k) pair s (u i))^2)/(ℓ/4)≤A/(ℓ/4):=by
      simp only [idx,u,Finset.sum_singleton,Real.sqrt_sq_eq_abs]
      rw [abs_of_nonneg (show 0≤graphClipNorm (p k) pair s m from Real.sqrt_nonneg _)]
      exact div_le_div_of_nonneg_right hnorm hη.le
    refine hUcost.trans (ENNReal.ofReal_le_ofReal ?_)
    have h₁:=mul_le_mul_of_nonneg_left hNorm hD
    have h₂:=mul_le_mul_of_nonneg_left (add_le_add_right hNorm 1) (he k)
    have H:=add_le_add h₁ h₂
    refine H.trans ?_
    have hEq:D*(A/(ℓ/4))=C/ℓ:=by unfold C;ring
    rw [hEq]
    exact add_le_add le_rfl hε₀
end YauGap.Recovery
