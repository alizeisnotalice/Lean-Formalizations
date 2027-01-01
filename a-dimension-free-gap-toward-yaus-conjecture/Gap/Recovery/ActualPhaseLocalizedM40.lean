module
public import Gap.Recovery.ActualPhaseLocalizedSupportComplete
public import Gap.Recovery.ActualPhaseLocalizedHeatPrimitives
public import Gap.Recovery.ActualPhaseM40Average
public import Gap.Recovery.ActualPhaseAnnularGraph
public import Gap.Recovery.ActualPhaseM38SelfPair
@[expose] public noncomputable section
namespace YauGap.Recovery
open Set Filter MeasureTheory Geometry Heat Endpoint Selection Moving Limit Components Transport InnerProductSpace
open scoped ContDiff ENNReal NNReal Topology InnerProductSpace
set_option maxHeartbeats 4500000
open ActualPhaseP18Data

/-- Actual M40 residual-source row of P28, using exactly the true
positive V and q=Ξe and the same rδ regularized graph. The heat and
majorant constants precede all original data. -/
theorem selected_phase_localized_M40
    (L:NNReal)(j:ℕ)(hj:2≤j)(c:ℕ→ℝ)(hc:∀j,0<c j){K:ℝ}(hK:0<K):
    ∃ R≥1,∃ C₀≥0,∀ (I:ℕ→Input){B:ℝ}(r:CommonTestResponses I B)
      (p:∀k,RoundDensityBounds (I k).ρ)(Nmin:ℕ→ℕ){J k:ℕ}{T α:ℝ}
      (hJ:j≤J)(P:RecoveryRetainedSelection I r p L Nmin j J k K T α c hc)
      (IN:∀i∈P.indices,Transport.Range (P.Q i) (1/8) 16 T)
      {δ C:ℝ}{hδ:0<δ}(S:ActualPhaseP18Data P δ C hδ)(hδ₁:δ≤1)(hδR:R*δ≤1)
      {φ:ℝ→ℝ}(hφ:ContDiff ℝ ∞ φ)(hφB:∀v,|φ v|≤1){ℓ:ℝ}(hℓ:0<ℓ)
      (i:ℕ)(hi:i∈P.indices){t b:ℝ}(ht:t∈Ioc 0 T)(hb:b∈Ioc 0 1)(ht₁:t≤1)
      {N A₀:ℝ}(hN:0≤N)(hA₀:0≤A₀),
      let n:=(I k).dim
      let hn:0<n:=zero_lt_two.trans_le (I k).dim_ge
      let V:=S.second.enlargedValue i t
      let de:=S.localizedErrorD i t
      let q:=S.localizedResidual φ ℓ i t
      let dq:=S.localizedResidualD φ ℓ i t
      (∀Y:Amb n→Amb n,ContDiff ℝ ∞ Y→
       (∀x,‖x‖=Real.sqrt n→⟪Y x,x⟫_ℝ=0)→
        (roundVectorPair n (weakChargeCurrent (I k).ρ (I k).A dq) Y)^2≤N*roundFieldCost n t Y)→
      (∀u∈Ioc 0 b,(r.s k)⁻¹*RoundNormal.angularI n hn (I k).ρ (I k).A (u*t)
          (V∘radial n) (V∘radial n)≤A₀)→
      let hq:=physicalDensity_memLp (I k).pair.1.continuous (S.localized_residual_jet hφ hφB hℓ i hi ht).1
      let U:=phaseAnnularGraphMap hn (mul_pos hb.1 ht.1) (r.s k) (hq.toLp ((I k).ρ*q))
      (∫ x,V x*⟪(I k).A x (roundH2Gradient U x),roundH2Gradient U x⟫_ℝ∂weighted (I k).ρ)≤
        C₀*((r.s k)⁻¹*N)+C₀*Real.sqrt (R*δ)*((∫x,V x∂weighted (I k).ρ)+A₀+
          ∫x,⟪(I k).A x (de x),de x⟫_ℝ∂weighted (I k).ρ):=by
  obtain ⟨R₀,hR₀,hHeat⟩:=selected_phase_localized_heat_primitives L j hj c hc hK
  obtain ⟨Q₀,hQ₀,hQ⟩:=phase_localized_scalar_sqrt_uniform
  let R:=1+2*R₀+Q₀
  have hR:1≤R:=by unfold R;linarith only [hR₀,hQ₀]
  obtain ⟨C₀,hC₀,hM⟩:=actual_annulus_charge_weak_real (zero_le_one.trans hR)
  refine ⟨R,hR,C₀,hC₀,?_⟩
  intro I B r p Nmin J k T α hJ P IN δ C hδ S hδ₁ hδR φ hφ hφB ℓ hℓ i hi t b ht hb ht₁ N A₀ hN hA₀ n hn V de q dq hDual hAng hq U
  let l:=b*t
  let s:=r.s k
  have hl:0<l:=mul_pos hb.1 ht.1
  have hlt:l≤t:=mul_le_of_le_one_left ht.1.le hb.2
  have hs:0<s:=r.scale_pos k
  have hV:VolumeHOne V (S.second.enlargedGradient S.ψJets i t):=(S.second.enlarged_weak_fisher_slice S.ψJets i hi t ht).1
  have he:=S.localizedError_jet i hi ht
  have hp:=S.localized_residual_jet hφ hφB hℓ i hi ht
  have hVm:Measurable V:=Measurable.of_uncurry_left (S.second.enlarged_value_measurable i hi)
  obtain ⟨hVJ,heJ⟩:=hHeat I r p Nmin hJ P IN S i hi ht hb
  have hVJ':∀ᵐx∂round n,Endpoint.roundHeatPrimitive n l ((I k).ρ*V) x≤R*s:=by
    filter_upwards [hVJ] with x hx
    have hpow:b^(49/100:ℝ)≤1:=Real.rpow_le_one hb.1.le hb.2 (by norm_num)
    have hh:R₀*(b^(49/100:ℝ)+δ)≤R:=by
      unfold R
      nlinarith only [mul_le_mul_of_nonneg_left (add_le_add hpow hδ₁) hR₀,hQ₀]
    exact hx.trans ((mul_le_mul_of_nonneg_left hh hs.le).trans_eq (mul_comm _ _))
  have heJ':∀ᵐx∂round n,Endpoint.roundHeatPrimitive n l (fun y=>(I k).ρ y*(S.localizedError i t y)^2) x≤(R*δ)*s:=by
    filter_upwards [heJ] with x hx
    have hh:R₀≤R:=by unfold R;linarith only [hR₀,hQ₀]
    exact hx.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hh hδ.le) hs.le)
  have hpB:∀ᵐx∂round n,|q x|≤R*|S.localizedError i t x| * Real.sqrt (V x):=by
    have hQR:Q₀≤R:=by unfold R;linarith only [hR₀]
    filter_upwards [S.localized_residual_sqrt_of_uniform hQ hK hφB ℓ i hi t] with x hx
    exact hx.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hQR (abs_nonneg _)) (Real.sqrt_nonneg _))
  have hDual' (Y:Amb n→Amb n)(hY:ContDiff ℝ ∞ Y)(hTan:∀x,‖x‖=Real.sqrt n→⟪Y x,x⟫_ℝ=0):
      (roundVectorPair n (weakChargeCurrent (I k).ρ (I k).A dq) Y)^2≤
        N*(∫x,l⁻¹*‖Y x‖^2+hsSq (covD Y x)∂round n):=
    (hDual Y hY hTan).trans (mul_le_mul_of_nonneg_left (roundFieldCost_shorter hn hl hlt hY) hN)
  have hVb (x:Amb n)(_hx:‖x‖=Real.sqrt n): V x∈Icc (0:ℝ) 2:=S.localizedV_bound i hi t x
  have hRes:=hM n (I k).dim_ge (I k).pair hV he hp hVm (by norm_num:0≤(2:ℝ)) (by norm_num:0≤(1:ℝ))
    hVb (S.localizedError_bound i hi t) hl (hlt.trans ht₁) hs (mul_nonneg (zero_le_one.trans hR) hδ.le)
    hδR hN hVJ' heJ' hpB hDual'
  let f u:=RoundNormal.angularI n hn (I k).ρ (I k).A u (V∘radial n) (V∘radial n)
  have hAvg:(2/(s*l))*(∫u in l/2..l,f u)≤A₀:=phase_annular_average_le hl hs hA₀ f (fun u hu=>by
    have hu₀:0<u:=(half_pos hl).trans hu.1
    have hb':u/t∈Ioc 0 b:=⟨div_pos hu₀ ht.1,(div_le_iff₀ ht.1).mpr hu.2⟩
    have h:=hAng _ hb'
    rw [div_mul_cancel₀ _ ht.1.ne'] at h
    exact ⟨phase_positive_angular_nonneg hn (I k).pair (fun x hx=>(hVb x hx).1),h⟩)
  have heq:=phaseAnnularGraph_gradient (s:=s) hn (mul_pos hb.1 ht.1) hq
  have hRead:(∫x,V x*⟪(I k).A x (roundH2Gradient U x),roundH2Gradient U x⟫_ℝ∂weighted (I k).ρ)=
      ∫x,⟪gradS (scaledChargeAnnulus n l s (I k).ρ q) x,(I k).A x (gradS (scaledChargeAnnulus n l s (I k).ρ q) x)⟫_ℝ*V x∂weighted (I k).ρ:=by
    apply integral_congr_ae
    filter_upwards [(Measure.absolutelyContinuous_of_le_smul (p k).weighted_le).ae_le heq] with x hx
    change V x*⟪(I k).A x (roundH2Gradient U x),roundH2Gradient U x⟫_ℝ=_
    rw [hx,real_inner_comm,mul_comm]
  rw [hRead]
  refine hRes.trans ?_
  apply add_le_add le_rfl
  exact mul_le_mul_of_nonneg_left (add_le_add (add_le_add le_rfl hAvg) le_rfl) (mul_nonneg hC₀ (Real.sqrt_nonneg _))
end YauGap.Recovery
