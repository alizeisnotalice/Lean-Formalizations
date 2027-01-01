module
public import Gap.Recovery.ActualPhaseLocalizedChargeSum
public import Gap.Recovery.ActualPhaseLocalizedSupportComplete
public import Gap.Recovery.ActualPhaseAnnularPair
public import Gap.Recovery.ActualPhaseLocalizedHeatPrimitives
@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Set Filter Geometry Moving Selection Heat Endpoint Limit Components Transport InnerProductSpace
open scoped ContDiff NNReal ENNReal Topology InnerProductSpace
set_option maxHeartbeats 3300000
open ActualPhaseP18Data

/-- Actual M38 on one localized source, with both heat endpoints using
the same positive marker and the same three charge bounds. -/
theorem selected_phase_localized_M38
    (L:NNReal)(j:ℕ)(hj:2≤j)(c:ℕ→ℝ)(hc:∀j,0<c j){K:ℝ}(hK:0<K):
    ∃ R≥0,∀ (I:ℕ→Input){B:ℝ}(r:CommonTestResponses I B)
      (p:∀k,RoundDensityBounds (I k).ρ)(Nmin:ℕ→ℕ){J k:ℕ}{T α:ℝ}
      (hJ:j≤J)(P:RecoveryRetainedSelection I r p L Nmin j J k K T α c hc)
      (IN:∀i∈P.indices,Transport.Range (P.Q i) (1/8) 16 T)
      {δ C:ℝ}{hδ:0<δ}(S:ActualPhaseP18Data P δ C hδ)
      {φ:ℝ→ℝ}(hφ:ContDiff ℝ ∞ φ)(hφB:∀v,|φ v|≤1){ℓ:ℝ}(hℓ:0<ℓ)
      (i:ℕ)(hi:i∈P.indices){t b:ℝ}(ht:t∈Ioc 0 T)(hb:b∈Ioc 0 1)(ht₁:t≤1)
      {D E F A₀:ℝ}(hD:0≤D)(hE:0≤E)(hF:0≤F)(hA₀:0≤A₀),
      let n:=(I k).dim
      let hn:0<n:=zero_lt_two.trans_le (I k).dim_ge
      let V:=S.second.enlargedValue i t
      let H:=S.localizedH φ ℓ i t
      let dH:=S.localizedHD φ ℓ i t
      let hH:=S.localizedH_jet hφ hℓ i hi t
      normalDefect (I k).ρ (I k).A H≤D→
      (∀Y:Amb n→Amb n,ContDiff ℝ ∞ Y→
       (∀x,‖x‖=Real.sqrt n→⟪Y x,x⟫_ℝ=0)→
        (roundVectorPair n (weakChargeCurrent (I k).ρ (I k).A dH) Y)^2≤E*roundFieldCost n (b*t) Y)→
      (∀Y:Amb n→RankThree n,ContDiff ℝ ∞ Y→TangentRankThree Y→
        (roundRankThreePair n (weakAnnulusNormalCurl hn (I k).pair (hH.1.toLp H) (hH.2.1.toLp dH)) Y)^2≤
          F*(∫x,(b*t)⁻¹*‖Y x‖^2+rankThreeGradientSq Y x∂round n))→
      (∀u∈Ioc 0 b,(r.s k)⁻¹*RoundNormal.angularI n hn (I k).ρ (I k).A (u*t)
          (V∘radial n) (V∘radial n)≤A₀)→
      let hρH:=physicalDensity_memLp (I k).pair.1.continuous hH.1
      let U:=phaseAnnularGraphMap hn (mul_pos hb.1 ht.1) (r.s k) (hρH.toLp ((I k).ρ*H))
      2*|∫x,⟪(I k).A x (dH x),roundH2Gradient U x⟫_ℝ∂weighted (I k).ρ|≤
        2*((r.s k)⁻¹*(D+24*E+12*F)+R*(b^(49/100:ℝ)+δ)*(∫x,V x∂weighted (I k).ρ)+81*A₀):=by
  obtain ⟨R₀,hR₀,hHeat⟩:=selected_phase_localized_heat_primitives L j hj c hc hK
  let A:=1+180/(1-Real.exp (-1))
  have hA:0≤A:=by unfold A;have h:=Real.exp_lt_one_iff.mpr (by norm_num:(-1:ℝ)<0);positivity
  let R:=A*81*R₀
  refine ⟨R,by unfold R;positivity,?_⟩
  intro I B r p Nmin J k T α hJ P IN δ C hδ S φ hφ hφB ℓ hℓ i hi t b ht hb ht₁ D E F A₀ hD hE hF hA₀ n hn V H dH hH hDef hDiv hCurl hAng hρH U
  let s:=r.s k
  have hs:0<s:=r.scale_pos k
  have hVm:Measurable V:=Measurable.of_uncurry_left (S.second.enlarged_value_measurable i hi)
  have hHm:Measurable H:=Measurable.of_uncurry_left (S.localizedH_measurable hφ.continuous.measurable ℓ i hi)
  have hVB (x:Amb n)(_hx:‖x‖=Real.sqrt n):V x∈Icc (0:ℝ) 2:=S.localizedV_bound i hi t x
  have hHB (x:Amb n)(_hx:‖x‖=Real.sqrt n):|H x|≤9*V x:=
    (S.localizedH_value_bound hφB (ℓ:=ℓ) i hi t x).trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left (activationEnlargement_between K (P.ctx i t x)).1) (by norm_num))
  have hVm₀:0≤∫x,V x∂weighted (I k).ρ:=integral_nonneg fun x=>(S.localizedV_bound i hi t x).1
  let D₁:=s⁻¹*(D+24*E+12*F)+R*(b^(49/100:ℝ)+δ)*(∫x,V x∂weighted (I k).ρ)+81*A₀
  have hSingle {z:ℝ}(hz:z∈Ioc 0 (b*t)):
      2*|∫x,⟪(I k).A x (dH x),roundH2Gradient
        (s⁻¹ • roundPrimitiveGraphMap hn hz.1.le (hρH.toLp ((I k).ρ*H))) x⟫_ℝ∂weighted (I k).ρ|≤D₁:=by
    let a:=z/t
    have ha:a∈Ioc 0 b:=⟨div_pos hz.1 ht.1,(div_le_iff₀ ht.1).mpr hz.2⟩
    have haz:a*t=z:=div_mul_cancel₀ _ ht.1.ne'
    have ha₁:a∈Ioc 0 1:=⟨ha.1,ha.2.trans hb.2⟩
    have haT:0<z:=hz.1
    have haB:z≤b*t:=hz.2
    have hbT:b*t≤t:=mul_le_of_le_one_left ht.1.le hb.2
    have hDiv' (Y:Amb n→Amb n)(hY:ContDiff ℝ ∞ Y)(hTan:∀x,‖x‖=Real.sqrt n→⟪Y x,x⟫_ℝ=0):
      (roundVectorPair n (weakChargeCurrent (I k).ρ (I k).A dH) Y)^2≤E*roundFieldCost n z Y:=
      (hDiv Y hY hTan).trans (mul_le_mul_of_nonneg_left (roundFieldCost_shorter hn haT haB hY) hE)
    have hCurl' (Y:Amb n→RankThree n)(hY:ContDiff ℝ ∞ Y)(hTan:TangentRankThree Y):
      (roundRankThreePair n (weakAnnulusNormalCurl hn (I k).pair (hH.1.toLp H) (hH.2.1.toLp dH)) Y)^2≤
        F*(∫x,z⁻¹*‖Y x‖^2+rankThreeGradientSq Y x∂round n):=
      (hCurl Y hY hTan).trans (mul_le_mul_of_nonneg_left (rankThreeCost_shorter hn haT haB hY) hF)
    have hVJ:∀ᵐx∂round n,Endpoint.roundHeatPrimitive n z ((I k).ρ*V) x≤s*(R₀*(a^(49/100:ℝ)+δ)):=
      by
      have h:= (hHeat I r p Nmin hJ P IN S i hi ht ha₁).1
      rw [haz] at h
      exact h
    have hQ:0≤R₀*(a^(49/100:ℝ)+δ):=mul_nonneg hR₀ (add_nonneg (Real.rpow_nonneg ha.1.le _) hδ.le)
    have h0:=phase_singleTime_self_pair (I k).dim_ge (I k).pair hH hHm hVm haT ((haB.trans hbT).trans ht₁) hs hQ hE hF hVB hHB hVJ hDiv' hCurl'
    refine h0.trans ?_
    unfold D₁ R A
    have hPow:a^(49/100:ℝ)≤b^(49/100:ℝ):=Real.rpow_le_rpow ha.1.le ha.2 (by norm_num)
    have h1:s⁻¹*(normalDefect (I k).ρ (I k).A H+24*E+12*F)≤s⁻¹*(D+24*E+12*F):=
      mul_le_mul_of_nonneg_left (add_le_add (add_le_add hDef le_rfl) le_rfl) (inv_nonneg.mpr hs.le)
    have h2:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add hPow (le_refl δ)) (by positivity:A*81*R₀≥0)) hVm₀
    have hang:=hAng a ha
    rw [haz] at hang
    have h3:=mul_le_mul_of_nonneg_left hang (by norm_num:0≤(81:ℝ))
    change s⁻¹*(normalDefect (I k).ρ (I k).A H+24*E+12*F)+A*81*(R₀*(a^(49/100:ℝ)+δ))*(∫x,V x∂weighted (I k).ρ)+
      81*s⁻¹*RoundNormal.angularI n hn (I k).ρ (I k).A z (V∘radial n) (V∘radial n)≤
      s⁻¹*(D+24*E+12*F)+A*81*R₀*(b^(49/100:ℝ)+δ)*(∫x,V x∂weighted (I k).ρ)+81*A₀
    linarith only [h1,h2,h3]
  have hbt:=mul_pos hb.1 ht.1
  have hhalf:(b*t/2)∈Ioc 0 (b*t):=⟨half_pos hbt,by linarith only [hbt]⟩
  have h1:=hSingle (show b*t∈Ioc 0 (b*t) from ⟨hbt,le_rfl⟩)
  have h2:=hSingle hhalf
  have hd:MemLp dH 2 (weighted (I k).ρ):=(hH.2.1.smul_measure ENNReal.coe_lt_top.ne).mono_measure (p k).weighted_le
  exact (phase_graph_twoTime_self_pair (I k).pair (p k) hn (mul_pos hb.1 ht.1) hρH hd h1 h2).trans_eq (by ring)
end YauGap.Recovery
