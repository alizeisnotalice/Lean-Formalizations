module
public import Gap.Recovery.ActualPhaseLocalizedM38
public import Gap.Recovery.ActualPhaseLocalizedM40
public import Gap.Recovery.ActualPhaseLocalizedResidualBudget
@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Set Filter Geometry Moving Selection Heat Endpoint Limit Components Transport InnerProductSpace
open scoped ContDiff NNReal ENNReal Topology InnerProductSpace
set_option maxHeartbeats 3500000
open ActualPhaseP18Data

/-- Exact unmodified P29/P30 primitive difference on the same original
oscillating density, expressed in M40's annular graph. -/
theorem phaseScaledGraph_annular_eq {I:ℕ→Input}{B:ℝ}{r:CommonTestResponses I B}
    {p:∀k,RoundDensityBounds (I k).ρ}{L:NNReal}{Nmin:ℕ→ℕ}
    {j J k:ℕ}{K T α:ℝ}{c:ℕ→ℝ}{hc:∀j,0<c j}{P:RecoveryRetainedSelection I r p L Nmin j J k K T α c hc}
    {φ:ℝ→ℝ}(hφ:Measurable φ)(hφB:∀v,|φ v|≤1){b t:ℝ}(hb:0<b)(ht:0<t)(i:ℕ):
    let n:=(I k).dim
    let hn:0<n:=zero_lt_two.trans_le (I k).dim_ge
    let g:=phaseOscillating (P:=P) φ i t
    let hg:=selected_phase_oscillating_source_memLp (P:=P) hφ hφB i t
    phaseScaledGraph (P:=P) hφ hφB b i t-phaseScaledGraph (P:=P) hφ hφB (b/2) i t=
      phaseAnnularGraphMap hn (mul_pos hb ht) (r.s k) (hg.toLp ((I k).ρ*g)):=by
  intro n hn g hg
  unfold phaseScaledGraph
  rw [phaseUnscaledGraph_pos hφ hφB (mul_pos hb ht).le i,phaseUnscaledGraph_pos hφ hφB (mul_pos (half_pos hb) ht).le i]
  have hTime:(b/2)*t=b*t/2:=by ring
  -- rewrite the positive graph maps by equality of the real time and proof irrelevance
  have hCong (a d:ℝ)(ha:0≤a)(hd:0≤d)(he:a=d):
      roundPrimitiveGraphMap hn ha=roundPrimitiveGraphMap hn hd:=by subst d;rfl
  have heq:=hCong _ _ (mul_pos (half_pos hb) ht).le (half_pos (mul_pos hb ht)).le hTime
  rw [heq]
  let G₁:=roundPrimitiveGraphMap hn (mul_pos hb ht).le (hg.toLp ((I k).ρ*g))
  let G₂:=roundPrimitiveGraphMap hn (half_pos (mul_pos hb ht)).le (hg.toLp ((I k).ρ*g))
  change (r.s k)⁻¹ • G₁-(r.s k)⁻¹ • G₂=(r.s k)⁻¹ • (G₁-G₂)
  exact (smul_sub _ _ _).symm

/-- Original actual P28 annular row; constants R,M are fixed before
the oscillatory phase or majorant cutoff. The only phase-dependent
quantities are the exact charge costs and the positive residual. -/
theorem selected_phase_P28_row
    (L:NNReal)(j:ℕ)(hj:2≤j)(c:ℕ→ℝ)(hc:∀j,0<c j){K:ℝ}(hK:0<K):
    ∃ R≥1,∃ M≥0,∀ (I:ℕ→Input){B:ℝ}(r:CommonTestResponses I B)
      (p:∀k,RoundDensityBounds (I k).ρ)(Nmin:ℕ→ℕ){J k:ℕ}{T α:ℝ}
      (hJ:j≤J)(P:RecoveryRetainedSelection I r p L Nmin j J k K T α c hc)
      (IN:∀i∈P.indices,Transport.Range (P.Q i) (1/8) 16 T)
      {δ C:ℝ}{hδ:0<δ}(S:ActualPhaseP18Data P δ C hδ)(hδ₁:δ≤1)(hδR:R*δ≤1)
      {φ ψ:ℝ→ℝ}(hφ:ContDiff ℝ ∞ φ)(hψ:ContDiff ℝ ∞ ψ)(hφB:∀v,|φ v|≤1)(hψB:∀v,|ψ v|≤1)
      (hψ1:∀v∈Icc (1/2:ℝ) 3,ψ v=1){ℓ:ℝ}(hℓ:2*K≤ℓ)
      (i:ℕ)(hi:i∈P.indices){t b:ℝ}(ht:t∈Ioc 0 T)(hb:b∈Ioc 0 1)(ht₁:t≤1)
      {D E F Q₀ A₀ ε:ℝ}(hD:0≤D)(hE:0≤E)(hF:0≤F)(hQ:0≤Q₀)(hA₀:0≤A₀)(hε:0<ε),
      let n:=(I k).dim
      let hn:0<n:=zero_lt_two.trans_le (I k).dim_ge
      let V:=S.second.enlargedValue i t
      let g:=phaseOscillating (P:=P) φ i t
      let dg:=S.phaseOscillatingD φ i t
      let q:=S.localizedResidual (ψ*φ) ℓ i t
      let dq:=S.localizedResidualD (ψ*φ) ℓ i t
      normalDefect (I k).ρ (I k).A g≤D→normalDefect (I k).ρ (I k).A q≤Q₀→
      (∀Y:Amb n→Amb n,ContDiff ℝ ∞ Y→(∀x,‖x‖=Real.sqrt n→⟪Y x,x⟫_ℝ=0)→
        (roundVectorPair n (weakChargeCurrent (I k).ρ (I k).A dg) Y)^2≤E*roundFieldCost n (b*t) Y)→
      (∀Y:Amb n→Amb n,ContDiff ℝ ∞ Y→(∀x,‖x‖=Real.sqrt n→⟪Y x,x⟫_ℝ=0)→
        (roundVectorPair n (weakChargeCurrent (I k).ρ (I k).A dq) Y)^2≤Q₀*roundFieldCost n t Y)→
      ∀(hg:VolumeHOne g dg)(hq:VolumeHOne q dq),
      (∀Y:Amb n→RankThree n,ContDiff ℝ ∞ Y→TangentRankThree Y→
        (roundRankThreePair n (weakAnnulusNormalCurl hn (I k).pair (hg.1.toLp g) (hg.2.1.toLp dg)) Y)^2≤
          F*(∫x,(b*t)⁻¹*‖Y x‖^2+rankThreeGradientSq Y x∂round n))→
      (∀Y:Amb n→RankThree n,ContDiff ℝ ∞ Y→TangentRankThree Y→
        (roundRankThreePair n (weakAnnulusNormalCurl hn (I k).pair (hq.1.toLp q) (hq.2.1.toLp dq)) Y)^2≤
          Q₀*(∫x,t⁻¹*‖Y x‖^2+rankThreeGradientSq Y x∂round n))→
      (∀u∈Ioc 0 b,(r.s k)⁻¹*RoundNormal.angularI n hn (I k).ρ (I k).A (u*t)
          (V∘radial n) (V∘radial n)≤A₀)→
      let dH:=S.localizedHD (ψ*φ) ℓ i t
      let U:=phaseScaledGraph (P:=P) hφ.continuous.measurable hφB b i t-
        phaseScaledGraph (P:=P) hφ.continuous.measurable hφB (b/2) i t
      2*|∫x,⟪(I k).A x (dH x),roundH2Gradient U x⟫_ℝ∂weighted (I k).ρ|≤
       4*((r.s k)⁻¹*((D+24*E+12*F)+37*Q₀))+
       2*M*(b^(49/100:ℝ)+δ)*(∫x,V x∂weighted (I k).ρ)+162*A₀+
       ε*(phaseStressCost (I:=I) (k:=k) (S.localizedHD (ψ*φ) ℓ) i t)+
       (9/ε)*(M*((r.s k)⁻¹*Q₀)+M*Real.sqrt (R*δ)*((∫x,V x∂weighted (I k).ρ)+A₀+
          ∫x,⟪(I k).A x (S.localizedErrorD i t x),S.localizedErrorD i t x⟫_ℝ∂weighted (I k).ρ)):=by
  obtain ⟨R,hR,C₀,hC₀,h40⟩:=selected_phase_localized_M40 L j hj c hc hK
  obtain ⟨C₁,hC₁,h38⟩:=selected_phase_localized_M38 L j hj c hc hK
  let M:=C₀+C₁
  refine ⟨R,hR,M,by unfold M;positivity,?_⟩
  intro I B r p Nmin J k T α hJ P IN δ C hδ S hδ₁ hδR φ ψ hφ hψ hφB hψB hψ1 ℓ hℓ i hi t b ht hb ht₁ D E F Q₀ A₀ ε hD hE hF hQ hA₀ hε n hn V g dg q dq hDefg hDefq hDivg hDivq hg hq hCurlg hCurlq hAng dH U
  have hℓ₀:0<ℓ:=by linarith only [hK,hℓ]
  have hφψ:=hψ.mul hφ
  have hv:∀v,|(ψ*φ) v|≤1:=fun v=>by
    rw [Pi.mul_apply,abs_mul]
    exact (mul_le_mul (hψB v) (hφB v) (abs_nonneg _) (by norm_num)).trans_eq (by norm_num)
  obtain ⟨hDef,hDiv,hH,hCurl⟩:=S.localizedH_charge_sum hφ hψ hφB hψB hψ1 hK hℓ i hi ht hb hD hE hF hQ
    hDefg hDefq hDivg hDivq hg hq hCurlg hCurlq
  let H:=S.localizedH (ψ*φ) ℓ i t
  have hH₀:VolumeHOne H dH:=hH
  have hM38:=h38 I r p Nmin hJ P IN S hφψ hv hℓ₀ i hi ht hb ht₁
    (mul_nonneg (by norm_num) (add_nonneg hD hQ)) (mul_nonneg (by norm_num) (add_nonneg hE hQ))
    (mul_nonneg (by norm_num) (add_nonneg hF hQ)) hA₀ hDef hDiv hCurl hAng
  have hM40:=h40 I r p Nmin hJ P IN S hδ₁ hδR hφψ hv hℓ₀ i hi ht hb ht₁ hQ hA₀ hDivq hAng
  obtain ⟨he,_⟩:=S.localized_residual_difference hφ hψ hφB hψB hψ1 hK hℓ i hi ht
  have heq:H=ᵐ[round n] g+q:=by
    filter_upwards [he] with x hx
    change H x=g x+q x
    change q x=H x-g x at hx
    rw [hx];ring
  have hHW:MemLp dH 2 (weighted (I k).ρ):=(hH₀.2.1.smul_measure ENNReal.coe_lt_top.ne).mono_measure (p k).weighted_le
  have hρH:=physicalDensity_memLp (I k).pair.1.continuous hH₀.1
  have hρq:=physicalDensity_memLp (I k).pair.1.continuous hq.1
  have hρg:=selected_phase_oscillating_source_memLp (P:=P) hφ.continuous.measurable hφB i t
  have hVm:Measurable V:=Measurable.of_uncurry_left (S.second.enlarged_value_measurable i hi)
  have hVB:∀ᵐx∂weighted (I k).ρ,V x∈Icc (0:ℝ) 2:=Eventually.of_forall fun x=>S.localizedV_bound i hi t x
  have hS:=S.localizedH_support hφψ hℓ₀ i hi t
  have hPair:=phase_annularPair_source_change (I k).pair (p k) hn (mul_pos hb.1 ht.1) hρH hρg hρq hHW heq
    hVm hVB hS hε hM38 hM40
  have hUg:U=phaseAnnularGraphMap hn (mul_pos hb.1 ht.1) (r.s k) (hρg.toLp ((I k).ρ*g)):=
    phaseScaledGraph_annular_eq hφ.continuous.measurable hφB hb.1 ht.1 i
  rw [hUg]
  refine hPair.trans ?_
  have hM₀:C₀≤M:=le_add_of_nonneg_right hC₁
  have hM₁:C₁≤M:=le_add_of_nonneg_left hC₀
  have hMass:0≤∫x,V x∂weighted (I k).ρ:=integral_nonneg fun x=>(S.localizedV_bound i hi t x).1
  have hPow:0≤b^(49/100:ℝ)+δ:=add_nonneg (Real.rpow_nonneg hb.1.le _) hδ.le
  have hde:0≤∫x,⟪(I k).A x (S.localizedErrorD i t x),S.localizedErrorD i t x⟫_ℝ∂weighted (I k).ρ:=
    integral_nonneg_of_ae ((I k).pair.2.2.1.2.2.2.1.mono fun x hx=>hx.2.2.1 _)
  have hA:=mul_le_mul_of_nonneg_right hM₁ (mul_nonneg hPow hMass)
  have hB:=mul_le_mul_of_nonneg_right hM₀ (mul_nonneg (inv_nonneg.mpr (r.scale_pos k).le) hQ)
  have hC:=mul_le_mul_of_nonneg_right hM₀ (mul_nonneg (Real.sqrt_nonneg (R*δ)) (add_nonneg (add_nonneg hMass hA₀) hde))
  have hSum:=mul_le_mul_of_nonneg_left (add_le_add hB hC) (by positivity:0≤9/ε)
  unfold phaseStressCost
  change _≤_
  linarith only [hA,hSum]
end YauGap.Recovery
