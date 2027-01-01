module
public import Gap.Recovery.Section10.ActualPhaseP32Aggregate
@[expose] public noncomputable section
namespace YauGap.Recovery
open Set Filter MeasureTheory Geometry Heat Endpoint Selection Moving Limit Components Transport
open scoped ENNReal ContDiff NNReal Topology InnerProductSpace
open ActualPhaseP18Data
variable {I:ℕ→Input}{B:ℝ}{r:CommonTestResponses I B}
  {p:∀k,RoundDensityBounds (I k).ρ}{L:NNReal}{Nmin:ℕ→ℕ}
  {j:ℕ}{K:ℝ}{c:ℕ→ℝ}{hc:∀j,0<c j}{f:ℝ→ℝ}{T α:ℕ→ℝ}
  {Pg Pt Pv V D B₀ E:ℝ}

set_option maxHeartbeats 4000000 in
theorem actual_phase_P32_tail_receiver
    (Q:RecoverySelectedTail I r p L Nmin j K c T α hc f Pg Pt Pv V D B₀ E)
    (hZero:∀k ℓ l,(Q.row k).O.N ℓ≤l→(Q.row k).O.up ℓ l=0∧(Q.row k).O.un ℓ l=0)
    {C G H:ℝ}(hC:0≤C)(hG:0≤G)(hH:0≤H)
    (S:∀δ:ℝ,∀hδ:0<δ,∀k:ℕ,ActualPhaseP18Data (Q.row k) δ C hδ)
    {φ ψ:ℝ→ℝ}(hφ:ContDiff ℝ ∞ φ)(hφB:∀v,|φ v|≤1)(hψ:ContDiff ℝ ∞ ψ)(hψB:∀v,|ψ v|≤1)
    {Dχ Dp:ℝ}(hDχ:0≤Dχ)(hDp:1≤Dp)
    (hχ:∀v,|deriv (risingCutoff (1/3) (2/3)) v|≤Dχ)
    {ζ:ℝ→ℝ}(hζ:ContDiff ℝ 2 ζ)(hζB:∀v,|ζ v|≤1)(hζ₁:∀v≤1/4,ζ v=1)(hζ₀:∀v≥1/2,ζ v=0)
    (hProf:∀v,|ActualPhaseP32BaseData.χ32 v|≤Dp∧|deriv ActualPhaseP32BaseData.χ32 v|≤Dp∧
      |deriv ψ v|≤Dp∧|deriv (deriv ψ) v|≤Dp∧|localTailCutoff ζ v|≤Dp∧|deriv (localTailCutoff ζ) v|≤Dp)
    {lo hi:ℝ}{Lip:NNReal}(hLip:LipschitzWith Lip (deriv ψ))(hLo:0<lo)(hHi:0≤hi)
    (hSupp:∀v,deriv ψ v≠0→lo≤v∧v≤hi)
    {h:ℝ}(hh:0<h)
    (hP29:∀ᶠ δ in 𝓝[Ioi (0:ℝ)] 0,∀ᶠ k in atTop,∀hδ:0<δ,
      let l:=k+Q.offset;let P:=Q.row k
      let F i t:=roundH2Gradient (phaseScaledGraph (P:=P) hφ.continuous.measurable hφB h i t)
      recoveryBracket P.indices P.list.weight (T l) (fun i t=>ENNReal.ofReal (r.s l*‖F i t‖^2))≤
        ENNReal.ofReal (G*h^(49/100:ℝ))∧
      recoveryBracket P.indices P.list.weight (T l) (fun i t=>∫⁻x,ENNReal.ofReal
        ((S δ hδ k).second.enlargedValue i t x*⟪(I l).A x (F i t x),F i t x⟫_ℝ)∂weighted (I l).ρ)≤
        ENNReal.ofReal ((G+1)*h^(49/100:ℝ)))
    (hP30:iteratedUpper (𝓝[Ioi (0:ℝ)] 0) (fun δ k=>if hδ:0<δ then
      phaseRowEnergyBracket (P:=Q.row k) hφ.continuous.measurable hφB ((S δ hδ k).second.displacementMarkerGradient ψ) h else 0)
      ≤ENNReal.ofReal (H*h^(49/200:ℝ)))
    (hP31:∀ᶠ δ in 𝓝[Ioi (0:ℝ)] 0,∀ hδ:0<δ,
      ∀ (Y:∀k,ActualPhaseP32BaseData (Q.row k) hφ.continuous.measurable hφB h),
      ∀ ℓ,2≤ℓ→∃ W≥0,∀ᶠ k in atTop,
        let l:=k+Q.offset
        recoveryBracket (Q.row k).indices (Q.row k).list.weight (T l)
          (fun i t=>∫⁻x,ENNReal.ofReal (r.s l*(Y k).unweightedWedgeCost (S δ hδ k) ℓ i t x)∂round (I l).dim)≤ENNReal.ofReal W):
    iteratedUpper (𝓝[Ioi (0:ℝ)] 0) (fun δ k=>if hδ:0<δ then
      ENNReal.ofReal |phaseP32RoundAggregate (P:=Q.row k) hφ.continuous.measurable hφB
        ((S δ hδ k).second.displacementMarkerGradient ψ) h| else 0)≤
      ENNReal.ofReal ((2*H+(G+1+9*Dχ^2*C)+(G+Dχ^2*C)/2)*h^(49/200:ℝ)):=by
  classical
  let outer:=𝓝[Ioi (0:ℝ)] 0
  let R δ k:=if hδ:0<δ then ENNReal.ofReal |phaseP32RoundAggregate (P:=Q.row k)
      hφ.continuous.measurable hφB ((S δ hδ k).second.displacementMarkerGradient ψ) h| else 0
  let F δ k:=if hδ:0<δ then phaseRowEnergyBracket (P:=Q.row k)
      hφ.continuous.measurable hφB ((S δ hδ k).second.displacementMarkerGradient ψ) h else 0
  have hp:0<h^(49/200:ℝ):=Real.rpow_pos_of_pos hh _
  let A₀:ℝ:=(G+1+9*Dχ^2*C)/2*h^(49/200:ℝ)
  let R₀:ℝ:=(G+Dχ^2*C)/2*h^(49/200:ℝ)
  let U:=9*(G+1)*h^(49/100:ℝ)
  have hU:0≤U:=by unfold U;positivity
  let Y(k:ℕ):ActualPhaseP32BaseData (Q.row k) hφ.continuous.measurable hφB h:=
    Classical.choice (exists_actual_phaseP32_base_data (P:=Q.row k) hφ.continuous.measurable hφB h)
  let M δ k:=if hδ:0<δ then ENNReal.ofReal |(Y k).mixedLeadingError (S δ hδ k) (deriv ψ)| else 0
  have hBase (δ:ℝ)(hδ:0<δ)
    (hV:∀ᶠ k in atTop,∀hδ:0<δ,
      let l:=k+Q.offset;let P:=Q.row k
      let F i t:=roundH2Gradient (phaseScaledGraph (P:=P) hφ.continuous.measurable hφB h i t)
      recoveryBracket P.indices P.list.weight (T l) (fun i t=>ENNReal.ofReal (r.s l*‖F i t‖^2))≤
        ENNReal.ofReal (G*h^(49/100:ℝ))∧
      recoveryBracket P.indices P.list.weight (T l) (fun i t=>∫⁻x,ENNReal.ofReal
        ((S δ hδ k).second.enlargedValue i t x*⟪(I l).A x (F i t x),F i t x⟫_ℝ)∂weighted (I l).ρ)≤
        ENNReal.ofReal ((G+1)*h^(49/100:ℝ))):
    ∀ᶠ k in atTop,let l:=k+Q.offset;let ν:=dyadicLogTime (Q.row k).indices (T l)
      let Z:=(Y k).base (S δ hδ k)
      MemLp Z 2 ((round (I l).dim).prod ν)∧
      r.s l*(∫z,‖Z z‖^2∂(round (I l).dim).prod ν)≤U∧
      (∫z,⟪(I l).A z.1 (Z z),Z z⟫_ℝ∂(weighted (I l).ρ).prod ν)≤U:=by
    filter_upwards [hV] with k hk
    intro l ν Z
    have hpow:0≤h^(49/100:ℝ):=Real.rpow_nonneg hh.le _
    obtain ⟨hl,hvol⟩:=(Y k).volume_budget (S δ hδ k) hh.le (mul_nonneg hG hpow) (hk hδ).1
    have hstress:=(Y k).stress_budget (S δ hδ k) hh.le (mul_nonneg (by linarith) hpow) (hk hδ).2
    exact ⟨hl,hvol.trans (by unfold U; nlinarith only [hpow,hG,mul_nonneg hG hpow]),hstress.trans_eq (by unfold U; ring)⟩
  have hM:iteratedUpper outer M=0:=by
    apply le_antisymm _ bot_le
    unfold iteratedUpper
    refine (limsup_le_limsup ?_).trans_eq (limsup_const _)
    filter_upwards [self_mem_nhdsWithin,hP29,hP31] with δ hδ h29 h31
    have hδ':0<δ:=hδ
    have hLim:=actual_phase_P32_mixed_selected Q hZero (S δ hδ') hφ.continuous.measurable hφB hh.le Y
      ((contDiff_infty_iff_deriv.mp hψ).2.of_le (by simp)) hζ hDp hU hProf hLip hLo hHi hSupp
      hζB hζ₁ hζ₀ (hBase δ hδ' h29) (h31 hδ' Y)
    have hLim':Tendsto (fun k=>(Y k).mixedLeadingError (S δ hδ' k) (deriv ψ)) atTop (𝓝 0):=hLim
    have hLim'' := ENNReal.continuous_ofReal.continuousAt.tendsto |>.comp hLim'.abs
    have hL:Tendsto (M δ) atTop (𝓝 0):=by
      simpa only [M,dif_pos hδ',abs_zero,ENNReal.ofReal_zero,Function.comp_def] using hLim''
    exact hL.limsup_eq.le
  have hA : 0≤A₀:=by unfold A₀; positivity
  have hR : 0≤R₀:=by unfold R₀; positivity
  have hPoint:∀ᶠ δ in outer,∀ᶠ k in atTop,
      R δ k≤F δ k+F δ k+ENNReal.ofReal (2*A₀+R₀)+(M δ k+M δ k):=by
    filter_upwards [self_mem_nhdsWithin,hP29] with δ hδ h29
    have hδ':0<δ:=hδ
    filter_upwards [h29,hBase δ hδ' h29] with k hk hb
    have hChi:=phaseP32_chi_pair_bound (S δ hδ' k) hφ hφB hψ hψB hh hG hDχ hC hχ (hk hδ').1 (hk hδ').2
    have hAgg:=phaseP32_aggregate_bound (S δ hδ' k) hφ hφB hψ (zero_le_one.trans hDp) (fun v=>(hProf v).2.2.1)
      hh.le (Y k) hb.1 ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top hChi.1 hChi.2
    unfold R F M
    simp only [dif_pos hδ']
    refine hAgg.trans_eq ?_
    change 2 * _ + 2 * ENNReal.ofReal A₀ + ENNReal.ofReal R₀ +
      2 * _ = _ + _ + ENNReal.ofReal (2*A₀+R₀) + (_+_)
    rw [two_mul, two_mul, two_mul]
    rw [show ENNReal.ofReal (2*A₀+R₀)=ENNReal.ofReal A₀+ENNReal.ofReal A₀+ENNReal.ofReal R₀ by
      rw [two_mul,ENNReal.ofReal_add (add_nonneg hA hA) hR,ENNReal.ofReal_add hA hA]]
    ac_rfl
  have hConst:iteratedUpper outer (fun (_:ℝ) (_:ℕ)=>ENNReal.ofReal (2*A₀+R₀))=ENNReal.ofReal (2*A₀+R₀):=by
    simp only [iteratedUpper,limsup_const]
  have hFin:iteratedUpper outer R≤ENNReal.ofReal (H*h^(49/200:ℝ))+ENNReal.ofReal (H*h^(49/200:ℝ))+
      ENNReal.ofReal (2*A₀+R₀)+(0+0):=
    (iteratedUpper_mono hPoint).trans ((iteratedUpper_add_le _ _ _).trans
      (add_le_add ((iteratedUpper_add_le _ _ _).trans (add_le_add
        ((iteratedUpper_add_le _ _ _).trans (add_le_add hP30 hP30)) hConst.le))
        ((iteratedUpper_add_le _ _ _).trans (add_le_add hM.le hM.le))))
  refine hFin.trans_eq ?_
  rw [add_zero,add_zero,← ENNReal.ofReal_add (mul_nonneg hH hp.le) (mul_nonneg hH hp.le),
    ← ENNReal.ofReal_add (add_nonneg (mul_nonneg hH hp.le) (mul_nonneg hH hp.le))
      (add_nonneg (mul_nonneg (by norm_num) hA) hR)]
  congr 1
  unfold A₀ R₀
  ring
end YauGap.Recovery
