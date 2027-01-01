module
public import Gap.Recovery.Section10.PhaseZeroExterior
@[expose] public noncomputable section
namespace YauGap.Recovery
open Set Filter MeasureTheory Geometry Heat Endpoint Selection Moving Limit Components Transport Mixed
open scoped ENNReal ContDiff NNReal Topology InnerProductSpace
open ActualPhaseP18Data
variable {I:ℕ→Input}{B:ℝ}{r:CommonTestResponses I B}
  {p:∀k,RoundDensityBounds (I k).ρ}{L:NNReal}{Nmin:ℕ→ℕ}
  {j:ℕ}{K:ℝ}{c:ℕ→ℝ}{hc:∀j,0<c j}{f:ℝ→ℝ}{T α:ℕ→ℝ}
  {Pg Pt Pv V D B₀ E:ℝ}

set_option maxHeartbeats 4000000 in
theorem actual_phase_P32_mixed_selected
    (Q:RecoverySelectedTail I r p L Nmin j K c T α hc f Pg Pt Pv V D B₀ E)
    (hZero:∀ k ℓ l,(Q.row k).O.N ℓ≤l → (Q.row k).O.up ℓ l=0∧(Q.row k).O.un ℓ l=0)
    {δ C:ℝ}{hδ:0<δ}(S:∀k,ActualPhaseP18Data (Q.row k) δ C hδ)
    {φ:ℝ→ℝ}(hφ:Measurable φ)(hφB:∀v,|φ v|≤1){h:ℝ}(hh:0≤h)
    (Y:∀k,ActualPhaseP32BaseData (Q.row k) hφ hφB h)
    {Φ ζ:ℝ→ℝ}(hΦ:ContDiff ℝ 2 Φ)(hζ:ContDiff ℝ 2 ζ)
    {Dp U:ℝ}(hDp:1≤Dp)(hU:0≤U)
    (hProf:∀v,|ActualPhaseP32BaseData.χ32 v|≤Dp∧|deriv ActualPhaseP32BaseData.χ32 v|≤Dp∧
      |Φ v|≤Dp∧|deriv Φ v|≤Dp∧|localTailCutoff ζ v|≤Dp∧|deriv (localTailCutoff ζ) v|≤Dp)
    {lo hi:ℝ}{Lip:NNReal}(hLip:LipschitzWith Lip Φ)(hLo:0<lo)(hHi:0≤hi)
    (hSupport:∀ v,Φ v≠0→lo≤v∧v≤hi)
    (hζB:∀v,|ζ v|≤1)(hζ₁:∀v≤1/4,ζ v=1)(hζ₀:∀v≥1/2,ζ v=0)
    (hBase:∀ᶠ k in atTop,
      let l:=k+Q.offset;let ν:=dyadicLogTime (Q.row k).indices (T l)
      let Z:=(Y k).base (S k)
      MemLp Z 2 ((round (I l).dim).prod ν)∧
      r.s l*(∫z,‖Z z‖^2∂(round (I l).dim).prod ν)≤U∧
      (∫z,⟪(I l).A z.1 (Z z),Z z⟫_ℝ∂(weighted (I l).ρ).prod ν)≤U)
    (hW:∀ ℓ,2≤ℓ→∃ W≥0,∀ᶠ k in atTop,
      let l:=k+Q.offset
      recoveryBracket (Q.row k).indices (Q.row k).list.weight (T l)
        (fun i t=>∫⁻x,ENNReal.ofReal (r.s l*(Y k).unweightedWedgeCost (S k) ℓ i t x)∂round (I l).dim)≤ENNReal.ofReal W):
    let l k:=k+Q.offset
    let Z k (z:PhaseProduct (I (l k)).dim):=Φ (r.a (l k) z.1/amplitudeLevel z.2.1) • (Y k).base (S k) z
    Tendsto (fun k=>
      (∫z,⟪(I (l k)).A z.1 (gradS (r.a (l k)) z.1),Z k z⟫_ℝ
        ∂(weighted (I (l k)).ρ).prod (dyadicLogTime (Q.row k).indices (T (l k))))-
      (r.s (l k)/2)*(∫z,⟪gradS (r.a (l k)) z.1,Z k z⟫_ℝ
        ∂(round (I (l k)).dim).prod (dyadicLogTime (Q.row k).indices (T (l k))))) atTop (𝓝 0):=by
  classical
  intro l Z
  let σ:=fun k:ℕ=>k+Q.offset
  have hσ:StrictMono σ:=fun _ _ h=>Nat.add_lt_add_right h _
  let I':=I∘σ
  let r':=restrictCommonResponses r hσ
  let p':=fun k=>p (σ k)
  let N':=Nmin∘σ
  let O k:=(Q.row k).O
  let R k:=(Q.row k).indices
  let T' k:=T (σ k)
  let ν k:=dyadicLogTime (R k) (T' k)
  let S₀ k:Set (PhaseProduct (I' k).dim):={z|(1/4:ℝ)<phaseProductValue (S k) z}
  let Y₀ k:=(Y k).base (S k)
  let Good(k:ℕ):Prop:=MemLp (Y₀ k) 2 ((round (I' k).dim).prod (ν k))∧
    r'.s k*(∫z,‖Y₀ k z‖^2∂(round (I' k).dim).prod (ν k))≤U∧
    (∫z,⟪(I' k).A z.1 (Y₀ k z),Y₀ k z⟫_ℝ∂(weighted (I' k).ρ).prod (ν k))≤U
  have hGood:∀ᶠ k in atTop,Good k:=hBase
  let Y' k:PhaseProduct (I' k).dim→Amb (I' k).dim:=if Good k then Y₀ k else fun _=>0
  have hGoodY k:MemLp (Y' k) 2 ((round (I' k).dim).prod (ν k))∧
      r'.s k*(∫z,‖Y' k z‖^2∂(round (I' k).dim).prod (ν k))≤U∧
      (∫z,⟪(I' k).A z.1 (Y' k z),Y' k z⟫_ℝ∂(weighted (I' k).ρ).prod (ν k))≤U:=by
    by_cases hg:Good k
    · simpa only [Y',if_pos hg] using hg
    · simp [Y',hg,hU]
  have hSupp k:∀ᵐz∂(round (I' k).dim).prod (ν k),z∉S₀ k→Y' k z=0:=by
    apply ae_of_all
    intro z hz
    by_cases hg:Good k
    · rw [show Y' k=Y₀ k by unfold Y';rw [if_pos hg]]
      exact (Y k).base_support (S k) z hz
    · simp [Y',hg]
  have hOrd k ℓ (hℓ:ℓ∈Finset.Icc 2 k):(O k).hasCoefficientBudget (N' k) ℓ:=
    (Q.row k).hCoeff ℓ (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hℓ).1,by
      have := (Finset.mem_Icc.mp hℓ).2
      omega⟩)
  have hS₀ k:MeasurableSet (S₀ k):=ActualPhaseP32BaseData.supportSet_measurable (S k)
  have hOver k:∀ᵐx∂round (I' k).dim,ν k {t|(x,t)∈S₀ k}≤ENNReal.ofReal (4*phaseExteriorOverlapBound):=
    ActualPhaseP32BaseData.supportSet_overlap (S k)
  have hOverPos:0≤4*phaseExteriorOverlapBound:=by unfold phaseExteriorOverlapBound;positivity
  let ζloc:=localTailCutoff ζ
  have hζloc:ContDiff ℝ 2 ζloc:=localTailCutoff_smooth hζ
  choose W hW₀ hWlate using hW
  let WG (ℓ:ℕ)(hℓ:2≤ℓ)(k:ℕ):Prop:=
    recoveryBracket (Q.row k).indices (Q.row k).list.weight (T' k)
      (fun i t=>∫⁻x,ENNReal.ofReal (r'.s k*(Y k).unweightedWedgeCost (S k) ℓ i t x)∂round (I' k).dim)≤ENNReal.ofReal (W ℓ hℓ)
  have hWG ℓ hℓ:∀ᶠ k in atTop,WG ℓ hℓ k:=hWlate ℓ hℓ
  have hFamExists (ℓ:ℕ)(hℓ:2≤ℓ)(k:ℕ)(hg:Good k∧WG ℓ hℓ k):
    ∃ F:DyadicExteriorFamily (I' k).dim (R k) (T' k),
      F.form=(Y k).coefficientForm (S k) ℓ Φ ζloc∧F.derivative=(Y k).coefficientDerivative (S k) ℓ Φ ζloc∧
      r'.s k*(∫z,‖F.form z‖^2∂(round (I' k).dim).prod (ν k))≤Dp^4*U∧
      r'.s k*(∫z,‖F.derivative z‖^2∂(round (I' k).dim).prod (ν k))≤4*(Dp^3)^2*(W ℓ hℓ)∧
      (∫z,⟪(I' k).A z.1 (F.form z),F.form z⟫_ℝ∂(weighted (I' k).ρ).prod (ν k))≤Dp^4*U:=
    (Y k).coefficient_exterior_family (S k) ℓ (by omega) (hZero k ℓ) hh hΦ hζloc hDp hU hU (hW₀ ℓ hℓ)
      hProf hg.1.1 hg.1.2.1 hg.1.2.2 hg.2
  choose F₀ hF₀ hFD₀ hV₀ hD₀ hA₀ using hFamExists
  let F ℓ hℓ k:=if hg:Good k∧WG ℓ hℓ k then F₀ ℓ hℓ k hg else zeroDyadicExteriorFamily (I' k).dim (R k) (T' k)
  have hForm ℓ hℓ:∀ᶠ k in atTop,∀ᵐz∂(round (I' k).dim).prod (ν k),
    (F ℓ hℓ k).form z=(ζ ((O k).coefficientTail ℓ z.2.1 z.1)*Φ ((O k).coefficientValue ℓ z.2.1 z.1)) • Y' k z:=by
    filter_upwards [hGood,hWG ℓ hℓ] with k hk hw
    rw [show F ℓ hℓ k=F₀ ℓ hℓ k ⟨hk,hw⟩ by unfold F;exact dif_pos ⟨hk,hw⟩,hF₀,
      show Y' k=Y₀ k by unfold Y';rw [if_pos hk]]
    filter_upwards [phaseCoefficientValue_eq_original (Q.row k) (by omega:0<ℓ) (hZero k ℓ) hΦ.continuous hζ] with z hz
    unfold ActualPhaseP32BaseData.coefficientForm
    rw [hz]
  have hFS ℓ hℓ k:∀ᵐz∂(round (I' k).dim).prod (ν k),z∉S₀ k→(F ℓ hℓ k).form z=0:=by
    apply ae_of_all
    intro z hz
    by_cases hg:Good k∧WG ℓ hℓ k
    · rw [show F ℓ hℓ k=F₀ ℓ hℓ k hg by unfold F;exact dif_pos hg,hF₀]
      exact ((Y k).coefficientFields_support (S k) ℓ Φ ζloc z hz).1
    · simp [F,hg,zeroDyadicExteriorFamily]
  have hDS ℓ hℓ k:∀ᵐz∂(round (I' k).dim).prod (ν k),z∉S₀ k→(F ℓ hℓ k).derivative z=0:=by
    apply ae_of_all
    intro z hz
    by_cases hg:Good k∧WG ℓ hℓ k
    · rw [show F ℓ hℓ k=F₀ ℓ hℓ k hg by unfold F;exact dif_pos hg,hFD₀]
      exact ((Y k).coefficientFields_support (S k) ℓ Φ ζloc z hz).2
    · simp [F,hg,zeroDyadicExteriorFamily]
  have hBounds ℓ hℓ:∃ Cj≥0,
    (∀ k,r'.s k*(∫z,‖(F ℓ hℓ k).form z‖^2∂(round (I' k).dim).prod (ν k))≤Cj)∧
    (∀ k,r'.s k*(∫z,‖(F ℓ hℓ k).derivative z‖^2∂(round (I' k).dim).prod (ν k))≤Cj)∧
    (∀ k,(∫z,⟪(I' k).A z.1 ((F ℓ hℓ k).form z),(F ℓ hℓ k).form z⟫_ℝ∂(weighted (I' k).ρ).prod (ν k))≤Cj):=by
    let Cj:=max (Dp^4*U) (4*(Dp^3)^2*W ℓ hℓ)
    have hCj:0≤Cj:=(mul_nonneg (pow_nonneg (zero_le_one.trans hDp) _) hU).trans (le_max_left _ _)
    refine ⟨Cj,hCj,?_,?_,?_⟩
    all_goals
      intro k
      by_cases hg:Good k∧WG ℓ hℓ k
      · rw [show F ℓ hℓ k=F₀ ℓ hℓ k hg by unfold F;exact dif_pos hg]
        first | exact (hV₀ ℓ hℓ k hg).trans (le_max_left _ _) | exact (hD₀ ℓ hℓ k hg).trans (le_max_right _ _) | exact (hA₀ ℓ hℓ k hg).trans (le_max_left _ _)
      · simp [F,hg,zeroDyadicExteriorFamily,hCj]
  have hLim:=common_coefficient_mixed_difference_eventually I' r' p' L N' O hOrd R
    (fun k i hi=>(Q.row k).hNmin i hi) T' (Q.hTL.comp (tendsto_add_atTop_nat _))
    (fun k=>(Q.hT k).2.trans (by norm_num)) S₀ hS₀ hLip hLo hHi hOverPos hSupport
    hζ.continuous.measurable hζB hζ₁ hζ₀ hOver Y' (fun k=>(hGoodY k).1) hSupp hU
    (fun k=>(hGoodY k).2.2) (fun k=>(hGoodY k).2.1) F hForm hFS hDS hBounds
  apply hLim.congr'
  filter_upwards [hGood] with k hk
  rw [show Y' k=Y₀ k by unfold Y';rw [if_pos hk]]
  rfl
end YauGap.Recovery
