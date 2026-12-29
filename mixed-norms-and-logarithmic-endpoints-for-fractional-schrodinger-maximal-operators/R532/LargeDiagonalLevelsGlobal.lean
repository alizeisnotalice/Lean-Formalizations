module
public import R532.ActualDiagonalLevelsMass
public import R532.LargeDiagonalLevelsSum
public import R532.LargeDiagonalBumpSum
@[expose] public section
namespace R532
open MeasureTheory Set Filter Function Finset
open scoped Classical ENNReal NNReal Topology BigOperators ContDiff
noncomputable section
set_option maxHeartbeats 3000000

theorem largeDiagonal_levels_global {α p r:ℝ}(hα:0<α)(hα1:α<1)(hp:3<p)(hpr:p.HolderConjugate r)
    (hBroad:FullAnnularBroadLaw)(χ:ℝ→ℂ)(hχ:ContDiff ℝ ∞ χ)(hs:tsupport χ⊆{ξ:ℝ|1/2≤|ξ|∧|ξ|≤2}):
    ∃D≥0,∀(I:Finset ℤ)(E:ℤ→Set ℝ)(hE:∀i,MeasurableSet (E i))(hEV:∀i,volume (E i)≠⊤),
      ((I:Set ℤ).PairwiseDisjoint E)→
      ∀(T:ℝ→ℝ)(hT:Measurable T),(∀x,|T x|≤1)→∀(B:ℝ)(hB:0≤B)(hχB:∀ξ,‖χ ξ‖≤B)
      (K n:ℕ)(h:ℤ→ℝ→ℂ)(hh:∀i,Measurable (h i))(hV:∀i x,‖h i x‖≤1),
      let U:=fun i (ji:(Σ _j:ℕ,ℤ))=>diagonalPhysicalCellAdjoint α (largeDiagonalEffectiveP p) (E i) (hE i) (hEV i) T hT χ hχ.continuous.measurable hs B hB hχB K ji.1 ji.2 (h i) (hh i) (hV i)
      let V:=fun ji=>∑i∈I,(2^(i:ℝ):ℝ)•U i ji
      let W:=fun j=>∑k∈diagonalDyadicIndices K (diagonalSpatialDepth α j),V ⟨j,k⟩
      (∀j,eLpNorm' (W j:ℝ→ℂ) r volume≠⊤)∧
      ∑j∈Finset.range n,(eLpNorm' (W j:ℝ→ℂ) r volume).toReal^r≤
        D*∑i∈I,(2^(i:ℝ):ℝ)^r*volume.real (E i):=by
  have hr:=hpr.symm.lt
  have hr0:=hpr.symm.pos
  obtain ⟨L,hL,D₁,hD₁,hFar⟩:=diagonalFarSum_norm (p:=largeDiagonalEffectiveP p) hα hα1 (largeDiagonalEffectiveP_pos hp) hr χ hχ hs
  obtain ⟨D₀,hD₀,hCell⟩:=largeDiagonal_levels_sum hα hα1 hp hpr hL hBroad χ hχ hs
  obtain ⟨D₂,hD₂,hNear⟩:=diagonalNear_norm (zero_le_one.trans hL) hr.le
  let ρ:ℝ:=2^(-α*r)
  have hρ:0<ρ:=by dsimp[ρ];positivity
  have hρ1:ρ<1:=Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by nlinarith only[mul_pos hα hr0])
  let D:=2^r*(D₂*D₀+D₁^r*(1-ρ)⁻¹)
  have hD:0≤D:=by dsimp[D];exact mul_nonneg (by positivity) (add_nonneg (mul_nonneg hD₂ hD₀)
    (mul_nonneg (Real.rpow_nonneg hD₁ _) (inv_nonneg.mpr (sub_nonneg.mpr hρ1.le))))
  refine ⟨D,hD,?_⟩
  intro I E hE hEV hDisj T hT hTb B hB hχB K n h hh hV
  dsimp only
  let U:=fun i (ji:(Σ _j:ℕ,ℤ))=>diagonalPhysicalCellAdjoint α (largeDiagonalEffectiveP p) (E i) (hE i) (hEV i) T hT χ hχ.continuous.measurable hs B hB hχB K ji.1 ji.2 (h i) (hh i) (hV i)
  let V:=fun ji=>∑i∈I,(2^(i:ℝ):ℝ)•U i ji
  let Ub:=fun i (ji:(Σ _j:ℕ,ℤ))=>largeDiagonalBumpedCell α p L (E i) (hE i) (hEV i) T hT χ hχ.continuous.measurable hs B hB hχB K ji (h i) (hh i) (hV i)
  let Vb:=fun ji=>∑i∈I,(2^(i:ℝ):ℝ)•Ub i ji
  let W:=fun j=>∑k∈diagonalDyadicIndices K (diagonalSpatialDepth α j),V ⟨j,k⟩
  let g:=diagonalLevelFunction I E h
  let M:=∑i∈I,(2^(i:ℝ):ℝ)^r*volume.real (E i)
  have hM:0≤M:=Finset.sum_nonneg fun _ _=>by positivity
  have hg:Measurable g:=diagonalLevelFunction_measurable I E hE h hh
  have hgm:eLpNorm' g r volume^r≤ENNReal.ofReal M:=diagonalLevelFunction_mass hr0 I E hE hEV hDisj h hV
  obtain ⟨hFin,hS⟩:=hCell I E hE hEV T hT hTb B hB hχB K n h hh hV
  have hVbound:∀j,(eLpNorm' (W j:ℝ→ℂ) r volume≠⊤)∧
      (eLpNorm' (W j:ℝ→ℂ) r volume).toReal^r≤
      2^r*(D₂*∑k∈diagonalDyadicIndices K (diagonalSpatialDepth α j),(eLpNorm' (Vb ⟨j,k⟩:ℝ→ℂ) r volume).toReal^r
        +D₁^r*ρ^j*M):=by
    intro j
    let m:=diagonalSpatialDepth α j
    let N:ℝ:=2^j
    let l:=((2:ℝ)^m)⁻¹
    have hN:0<N:=by dsimp[N];positivity
    have hl:0<l:=by positivity
    let F:=fun k:ℤ=>(V ⟨j,k⟩:ℝ→ℂ)
    let P:=diagonalDyadicIndices K m
    let Fb:=fun k:ℤ=>(Vb ⟨j,k⟩:ℝ→ℂ)
    let near:=diagonalNearSum L l P Fb
    let far:=diagonalFarSum L l P F
    have hF:∀k,F k=ᵐ[volume]fun y=>(N^(-α/(2*largeDiagonalEffectiveP p)):ℝ)•∫x in diagonalDyadicCell K m k,diagonalAdjointKernel α N T χ x y*g x:=
      fun k=>diagonalPhysicalLevelsAdjoint_integral α (largeDiagonalEffectiveP p) I E hE hEV T hT χ hχ.continuous.measurable hs B hB hχB K j k h hh hV
    obtain ⟨hNF,hNN⟩:=hNear l hl P Fb (fun k _=>(Lp.stronglyMeasurable (Vb ⟨j,k⟩)).measurable) (fun k _=>hFin ⟨j,k⟩)
    have HF:=hFar K j T hTb g hg F (fun k _=>hF k)
    have HFF:eLpNorm' far r volume^r≤ENNReal.ofReal (D₁*N^(-α))^r*ENNReal.ofReal M:=
      HF.trans (mul_le_mul_right hgm _)
    have HFF':eLpNorm' far r volume^r≤ENNReal.ofReal (D₁^r*ρ^j*M):=by
      refine HFF.trans_eq ?_
      rw[ENNReal.ofReal_rpow_of_nonneg (by positivity) hr0.le,←ENNReal.ofReal_mul (Real.rpow_nonneg (by positivity) _)]
      congr 1
      rw[Real.mul_rpow hD₁ (Real.rpow_nonneg hN.le _),←Real.rpow_mul hN.le]
      have hρN:N^(-α*r)=ρ^j:=by
        unfold N ρ
        rw[←Real.rpow_natCast,←Real.rpow_mul (by norm_num:0≤(2:ℝ)),←Real.rpow_natCast,←Real.rpow_mul (by norm_num:0≤(2:ℝ))]
        congr 1;ring
      rw[hρN]
    have hFF:eLpNorm' far r volume≠⊤:=by
      intro h
      rw[h,ENNReal.top_rpow_of_pos hr0] at HFF'
      exact ENNReal.ofReal_ne_top (top_le_iff.mp HFF')
    have hFreal:(eLpNorm' far r volume).toReal^r≤D₁^r*ρ^j*M:=by
      have H:=ENNReal.toReal_mono ENNReal.ofReal_ne_top HFF'
      rw[←ENNReal.toReal_rpow,ENNReal.toReal_ofReal (by positivity)] at H
      exact H
    have hNearM:Measurable near:=by
      unfold near diagonalNearSum
      apply Finset.measurable_sum
      intro k hk
      exact (Lp.stronglyMeasurable (Vb ⟨j,k⟩)).measurable.indicator (diagonalExpandedCell_measurable _ _ _)
    have hFarM:Measurable far:=by
      unfold far diagonalFarSum
      apply Finset.measurable_sum
      intro k hk
      exact (Lp.stronglyMeasurable (V ⟨j,k⟩)).measurable.indicator (diagonalExpandedCell_measurable _ _ _).compl
    have heB:∀k,(Vb ⟨j,k⟩:ℝ→ℂ)=ᵐ[volume]fun y=>((largeDiagonalBump L l k y:ℝ):ℂ)*V ⟨j,k⟩ y:=by
      intro k
      exact largeDiagonalBumpedL2_sum_ae I L l k (fun i:ℤ=>(2:ℝ)^(i:ℝ)) (fun i=>U i ⟨j,k⟩)
    have hNearEq:near=ᵐ[volume]diagonalNearSum L l P F:=by
      have H:(∀ᵐy∂(volume:Measure ℝ),∀k∈P,Fb k y=((largeDiagonalBump L l k y:ℝ):ℂ)*F k y):=
        (ae_ball_iff P.countable_toSet).mpr (fun k _=>heB k)
      filter_upwards[H] with y hy
      unfold near diagonalNearSum
      apply Finset.sum_congr rfl
      intro k hk
      by_cases h:y∈diagonalExpandedCell L l k
      · rw[indicator_of_mem h,indicator_of_mem h,hy k hk,largeDiagonalBump_one (zero_le_one.trans hL) hl k h,Complex.ofReal_one,one_mul]
      · rw[indicator_of_notMem h,indicator_of_notMem h]
    have Hsum:(W j:ℝ→ℂ)=ᵐ[volume] near+far:=by
      filter_upwards[Lp.coeFn_finsetSum P (fun k=>V ⟨j,k⟩),hNearEq] with y hy he
      rw[hy,Pi.add_apply,Finset.sum_apply,he]
      exact (diagonalNearFar_sum L l P F y).symm
    rw[eLpNorm'_congr_ae Hsum]
    obtain ⟨hFinAdd,hAdd⟩:=diagonalLp_two_norm hr.le near far hNearM hFarM hNF hFF
    exact ⟨hFinAdd,hAdd.trans (mul_le_mul_of_nonneg_left (add_le_add hNN hFreal) (by positivity))⟩
  refine ⟨fun j=>(hVbound j).1,?_⟩
  calc
    _≤∑j∈Finset.range n,2^r*(D₂*∑k∈diagonalDyadicIndices K (diagonalSpatialDepth α j),(eLpNorm' (Vb ⟨j,k⟩:ℝ→ℂ) r volume).toReal^r+D₁^r*ρ^j*M):=
      Finset.sum_le_sum fun j _=>(hVbound j).2
    _=2^r*(D₂*∑ji∈diagonalCellIndex K n α,(eLpNorm' (Vb ji:ℝ→ℂ) r volume).toReal^r+D₁^r*(∑j∈Finset.range n,ρ^j)*M):=by
      rw[diagonalCellIndex_sum]
      conv_lhs=>rw[←Finset.mul_sum]
      congr 1
      rw[Finset.sum_add_distrib,←Finset.mul_sum,←Finset.sum_mul,←Finset.mul_sum]

    _≤2^r*(D₂*(D₀*M)+D₁^r*(1-ρ)⁻¹*M):=by
      have hGeom:∑j∈Finset.range n,ρ^j≤(1-ρ)⁻¹:=
        ((summable_geometric_of_norm_lt_one (by rw[Real.norm_of_nonneg hρ.le];exact hρ1)).sum_le_tsum _ (fun _ _=>by positivity)).trans_eq
          (tsum_geometric_of_lt_one hρ.le hρ1)
      exact mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hS hD₂)
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hGeom (Real.rpow_nonneg hD₁ _)) hM)) (by positivity)
    _=_:=by unfold D;ring
end
end R532
