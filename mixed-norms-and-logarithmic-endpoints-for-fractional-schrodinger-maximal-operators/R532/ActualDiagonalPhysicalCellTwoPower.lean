module
public import R532.ActualDiagonalPhysicalCellEstimates
@[expose] public section
namespace R532
open Set MeasureTheory Filter Function Finset
open scoped Classical ENNReal NNReal Topology ContDiff BigOperators InnerProductSpace
noncomputable section
set_option maxHeartbeats 3000000

theorem diagonalPhysical_cell_two_power {α p r:ℝ}(hα:0<α)(hα1:α<1)(hp:2≤p)(hp3:p<3)(hpr:p.HolderConjugate r)
    (hBroad:FullAnnularBroadLaw)(χ:ℝ→ℂ)(hχ:ContDiff ℝ ∞ χ)(hs:tsupport χ⊆{ξ:ℝ|1/2≤|ξ|∧|ξ|≤2}):
    ∃ε∈Ioo (0:ℝ) 1,∃D≥0,∀(E:Set ℝ)(hE:MeasurableSet E)(hEV:volume E≠⊤)
      (T:ℝ→ℝ)(hT:Measurable T),(∀x,|T x|≤1)→∀(B:ℝ)(hB:0≤B)(hχB:∀ξ,‖χ ξ‖≤B)
      (K n:ℕ)(h:ℝ→ℂ)(hh:Measurable h)(hV:∀x,‖h x‖≤1),
      let U:=fun ji:(Σ _j:ℕ,ℤ)=>diagonalPhysicalCellAdjoint α p E hE hEV T hT χ hχ.continuous.measurable hs B hB hχB K ji.1 ji.2 h hh hV
      let l:=fun ji:(Σ _j:ℕ,ℤ)=>((2:ℝ)^(diagonalSpatialDepth α ji.1))⁻¹
      let X:=fun ji:(Σ _j:ℕ,ℤ)=>(eLpNorm' (U ji:ℝ→ℂ) r volume).toReal/(l ji)^(1/r)
      (∀ji,eLpNorm' (U ji:ℝ→ℂ) r volume≠⊤)∧
      ∑ji∈diagonalCellIndex K n α,l ji*((X ji)^(r*(1-ε))+(X ji)^(r*(1+ε)))≤D*volume.real E:=by
  obtain ⟨v,hv,ρ,hρ,C,hC,hGap,hEst⟩:=diagonalPhysical_cell_normalized_estimates hα hα1 hp hp3 hpr hBroad χ hχ hs
  let ε:ℝ:=(r-1/v)/(2*r)
  have hr:=hpr.symm.pos
  have hε:0<ε:=div_pos (sub_pos.mpr hGap) (by positivity)
  have hε1:ε<1:=by
    unfold ε
    apply (div_lt_one (by positivity)).mpr
    linarith [show 0<1/v by positivity]
  let t:=r*(1-ε)
  let u:=r*(1+ε)
  have ht:0<t:=by dsimp[t];positivity
  have htu:t<u:=by dsimp[t,u];nlinarith only[mul_pos hr hε]
  have hGap':1/v<t:=by
    dsimp[t,ε]
    have H:r*((r-1/v)/(2*r))=(r-1/v)/2:=by field_simp
    nlinarith only[hGap,H]
  obtain ⟨D,hD,hSum⟩:=diagonalCellSummation hα hα1 ht hv hGap' hρ.1 hρ.2 hC
  let D':=(1+(2*C)^(u-t))*D
  refine ⟨ε,⟨hε,hε1⟩,D',by positivity,?_⟩
  intro E hE hEV T hT hTb B hB hχB K n h hh hV
  dsimp only
  let U:=fun ji:(Σ _j:ℕ,ℤ)=>diagonalPhysicalCellAdjoint α p E hE hEV T hT χ hχ.continuous.measurable hs B hB hχB K ji.1 ji.2 h hh hV
  let l:=fun ji:(Σ _j:ℕ,ℤ)=>((2:ℝ)^(diagonalSpatialDepth α ji.1))⁻¹
  let X:=fun ji:(Σ _j:ℕ,ℤ)=>(eLpNorm' (U ji:ℝ→ℂ) r volume).toReal/(l ji)^(1/r)
  obtain ⟨hFin,hX,hXb,hBound⟩:=hEst E hE hEV T hT hTb B hB hχB K n h hh hV
  have HA:=hSum E hE hEV T hT hTb K n X (fun ji _=>hX ji) (fun ji _=>hXb ji) (fun d ji _=>hBound d ji)
  refine ⟨hFin,?_⟩
  change ∑ji∈diagonalCellIndex K n α,l ji*((X ji)^t+(X ji)^u)≤D'*volume.real E
  have hUp:∀ji,(X ji)^u≤(2*C)^(u-t)*(X ji)^t:=by
    intro ji
    have hX0:0≤X ji:=hX ji
    rcases eq_or_lt_of_le hX0 with h0|hP
    · rw[←h0,Real.zero_rpow ht.ne',Real.zero_rpow (lt_trans ht htu).ne',mul_zero]
    · conv_lhs=>rw[show u=(u-t)+t by ring,Real.rpow_add hP]
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (hX ji) (hXb ji) (sub_nonneg.mpr htu.le)) (Real.rpow_nonneg (hX ji) _)
  calc
    _≤∑ji∈diagonalCellIndex K n α,l ji*((X ji)^t+(2*C)^(u-t)*(X ji)^t):=
      Finset.sum_le_sum fun ji _=>mul_le_mul_of_nonneg_left (add_le_add_right (hUp ji) _) (by positivity)
    _=(1+(2*C)^(u-t))*∑ji∈diagonalCellIndex K n α,l ji*(X ji)^t:=by
      rw[Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro ji _;ring
    _≤_:=by unfold D';rw[mul_assoc];exact mul_le_mul_of_nonneg_left HA (by positivity)
end
end R532
