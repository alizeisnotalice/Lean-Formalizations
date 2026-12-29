module
public import R532.ActualDiagonalAmplitudeLp
@[expose] public section
namespace R532
open MeasureTheory Set Filter Function Finset
open scoped Classical ENNReal NNReal Topology BigOperators ContDiff
noncomputable section
set_option maxHeartbeats 3000000

theorem diagonalPhysical_levels_sum {α p r:ℝ}(hα:0<α)(hα1:α<1)(hp:2≤p)(hp3:p<3)(hpr:p.HolderConjugate r)
    (hBroad:FullAnnularBroadLaw)(χ:ℝ→ℂ)(hχ:ContDiff ℝ ∞ χ)(hs:tsupport χ⊆{ξ:ℝ|1/2≤|ξ|∧|ξ|≤2}):
    ∃D≥0,∀(I:Finset ℤ)(E:ℤ→Set ℝ)(hE:∀i,MeasurableSet (E i))(hEV:∀i,volume (E i)≠⊤)
      (T:ℝ→ℝ)(hT:Measurable T),(∀x,|T x|≤1)→∀(B:ℝ)(hB:0≤B)(hχB:∀ξ,‖χ ξ‖≤B)
      (K n:ℕ)(h:ℤ→ℝ→ℂ)(hh:∀i,Measurable (h i))(hV:∀i x,‖h i x‖≤1),
      let U:=fun i (ji:(Σ _j:ℕ,ℤ))=>diagonalPhysicalCellAdjoint α p (E i) (hE i) (hEV i) T hT χ hχ.continuous.measurable hs B hB hχB K ji.1 ji.2 (h i) (hh i) (hV i)
      let V:=fun ji=>∑i∈I,(2^(i:ℝ):ℝ)•U i ji
      (∀ji,eLpNorm' (V ji:ℝ→ℂ) r volume≠⊤)∧
      ∑ji∈diagonalCellIndex K n α,(eLpNorm' (V ji:ℝ→ℂ) r volume).toReal^r≤
        D*∑i∈I,(2^(i:ℝ):ℝ)^r*volume.real (E i):=by
  obtain ⟨ε,hε,C,hC,hTwo⟩:=diagonalPhysical_cell_two_power hα hα1 hp hp3 hpr hBroad χ hχ hs
  obtain ⟨D,hD,hAmp⟩:=diagonalLp_amplitude hpr.symm.lt.le hε.1 hε.2
  refine ⟨D*C,mul_nonneg hD hC,?_⟩
  intro I E hE hEV T hT hTb B hB hχB K n h hh hV
  dsimp only
  let U:=fun i (ji:(Σ _j:ℕ,ℤ))=>diagonalPhysicalCellAdjoint α p (E i) (hE i) (hEV i) T hT χ hχ.continuous.measurable hs B hB hχB K ji.1 ji.2 (h i) (hh i) (hV i)
  let V:=fun ji=>∑i∈I,(2^(i:ℝ):ℝ)•U i ji
  let l:=fun ji:(Σ _j:ℕ,ℤ)=>((2:ℝ)^(diagonalSpatialDepth α ji.1))⁻¹
  let X:=fun i ji=>(eLpNorm' (U i ji:ℝ→ℂ) r volume).toReal/(l ji)^(1/r)
  have Htwo:∀i,(∀ji,eLpNorm' (U i ji:ℝ→ℂ) r volume≠⊤)∧
      ∑ji∈diagonalCellIndex K n α,l ji*((X i ji)^(r*(1-ε))+(X i ji)^(r*(1+ε)))≤C*volume.real (E i):=fun i=>
    hTwo (E i) (hE i) (hEV i) T hT hTb B hB hχB K n (h i) (hh i) (hV i)
  have Hamp:∀ji,(eLpNorm' (V ji:ℝ→ℂ) r volume≠⊤)∧
      (eLpNorm' (V ji:ℝ→ℂ) r volume).toReal^r≤D*l ji*∑i∈I,(2^(i:ℝ):ℝ)^r*((X i ji)^(r*(1-ε))+(X i ji)^(r*(1+ε))):=fun ji=>
    hAmp I (fun i=>U i ji) (l ji) (by dsimp[l];positivity) (fun i _=>(Htwo i).1 ji)
  refine ⟨fun ji=>(Hamp ji).1,?_⟩
  calc
    _≤∑ji∈diagonalCellIndex K n α,D*l ji*∑i∈I,(2^(i:ℝ):ℝ)^r*((X i ji)^(r*(1-ε))+(X i ji)^(r*(1+ε))):=
      Finset.sum_le_sum fun ji _=>(Hamp ji).2
    _=D*∑i∈I,(2^(i:ℝ):ℝ)^r*∑ji∈diagonalCellIndex K n α,l ji*((X i ji)^(r*(1-ε))+(X i ji)^(r*(1+ε))):=by
      simp_rw[Finset.mul_sum]
      rw[Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro ji _
      ring
    _≤D*∑i∈I,(2^(i:ℝ):ℝ)^r*(C*volume.real (E i)):=by
      apply mul_le_mul_of_nonneg_left _ hD
      exact Finset.sum_le_sum fun i _=>mul_le_mul_of_nonneg_left (Htwo i).2 (by positivity)
    _=_:=by
      rw[Finset.mul_sum,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
end
end R532
