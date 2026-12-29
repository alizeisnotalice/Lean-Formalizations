module
public import R532.LargeDiagonalCellBound
public import R532.LargeDiagonalRowScalar
@[expose] public section
namespace R532
open MeasureTheory Set Filter Function Finset
open scoped Classical ENNReal NNReal Topology ContDiff BigOperators InnerProductSpace
noncomputable section
set_option maxHeartbeats 3000000

def largeDiagonalBumpedCell (α p L:ℝ)(E:Set ℝ)(hE:MeasurableSet E)(hEV:volume E≠⊤)
    (T:ℝ→ℝ)(hT:Measurable T)(χ:ℝ→ℂ)(hχ:Measurable χ)(hs:tsupport χ⊆{ξ:ℝ|1/2≤|ξ|∧|ξ|≤2})
    (B:ℝ)(hB:0≤B)(hχB:∀ξ,‖χ ξ‖≤B)(K:ℕ)(ji:Σ _j:ℕ,ℤ)(h:ℝ→ℂ)(hh:Measurable h)(hV:∀x,‖h x‖≤1):ActualL2:=
  largeDiagonalBumpedL2 L (((2:ℝ)^(diagonalSpatialDepth α ji.1))⁻¹) ji.2
    (diagonalPhysicalCellAdjoint α (largeDiagonalEffectiveP p) E hE hEV T hT χ hχ hs B hB hχB K ji.1 ji.2 h hh hV)

theorem largeDiagonalCell_two_power {α p r L:ℝ}(hα:0<α)(hα1:α<1)(hp:3<p)(hpr:p.HolderConjugate r)(hL:1≤L)
    (hBroad:FullAnnularBroadLaw)(χ:ℝ→ℂ)(hχ:ContDiff ℝ ∞ χ)(hs:tsupport χ⊆{ξ:ℝ|1/2≤|ξ|∧|ξ|≤2}):
    ∃ε∈Ioo (0:ℝ) 1,∃C>0,∀(E:Set ℝ)(hE:MeasurableSet E)(hEV:volume E≠⊤)
      (T:ℝ→ℝ)(hT:Measurable T),(∀x,|T x|≤1)→∀(B:ℝ)(hB:0≤B)(hχB:∀ξ,‖χ ξ‖≤B)
      (K n:ℕ)(h:ℝ→ℂ)(hh:Measurable h)(hV:∀x,‖h x‖≤1),
      let U:=fun ji:(Σ _j:ℕ,ℤ)=>largeDiagonalBumpedCell α p L E hE hEV T hT χ hχ.continuous.measurable hs B hB hχB K ji h hh hV
      let l:=fun ji:(Σ _j:ℕ,ℤ)=>((2:ℝ)^ji.1)⁻¹
      let X:=fun ji:(Σ _j:ℕ,ℤ)=>(eLpNorm' (U ji:ℝ→ℂ) r volume).toReal/(l ji)^(1/r)
      (∀ji,eLpNorm' (U ji:ℝ→ℂ) r volume≠⊤)∧
      ∑ji∈diagonalCellIndex K n α,l ji*((X ji)^(r*(1-ε))+(X ji)^(r*(1+ε)))≤C*volume.real E:=by
  obtain ⟨A,hA,hA0,J,hJ,hBound⟩:=largeDiagonalCell_bound hα hα1 hp hpr hL hBroad χ hχ hs
  obtain ⟨β,hβ,C₀,hC₀,hScalar⟩:=largeDiagonal_row_scalar hpr.symm.lt hA hA0 hJ
  obtain ⟨ε,hε,C,hC,hStop⟩:=largeDiagonal_twoPower_stopping hα hα1 hβ hC₀
  refine ⟨ε,hε,C,hC,?_⟩
  intro E hE hEV T hT hTime B hB hχB K n h hh hV
  dsimp only
  let U:=fun ji:(Σ _j:ℕ,ℤ)=>largeDiagonalBumpedCell α p L E hE hEV T hT χ hχ.continuous.measurable hs B hB hχB K ji h hh hV
  let l:=fun ji:(Σ _j:ℕ,ℤ)=>((2:ℝ)^ji.1)⁻¹
  let X:=fun ji:(Σ _j:ℕ,ℤ)=>(eLpNorm' (U ji:ℝ→ℂ) r volume).toReal/(l ji)^(1/r)
  let ν:=volume.restrict E
  haveI:IsFiniteMeasure ν:=⟨by dsimp[ν];rw[Measure.restrict_apply_univ];exact lt_top_iff_ne_top.mpr hEV⟩
  let M:=fun ji:(Σ _j:ℕ,ℤ)=>largeDiagonalMass ν K α (ji.1,ji.2)
  have hM:∀ji,M ji=(2:ℝ)^ji.1*volume.real (E∩diagonalDyadicCell K (diagonalSpatialDepth α ji.1) ji.2):=by
    intro ji
    unfold M largeDiagonalMass largeDiagonalCell ν Measure.real
    rw[Measure.restrict_apply (diagonalDyadicCell_measurable K (diagonalSpatialDepth α ji.1) ji.2),inter_comm]
  have hU:∀ji,eLpNorm' (U ji:ℝ→ℂ) r volume≤ENNReal.ofReal (J*((2:ℝ)^ji.1)^(-1/r)*min (M ji) ((M ji)^A)):=by
    intro ji
    rw[hM]
    exact hBound E hE hEV T hT hTime B hB hχB K ji.1 ji.2 h hh hV
  have hFin:∀ji,eLpNorm' (U ji:ℝ→ℂ) r volume≠⊤:=fun ji=>ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hU ji)
  have hr:=hpr.symm.pos
  have hX:∀ji,0≤X ji:=fun _=>by dsimp[X];positivity
  have hXB:∀ji,X ji≤J*min (M ji) ((M ji)^A):=by
    intro ji
    have hn:0<(2:ℝ)^ji.1:=by positivity
    have hl:0<l ji:=by dsimp[l];positivity
    have hm:0≤M ji:=largeDiagonalMass_nonneg ν K α (ji.1,ji.2)
    have H: (eLpNorm' (U ji:ℝ→ℂ) r volume).toReal≤J*((2:ℝ)^ji.1)^(-1/r)*min (M ji) ((M ji)^A):=
      (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hU ji)).trans_eq (ENNReal.toReal_ofReal (mul_nonneg (mul_nonneg hJ (Real.rpow_nonneg hn.le _)) (le_min hm (Real.rpow_nonneg hm _))))
    unfold X
    apply (div_le_iff₀ (Real.rpow_pos_of_pos hl _)).mpr
    have he:(l ji)^(1/r)=((2:ℝ)^ji.1)^(-1/r):=by
      unfold l
      rw[Real.inv_rpow hn.le,←Real.rpow_neg hn.le,neg_div]
    rw[he]
    exact H.trans_eq (by ring)
  have hBnd:∀ji,(X ji)^r≤C₀*M ji*min ((M ji)^β) ((M ji)^(-β)):=fun ji=>
    hScalar (largeDiagonalMass_nonneg ν K α (ji.1,ji.2)) (hX ji) (hXB ji)
  let e:(Σ _j:ℕ,ℤ)↪LargeDiagonalIndex:=
    ⟨fun ji=>(ji.1,ji.2),by intro a b h;cases a;cases b;cases h;rfl⟩
  let F:Finset LargeDiagonalIndex:=(diagonalCellIndex K n α).map e
  let Y:=fun a:LargeDiagonalIndex=>(X ⟨a.1,a.2⟩)^r
  have hn:∀a∈F,a.1<n:=by
    intro a ha
    obtain ⟨b,hb,he⟩:=Finset.mem_map.mp ha
    subst a
    exact Finset.mem_range.mp (Finset.mem_sigma.mp hb).1
  have H:=hStop ν K n F hn Y (fun a _=>Real.rpow_nonneg (hX ⟨a.1,a.2⟩) _)
    (fun a _=>hBnd ⟨a.1,a.2⟩)
  rw[Finset.sum_map] at H
  have hEq:∀ji:(Σ _j:ℕ,ℤ),l ji*((X ji)^(r*(1-ε))+(X ji)^(r*(1+ε)))=
      ((2:ℝ)^(e ji).1)⁻¹*((Y (e ji))^(1-ε)+(Y (e ji))^(1+ε)):=by
    intro ji
    cases ji
    dsimp[l,Y,e]
    rw[←Real.rpow_mul (hX _),←Real.rpow_mul (hX _)]
    rfl
  refine ⟨hFin,?_⟩
  change ∑ji∈diagonalCellIndex K n α,l ji*((X ji)^(r*(1-ε))+(X ji)^(r*(1+ε)))≤C*volume.real E
  simp_rw[hEq]
  have hν:ν.real univ=volume.real E:=by unfold ν Measure.real;rw[Measure.restrict_apply_univ]
  simpa only[hν] using H
end
end R532
