module
public import R532.ActualDiagonalBadMass
@[expose] public section
namespace R532
open MeasureTheory Set Filter Function
open scoped Classical ENNReal NNReal Topology ContDiff InnerProductSpace
noncomputable section

def diagonalCellBad (E:Set ℝ)(K m d:ℕ)(i:ℤ)(T:ℝ→ℝ):Set ℝ:=
  (E∩diagonalDyadicCell K m i)∩diagonalEntropyExceptional (volume.restrict E) (diagonalDyadicChildren K m (3*d) i)
      (diagonalDyadicCell K (m+3*d)) (diagonalDyadicIndices 1 d) (diagonalTimeCell T d) (diagonalDyadicCell K m i)

theorem diagonalCellBad_measurable (E:Set ℝ)(hE:MeasurableSet E)(K m d:ℕ)(i:ℤ)(T:ℝ→ℝ)(hT:Measurable T):
    MeasurableSet (diagonalCellBad E K m d i T):=
  (hE.inter (diagonalDyadicCell_measurable K m i)).inter
    (diagonalEntropyExceptional_measurable _ _ _ _ _ _ (fun j _=>diagonalDyadicCell_measurable K (m+3*d) j)
      (fun j _=>diagonalTimeCell_measurable T hT d j))

theorem diagonalCellBad_subset (E:Set ℝ)(K m d:ℕ)(i:ℤ)(T:ℝ→ℝ):
    diagonalCellBad E K m d i T⊆E∩diagonalDyadicCell K m i:=inter_subset_left

theorem diagonalCellBad_complement (E:Set ℝ)(K m d:ℕ)(i:ℤ)(T:ℝ→ℝ):
    (E∩diagonalDyadicCell K m i)\diagonalCellBad E K m d i T=diagonalGoodTimeUnion E K m (3*d) d i T:=by
  ext x
  unfold diagonalCellBad diagonalGoodTimeUnion
  simp only[mem_diff,mem_inter_iff]
  tauto

theorem diagonalSupported_indicator (E:Set ℝ)(hE:MeasurableSet E)(v:ℝ→ℂ)(hv:Measurable v)(hV:∀x,‖v x‖≤1):
    ActualSupportedTest E (E.indicator v):=⟨hv.indicator hE,fun x=>by
      by_cases hx:x∈E <;> simp[hx,hV x],fun x hx=>indicator_of_notMem hx _⟩

theorem diagonalScaled_adjoint_eq (A:ActualL2Operator){N:ℝ}(hN:0<N)(s r:ℝ)(u:ActualL2):
    eLpNorm' (((N^(-s):ℝ)•A).adjoint u:ℝ→ℂ) r volume=
      eLpNorm' ((N^(-s):ℝ)•(A.adjoint u:ℝ→ℂ)) r volume:=by
  have h:=diagonal_adjointScale_eq A hN s s u
  simp only[actualAdjointScale,sub_self,Real.rpow_zero,one_smul] at h
  rw[h]
  exact eLpNorm'_congr_ae (Lp.coeFn_smul _ _)

theorem diagonalAdjoint_mass_zero_or
    (A:ActualL2Operator){N s p v C:ℝ}(hN:0<N)(hp:0<p)(hC:0≤C)(H:ActualEndpointAdjointBound A N 0 s p v C)
    (S:Set ℝ)(hS:MeasurableSet S)(hSV:volume S≠⊤)(g:ℝ→ℂ)(hg:ActualSupportedTest S g):
    let u:ActualL2:=(actualSupportedTest_memLp hg hS hSV).toLp g
    eLpNorm' ((N^(-s):ℝ)•(A.adjoint u:ℝ→ℂ)) p volume≤ENNReal.ofReal (C*(volume.real S)^v):=by
  intro u
  by_cases h0:volume S=0
  · have hu:u=0:=actualSupportedTest_Lp_zero hg hS h0
    rw[hu,map_zero]
    refine (eLpNorm'_congr_ae ((Lp.coeFn_zero (E:=ℂ) (p:=2) (μ:=volume)).const_smul (N^(-s):ℝ))).trans_le ?_
    rw[smul_zero,eLpNorm'_zero hp]
    exact bot_le
  · have H':=H S hS h0 hSV g hg
    dsimp only at H'
    rw[actualTTstar_norm_eq,zero_sub] at H'
    exact H'

end
end R532
