module
public import R587.ActualCornerSignExpansion
@[expose] public section
noncomputable section
namespace R587
namespace PaperGenerator
open Set Complex
open scoped CStarAlgebra ComplexOrder ContinuousFunctionalCalculus
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
variable {n k:ℕ}

def paperDegreePoly (D:SmallRadialProjection k)(m:Fin n→ℕ)(i:ℕ):CornerType (paperProjection n D):=
  if hi:i<n then Polynomial.aeval (cornerPaperRadial n D i) (cornerScalarPoly (cornerSigma ((k:ℝ)⁻¹)) (m ⟨i,hi⟩)) else 1

def paperPrefixScale (k:ℕ)(m:Fin n→ℕ):ℕ→ℝ
  | 0=>1
  | l+1=>paperPrefixScale k m l*(if hl:l<n then paperPolynomialScale k (m ⟨l,hl⟩) else 1)

theorem paperPolynomialScale_pos (D:SmallRadialProjection k)(m:ℕ):0<paperPolynomialScale k m:=by
  unfold paperPolynomialScale
  split_ifs
  · norm_num
  · apply mul_pos
    · apply inv_pos.mpr
      apply Real.sqrt_pos.mpr
      linarith [cornerSigma_nonneg (inv_pos.mpr D.k_pos) (paperCorner_t_lt_one D)]
    · exact pow_pos (inv_pos.mpr (cornerRoot_pos (inv_pos.mpr D.k_pos) (by linarith [paperCorner_t_lt_one D]))) _

theorem paperPrefixScale_pos (D:SmallRadialProjection k)(m:Fin n→ℕ)(l:ℕ):0<paperPrefixScale k m l:=by
  induction l with
  | zero=>norm_num [paperPrefixScale]
  | succ l ih=>rw [paperPrefixScale];apply mul_pos ih;split_ifs;exact paperPolynomialScale_pos D _;norm_num

theorem paperDegreePoly_prefix_expansion (D:SmallRadialProjection k)(m:Fin n→ℕ){l:ℕ}(hl:l≤n):
    ((freePrefixProduct (paperDegreePoly D m) l:CornerType (paperProjection n D)):PaperVN n k)=
      paperPrefixScale k m l•(∑w∈paperPrefixBlocks m l,gapChoiceFactor D w false):=by
  induction l with
  | zero=>simp [freePrefixProduct,paperPrefixScale,paperPrefixBlocks,actualCorner_one,gapChoiceFactor,paperGapElement_false]
  | succ l ih=>
    have hl':l<n:=by omega
    have IH:=ih (by omega)
    have he:((freePrefixProduct (paperDegreePoly D m) (l+1):CornerType (paperProjection n D)):PaperVN n k)=
      ((freePrefixProduct (paperDegreePoly D m) l:CornerType (paperProjection n D)):PaperVN n k)*
        ((paperDegreePoly D m l:CornerType (paperProjection n D)):PaperVN n k):=rfl
    rw [he,IH,paperDegreePoly,dif_pos hl',actual_paper_polynomial_sign_expansion D ⟨l,hl'⟩,
      smul_mul_assoc,mul_smul_comm,smul_smul,paperPrefixBlocks_product_sum D m hl',paperPrefixScale,dif_pos hl']

theorem paperDegreeProduct_norm_two (D:SmallRadialProjection k)(m:Fin n→ℕ):
    (paperCornerTrace n D).realTrace (freePrefixSquare (paperDegreePoly D m) n)=1:=by
  let F:=actualCornerRadialAlgebra (paperProjection n D) (paperFiniteU n k) ((k:ℝ)⁻¹)
  let τ:=paperCornerTrace n D
  have hσ:=cornerSigma_nonneg (inv_pos.mpr D.k_pos) (paperCorner_t_lt_one D)
  have hσ1:=cornerSigma_lt_one (inv_pos.mpr D.k_pos) (paperCorner_t_lt_one D)
  have hMem:∀i<n,paperDegreePoly D m i∈F i:=by
    intro i hi
    rw [paperDegreePoly,dif_pos hi]
    have ha:=actualCornerRadial_selfadjoint (paperProjection n D) (paperFiniteU n k) ((k:ℝ)⁻¹) i
    have hR:StarAlgebra.elemental ℂ (cornerPaperRadial n D i)≤F i:=by
      unfold StarAlgebra.elemental
      apply StarSubalgebra.topologicalClosure_minimal
      · exact StarAlgebra.adjoin_le (singleton_subset_iff.mpr (actualCornerRadialAlgebra_mem_self _ _ _ _))
      · exact isClosed_closure
    apply hR
    unfold cornerPaperRadial
    rw [←cfc_polynomial _ _ ha,cfc_real_eq_complex _ ha]
    exact cfc_mem_elemental (fun z:ℂ=>(((cornerScalarPoly (cornerSigma ((k:ℝ)⁻¹)) (m ⟨i,hi⟩)).eval z.re:ℝ):ℂ)) (actualCornerRadial (paperProjection n D) (paperFiniteU n k) ((k:ℝ)⁻¹) i)
  have hMean:∀i<n,τ.realTrace (paperDegreePoly D m i*star (paperDegreePoly D m i))=1:=by
    intro i hi
    rw [paperDegreePoly,dif_pos hi,←τ.re_eq]
    have H:=cornerWavePoly_trace_orthogonal τ (actualCornerRadial_selfadjoint (paperProjection n D) (paperFiniteU n k) ((k:ℝ)⁻¹) i)
      hσ hσ1 (actual_paper_corner_continuous_law D hi) (m ⟨i,hi⟩) (m ⟨i,hi⟩)
    change (τ.complexTrace ((Polynomial.aeval (cornerPaperRadial n D i) (cornerScalarPoly (cornerSigma ((k:ℝ)⁻¹)) (m ⟨i,hi⟩)):CornerType (paperProjection n D))*star _)).re=1
    unfold cornerPaperRadial
    rw [H,if_pos rfl,Complex.one_re]
  exact (free_variance_actual_moments τ F (paperDegreePoly D m) n (actual_paper_corner_freePrefix D) hMem hMean).1

theorem paperDegreeProduct_coeff (D:SmallRadialProjection k)(m:Fin n→ℕ)
    {w:List (Fin n×Bool)}(hw:w∈paperPrefixBlocks m n)(C:GapChoice n w false):
    groupVNCoeffCLM (C.groupWord (k:=k)) ((freePrefixProduct (paperDegreePoly D m) n:CornerType (paperProjection n D)):PaperVN n k)=
      paperPrefixScale k m n•groupVNCoeffCLM (C.groupWord (k:=k)) (gapChoiceFactor D w false):=by
  rw [paperDegreePoly_prefix_expansion D m le_rfl]
  rw [show groupVNCoeffCLM (C.groupWord (k:=k)) (paperPrefixScale k m n•(∑w∈paperPrefixBlocks m n,gapChoiceFactor D w false))=
    paperPrefixScale k m n•groupVNCoeffCLM (C.groupWord (k:=k)) (∑w∈paperPrefixBlocks m n,gapChoiceFactor D w false) from
      (groupVNCoeffCLM (C.groupWord (k:=k))).toLinearMap.map_smul_of_tower _ _]
  have H:=gapChoiceFactor_finset_coeff D (paperPrefixBlocks m n) w hw (fun _=>1) C
  apply congrArg (fun z:ℂ=>paperPrefixScale k m n•z)
  simpa only [one_smul,one_mul] using H

theorem paperDegreeProduct_support (D:SmallRadialProjection k)(m:Fin n→ℕ):
    groupColumnSupported ((freePrefixProduct (paperDegreePoly D m) n:CornerType (paperProjection n D)):PaperVN n k)
      (⋃w∈paperPrefixBlocks m n,gapChoiceSet n k w false):=by
  rw [paperDegreePoly_prefix_expansion D m le_rfl]
  intro g hg
  change groupVNCoeffCLM g (paperPrefixScale k m n•(∑w∈paperPrefixBlocks m n,gapChoiceFactor D w false))=0
  rw [show groupVNCoeffCLM g (paperPrefixScale k m n•(∑w∈paperPrefixBlocks m n,gapChoiceFactor D w false))=
    paperPrefixScale k m n•groupVNCoeffCLM g (∑w∈paperPrefixBlocks m n,gapChoiceFactor D w false) from
      (groupVNCoeffCLM g).toLinearMap.map_smul_of_tower _ _]
  have H:=gapChoiceFactor_finset_support D (paperPrefixBlocks m n) (fun _=>1) g hg
  have hEq:groupVNCoeffCLM g (∑w∈paperPrefixBlocks m n,gapChoiceFactor D w false)=0:=by
    rw [groupVNCoeffCLM_apply]
    simpa only [one_smul] using H
  rw [hEq,smul_zero]

end PaperGenerator
end R587
