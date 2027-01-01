module
public import R587.ActualCornerSkeletonLaw
@[expose] public section
noncomputable section
namespace R587
namespace PaperGenerator
open Set Complex
open scoped CStarAlgebra ComplexOrder ENNReal
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
variable {n k:ℕ}

def paperWaveProduct (D:SmallRadialProjection k)(δ:ℝ)(α β:ℕ→ℝ)(t:ℝ):CornerType (paperProjection n D):=
  freePrefixProduct (fun i=>cornerWaveOperator (cornerPaperRadial n D i) (cornerSigma ((k:ℝ)⁻¹)) δ (α i) (β i) t) n

def paperDegreeSupport (n k:ℕ)(m:Fin n→ℕ):Set (PaperGroup n k):=
  ⋃w∈paperPrefixBlocks m n,gapChoiceSet n k w false

theorem paperDegreeSupport_disjoint {m d:Fin n→ℕ}(h:m≠d):
    Disjoint (paperDegreeSupport n k m) (paperDegreeSupport n k d):=by
  rw [Set.disjoint_left]
  intro g hgM hgD
  obtain ⟨w,hw⟩:=mem_iUnion.mp hgM
  obtain ⟨hm,hw⟩:=mem_iUnion.mp hw
  obtain ⟨v,hv⟩:=mem_iUnion.mp hgD
  obtain ⟨hd,hv⟩:=mem_iUnion.mp hv
  by_cases he:w=v
  · subst v;exact h (paperPrefixBlocks_degree_injective hm hd)
  · exact Set.disjoint_left.mp (gapChoiceSet_disjoint he false false) hw hv

theorem paperDegreeTerm_support (D:SmallRadialProjection k)(δ:ℝ)(α β:ℕ→ℝ)(t:ℝ)(m:Fin n→ℕ):
    groupColumnSupported (paperDegreeTerm D δ α β t m:PaperVN n k) (paperDegreeSupport n k m):=by
  intro g hg
  have H:=paperDegreeProduct_support D m g hg
  rw [←groupVNCoeffCLM_apply] at H
  change groupVNCoeffCLM g ((toeplitzPhase t^paperDegreeTotal m*paperDegreeScalar δ α β m)•
      ((freePrefixProduct (paperDegreePoly D m) n:CornerType (paperProjection n D)):PaperVN n k))=0
  rw [map_smul,H,smul_zero]

theorem paperDegreeTerm_coeff (D:SmallRadialProjection k)(δ:ℝ)(α β:ℕ→ℝ)(t:ℝ)(m:Fin n→ℕ)
    {w:List (Fin n×Bool)}(hw:w∈paperPrefixBlocks m n)(C:GapChoice n w false):
    groupVNCoeffCLM (C.groupWord (k:=k)) (paperDegreeTerm D δ α β t m:PaperVN n k)=
      (toeplitzPhase t^w.length*paperDegreeScalar δ α β m)•
        (paperPrefixScale k m n•groupVNCoeffCLM (C.groupWord (k:=k)) (gapChoiceFactor D w false)):=by
  change groupVNCoeffCLM (C.groupWord (k:=k)) ((toeplitzPhase t^paperDegreeTotal m*paperDegreeScalar δ α β m)•
    ((freePrefixProduct (paperDegreePoly D m) n:CornerType (paperProjection n D)):PaperVN n k))=_
  rw [map_smul,paperDegreeProduct_coeff D m hw C,paperPrefixBlocks_length m hw]

theorem paperWaveProduct_coeff (D:SmallRadialProjection k){δ:ℝ}(hδ:0<δ)(hδ1:δ≤1/16)
    (α β:ℕ→ℝ)(t:ℝ)(m:Fin n→ℕ){w:List (Fin n×Bool)}(hw:w∈paperPrefixBlocks m n)(C:GapChoice n w false):
    groupVNCoeffCLM (C.groupWord (k:=k)) (paperWaveProduct (n:=n) D δ α β t:PaperVN n k)=
      groupVNCoeffCLM (C.groupWord (k:=k)) (paperDegreeTerm D δ α β t m:PaperVN n k):=by
  let L:CornerType (paperProjection n D)→L[ℂ]ℂ:=
    (groupVNCoeffCLM (C.groupWord (k:=k))).comp (actualCornerValCLM (paperProjection n D))
  have H:= (paperDegreeTerm_hasSum D hδ hδ1 α β t).mapL L
  change HasSum (fun d:Fin n→ℕ=>groupVNCoeffCLM (C.groupWord (k:=k)) (paperDegreeTerm D δ α β t d:PaperVN n k))
    (groupVNCoeffCLM (C.groupWord (k:=k)) (paperWaveProduct (n:=n) D δ α β t:PaperVN n k)) at H
  rw [←H.tsum_eq,tsum_eq_single m]
  intro d hd
  rw [groupVNCoeffCLM_apply]
  apply paperDegreeTerm_support
  intro he
  have hm:C.groupWord (k:=k)∈paperDegreeSupport n k m:=mem_iUnion.mpr ⟨w,mem_iUnion.mpr ⟨hw,⟨C,rfl⟩⟩⟩
  exact Set.disjoint_left.mp (paperDegreeSupport_disjoint (k:=k) hd) he hm

theorem paperWaveProduct_support (D:SmallRadialProjection k){δ:ℝ}(hδ:0<δ)(hδ1:δ≤1/16)
    (α β:ℕ→ℝ)(t:ℝ):
    groupColumnSupported (paperWaveProduct (n:=n) D δ α β t:PaperVN n k) (⋃m:Fin n→ℕ,paperDegreeSupport n k m):=by
  intro g hg
  let L:CornerType (paperProjection n D)→L[ℂ]ℂ:=
    (groupVNCoeffCLM g).comp (actualCornerValCLM (paperProjection n D))
  have H:=(paperDegreeTerm_hasSum D hδ hδ1 α β t).mapL L
  change HasSum (fun m:Fin n→ℕ=>groupVNCoeffCLM g (paperDegreeTerm D δ α β t m:PaperVN n k))
    (groupVNCoeffCLM g (paperWaveProduct (n:=n) D δ α β t:PaperVN n k)) at H
  rw [←groupVNCoeffCLM_apply,←H.tsum_eq]
  have hzero:∀m:Fin n→ℕ,groupVNCoeffCLM g (paperDegreeTerm D δ α β t m:PaperVN n k)=0:=by
    intro m;rw [groupVNCoeffCLM_apply]
    exact paperDegreeTerm_support D δ α β t m g (fun h=>hg (mem_iUnion.mpr ⟨m,h⟩))
  simp_rw [hzero,tsum_zero]

theorem paperWaveProduct_time_phase (D:SmallRadialProjection k){δ:ℝ}(hδ:0<δ)(hδ1:δ≤1/16)
    (α β:ℕ→ℝ)(t:ℝ)(m:Fin n→ℕ){w:List (Fin n×Bool)}(hw:w∈paperPrefixBlocks m n)(C:GapChoice n w false):
    groupVNCoeffCLM (C.groupWord (k:=k)) (paperWaveProduct (n:=n) D δ α β t:PaperVN n k)=
      toeplitzPhase t^w.length*groupVNCoeffCLM (C.groupWord (k:=k)) (paperWaveProduct (n:=n) D δ α β 0:PaperVN n k):=by
  rw [paperWaveProduct_coeff D hδ hδ1 α β t m hw C,paperWaveProduct_coeff D hδ hδ1 α β 0 m hw C,
    paperDegreeTerm_coeff D δ α β t m hw C,paperDegreeTerm_coeff D δ α β 0 m hw C]
  simp [toeplitzPhase,smul_eq_mul,mul_assoc]

theorem paperWaveProduct_squared_word_mass (D:SmallRadialProjection k){δ:ℝ}(hδ:0<δ)(hδ1:δ≤1/16)
    (α β:ℕ→ℝ)(m:Fin n→ℕ)(z:PaperSignGapIndex (paperPrefixBlocks m n)):
    (k:ℝ)*‖groupVNCoeffCLM (paperSignGapWord (k:=k) z) (paperWaveProduct (n:=n) D δ α β 0:PaperVN n k)‖^2=
      ‖paperDegreeScalar δ α β m‖^2*paperDegreeSignMass k m z.1.val*z.2.weight D:=by
  rw [paperSignGapWord,paperWaveProduct_coeff D hδ hδ1 α β 0 m z.1.property z.2]
  change (k:ℝ)*‖groupVNCoeffCLM z.2.groupWord ((toeplitzPhase 0^paperDegreeTotal m*paperDegreeScalar δ α β m)•
    ((freePrefixProduct (paperDegreePoly D m) n:CornerType (paperProjection n D)):PaperVN n k))‖^2=_
  rw [map_smul,norm_smul,norm_mul,norm_pow,toeplitzPhase_norm,one_pow,one_mul,mul_pow]
  have H:=paperDegreeSignGap_mass D m z
  unfold paperSignGapWord at H
  rw [show (k:ℝ)*(‖paperDegreeScalar δ α β m‖^2*
      ‖groupVNCoeffCLM (z.2.groupWord (k:=k)) ((freePrefixProduct (paperDegreePoly D m) n:CornerType (paperProjection n D)):PaperVN n k)‖^2)=
      ‖paperDegreeScalar δ α β m‖^2*((k:ℝ)*‖groupVNCoeffCLM (z.2.groupWord (k:=k)) ((freePrefixProduct (paperDegreePoly D m) n:CornerType (paperProjection n D)):PaperVN n k)‖^2) by ring,H]
  ring

end PaperGenerator
end R587
