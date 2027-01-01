module
public import R587.ActualCornerProductTime
@[expose] public section
noncomputable section
namespace R587
namespace PaperGenerator
open Set MeasureTheory ProbabilityTheory
open scoped CStarAlgebra ComplexOrder
variable {n k:ℕ}
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000

/-- Degree determined by the disjoint actual group word supports of the genuine
paper corner polynomials. Values outside the support do not enter the test. -/
def paperWordDegree (g:PaperGroup n k):ℕ:=by
  classical
  exact if h:∃ m:Fin n→ℕ,g∈paperDegreeSupport n k m then paperDegreeTotal h.choose else 0

theorem paperWordDegree_of_mem {g:PaperGroup n k}{m:Fin n→ℕ}(hm:g∈paperDegreeSupport n k m):
    paperWordDegree g=paperDegreeTotal m:=by
  classical
  unfold paperWordDegree
  rw [dite_eq_left (show ∃ m:Fin n→ℕ,g∈paperDegreeSupport n k m from ⟨m,hm⟩)]
  congr 1
  by_contra h
  exact Set.disjoint_left.mp (paperDegreeSupport_disjoint (k:=k) h) (Exists.choose_spec (show ∃ m:Fin n→ℕ,g∈paperDegreeSupport n k m from ⟨m,hm⟩)) hm

theorem paperWaveProduct_coeff_actual_phase (D:SmallRadialProjection k){δ:ℝ}(hδ:0<δ)(hδ1:δ≤1/16)
    (α β:ℕ→ℝ)(t:ℝ)(g:PaperGroup n k):
    groupVNCoeffCLM g (paperWaveProduct (n:=n) D δ α β t:PaperVN n k)=
      toeplitzPhase ((paperWordDegree g:ℝ)*t)*
        groupVNCoeffCLM g (paperWaveProduct (n:=n) D δ α β 0:PaperVN n k):=by
  by_cases h:∃m:Fin n→ℕ,g∈paperDegreeSupport n k m
  · obtain ⟨m,hm⟩:=h
    rw [paperWordDegree_of_mem hm]
    obtain ⟨w,hwu⟩:=mem_iUnion.mp hm
    obtain ⟨hw,C,hC⟩:=mem_iUnion.mp hwu
    subst g
    rw [paperWaveProduct_time_phase D hδ hδ1 α β t m hw C,
      paperPrefixBlocks_length m hw]
    rw [←zpow_natCast (toeplitzPhase t),toeplitzPhase_pow]
    rfl
  · have hg:g∉⋃m:Fin n→ℕ,paperDegreeSupport n k m:=by
      intro H
      exact h (mem_iUnion.mp H)
    rw [groupVNCoeffCLM_apply,groupVNCoeffCLM_apply,
      paperWaveProduct_support D hδ hδ1 α β t g hg,
      paperWaveProduct_support D hδ hδ1 α β 0 g hg,mul_zero]

theorem paperWordDegree_sample (D:SmallRadialProjection k){δ:ℝ}(hδ:0<δ)(hδ1:δ≤1/16)
    (α β:ℕ→ℝ)(z:CodingSample n)(hz:codingSampleValid z)
    (hS:paperSkeletonLaw D hδ hδ1 α β z.skeleton≠0):
    paperWordDegree (codingSampleWord (k:=k) z)=z.skeleton.d:=by
  obtain ⟨m,hm⟩:=paperSkeletonLaw_supported D hδ hδ1 α β hS
  obtain ⟨C,hC,hW⟩:=actual_gapChoice_from_tuple D z.skeleton.d z.skeleton.letters z.gaps hz
  have he:C.groupWord (k:=k)=codingSampleWord z:=by
    change FreeGroup.mk (C.pattern (k:=k)).word=FreeGroup.mk (patternOfGaps z.skeleton.d z.skeleton.letters z.gaps).word
    rw [hC]
  have hg:codingSampleWord (k:=k) z∈paperDegreeSupport n k m:=by
    rw [←he]
    exact mem_iUnion.mpr ⟨codingSkeletonList z.skeleton,mem_iUnion.mpr ⟨hm,⟨C,rfl⟩⟩⟩
  rw [paperWordDegree_of_mem hg,←paperPrefixBlocks_length m hm]
  simp [codingSkeletonList]

end PaperGenerator
end R587
