module
public import R587.ActualCornerLabelPairing
public import R587.ActualCodingProposition
@[expose] public section
noncomputable section
namespace R587
namespace PaperGenerator
open Set MeasureTheory ProbabilityTheory Filter
open scoped ENNReal CStarAlgebra ComplexOrder
open Classical
set_option maxHeartbeats 1000000
variable {n k:ℕ}

/-- Every actual nonzero Fourier coefficient has a valid coding sample
of positive probability. This follows from the exact pushforward identity. -/
theorem paperAmbientCoeff_sample (D:SmallRadialProjection k){δ:ℝ}(hδ:0<δ)(hδ1:δ≤1/16)
    (α β:ℕ→ℝ)(g:PaperGroup n k)(hg:paperAmbientCoeff D δ α β g≠0):
    ∃s:CodingSample n,codingSampleWord (k:=k) s=g ∧ codingSampleValid s ∧
        paperSkeletonLaw D hδ hδ1 α β s.skeleton≠0:=by
  let wLaw:=paperSkeletonLaw (n:=n) D hδ hδ1 α β
  let μ:=codingMixture D wLaw
  let φ:=codingSampleWord (n:=n) (k:=k)
  have H:=actual_paper_coding_distribution (n:=n) D hδ hδ1 α β
  have hμ:μ (φ ⁻¹' {g})≠0:=by
    intro hz
    have He:=congrArg (fun P:Measure (PaperGroup n k)=>P {g}) H
    rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _),
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),paperFourierPMF_apply] at He
    change μ (φ ⁻¹' {g})=ENNReal.ofReal ((k:ℝ)*‖paperAmbientCoeff D δ α β g‖^2) at He
    rw [hz] at He
    have hK:0<(k:ℝ):=D.k_pos
    exact (ENNReal.ofReal_pos.mpr (mul_pos hK (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hg)))).ne' He.symm
  have hEx:∃s:CodingSample n,φ s=g∧μ {s}≠0:=by
    by_contra! H
    apply hμ
    rw [←μ.tsum_indicator_apply_singleton (φ ⁻¹' {g}) ((measurable_of_countable φ) (measurableSet_singleton _))]
    apply tsum_eq_zero_iff.mpr
    intro s
    by_cases hs:φ s=g <;> simp [hs,H s]
  obtain ⟨s,hs,hs₀⟩:=hEx
  have hvalid:codingSampleValid s:=by
    by_contra hn
    have hAE:=codingMixture_valid_ae D wLaw
    rw [ae_iff] at hAE
    exact hs₀ (measure_mono_null (show ({s}:Set (CodingSample n))⊆{x|¬skeletonValid x.skeleton.d x.skeleton.letters x.gaps} from
      fun x hx=>by have h:=mem_singleton_iff.mp hx;subst x;exact hn) hAE)
  have hLaw:wLaw s.skeleton≠0:=by
    intro he
    apply hs₀
    change codingMixture D wLaw {s}=0
    rw [codingMixture_singleton,he,zero_mul]
  exact ⟨s,hs,hvalid,hLaw⟩

def paperWordCodingShift (hk:0<k)(L c N:ℕ)(g:PaperGroup n k):ℤ:=
  if h:∃s:CodingSample n,codingSampleValid s∧codingSampleWord (k:=k) s=g then
    codingShift hk L c N h.choose.skeleton.d h.choose.skeleton.letters h.choose.gaps else 0

theorem paperWordCodingShift_sample (hk:0<k)(L c N:ℕ)(s:CodingSample n)(hs:codingSampleValid s):
    paperWordCodingShift hk L c N (codingSampleWord (k:=k) s)=
      codingShift hk L c N s.skeleton.d s.skeleton.letters s.gaps:=by
  unfold paperWordCodingShift
  let h:∃x:CodingSample n,codingSampleValid x∧codingSampleWord (k:=k) x=codingSampleWord (k:=k) s:=⟨s,hs,rfl⟩
  rw [dite_eq_left h]
  have E:h.choose=s:=codingSampleWord_injOn_valid h.choose_spec.1 hs h.choose_spec.2
  rw [E]

theorem actual_paper_word_selector (D:SmallRadialProjection k){δ:ℝ}(hδ:0<δ)(hδ1:δ≤1/16)
    (α β:ℕ→ℝ)(hk:0<k)(L c N:ℕ)
    (hSel:∀d:ℕ,∀U:Fin d→Fin n×Bool,∀g:Fin (d+1)→FreeRankTwo,
      skeletonValid d U g→∀i j:Fin k,
      prefixLift (prefixFamily n k) (paperExponents L)
        (FreeGroup.mk (markedWord i j (patternOfGaps (k:=k) d U g).word))∈freeWordBall 2 N ↔
        (d:ℤ)-(c:ℤ)+codingShift hk L c N d U g≤(i.val:ℤ)-(j.val:ℤ)):
      ∀i j:Fin k,∀g:PaperGroup n k,paperAmbientCoeff D δ α β g≠0→
        (FreeGroup.norm (prefixLift (prefixFamily n k) (paperExponents L) (labelledGroupWord i j g))≤N↔
        ((paperWordDegree g:ℤ)-(c:ℤ))+paperWordCodingShift hk L c N g≤(i:ℤ)-(j:ℤ)):=by
    intro i j g h
    obtain ⟨s,hs,hvalid,hLaw⟩:=paperAmbientCoeff_sample D hδ hδ1 α β g h
    rw [←hs,paperWordDegree_sample D hδ hδ1 α β s hvalid hLaw,
      paperWordCodingShift_sample hk L c N s hvalid,labelledGroupWord_eq_marked]
    have he:(codingSampleWord (k:=k) s).toWord=(patternOfGaps (k:=k) s.skeleton.d s.skeleton.letters s.gaps).word:=by
      unfold codingSampleWord
      rw [FreeGroup.toWord_mk,cleanWord_reduce _ (patternOfGaps_clean _ _ _ hvalid)]
    rw [he]
    exact (mem_freeWordBall _ _ _).symm.trans (hSel _ _ _ hvalid i j)

end PaperGenerator
end R587
