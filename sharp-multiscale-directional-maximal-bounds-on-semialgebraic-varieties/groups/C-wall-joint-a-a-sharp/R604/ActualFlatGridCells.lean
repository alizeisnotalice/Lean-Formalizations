module
public import R604.PublicPaperVocabulary
public import R604.ActualProjectionOverlap

@[expose] public section
namespace R604
open MeasureTheory Set Filter
open scoped ENNReal InnerProductSpace FourierTransform BigOperators
noncomputable section

-- Source declaration relocated unchanged to PublicPaperVocabulary: flatGridCell

-- Source declaration relocated unchanged to PublicPaperVocabulary: flatGridCenter

-- Source declaration relocated unchanged to PublicPaperVocabulary: flatGridCenter_mem

theorem flatGridCell_open {k m:ℕ} (q:Fin k→Fin m):IsOpen (flatGridCell q):=by
  have hEq:flatGridCell q=⋂i:Fin k,{z:Ambient k|((q i).val:ℝ)/(m:ℝ)<z i}∩
      {z:Ambient k|z i<(((q i).val:ℝ)+1)/(m:ℝ)}:=by ext z;simp [flatGridCell]
  rw [hEq]
  exact isOpen_iInter_of_finite (fun i=>(isOpen_lt continuous_const (by fun_prop)).inter (isOpen_lt (by fun_prop) continuous_const))

-- Source declaration relocated unchanged to PublicPaperVocabulary: flatGridCell_convex

def flatDirection {k:ℕ} (z:Ambient k):Ambient (k+1):=WithLp.toLp 2 (Fin.cases 1 (fun i=>z i))

-- Source declaration relocated unchanged to PublicPaperVocabulary: flatPhase

theorem flatPhase_eq_inner {k:ℕ} (ξ:Ambient (k+1)) (z:Ambient k):
    flatPhase ξ z=⟪ξ,flatDirection z⟫_ℝ:=by
  rw [PiLp.inner_apply,Fin.sum_univ_succ]
  simp [flatPhase,flatDirection,Real.inner_apply,mul_comm]

-- Source declaration relocated unchanged to PublicPaperVocabulary: flatPhase_continuous_frequency

-- Source declaration relocated unchanged to PublicPaperVocabulary: flatPhase_combo

-- Source declaration relocated unchanged to PublicPaperVocabulary: flatCoordinate

-- Source declaration relocated unchanged to PublicPaperVocabulary: flatPhase_shift

-- Source declaration relocated unchanged to PublicPaperVocabulary: flatGridCell_shift

-- Source declaration relocated unchanged to PublicPaperVocabulary: flatGridFrequency

-- Source declaration relocated unchanged to PublicPaperVocabulary: flatGridFrequency_of_signs

-- Source declaration relocated unchanged to PublicPaperVocabulary: flatGridFrequency_zero_or_signs

-- Source declaration relocated unchanged to PublicPaperVocabulary: flatGridFrequency_measurable

end
end R604
