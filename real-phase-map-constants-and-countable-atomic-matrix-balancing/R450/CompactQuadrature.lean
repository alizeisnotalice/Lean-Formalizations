module

public import R450.HaarExactMean

@[expose] public section
namespace R450
open Matrix Set Filter MeasureTheory ProbabilityTheory TopologicalSpace Finset Metric
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder Topology Kronecker NNReal ENNReal InnerProductSpace
noncomputable section
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 250000
set_option linter.unusedSectionVars false

variable {Z F:Type*}[TopologicalSpace Z][CompactSpace Z][MeasurableSpace Z][BorelSpace Z]
  [PseudoMetricSpace F]

-- Finite first-cell partition construction from the previously checked
-- R369 sphere quadrature, generalized to arbitrary continuous compact images.
lemma quadrature_cover (A:Z→F)(hA:Continuous A) {δ:ℝ} (hδ:0<δ):
    ∃ n:ℕ,∃ c:Fin n→Z,∀ u:Z,∃ i,dist (A u) (A (c i))<δ:=by
  classical
  have hC:IsCompact (univ:Set (Z)):=by
    exact isCompact_univ
  let B:=fun z:Z=>A ⁻¹' ball (A z) δ
  have hB (z:Z):IsOpen (B z):=isOpen_ball.preimage hA
  have hCov:(univ:Set (Z))⊆⋃ z,B z:=by
    intro u _
    exact mem_iUnion.mpr ⟨u,by change dist (A u) (A u)<δ;rw [dist_self];exact hδ⟩
  obtain ⟨s,hs⟩:=hC.elim_finite_subcover B hB hCov
  let e:=Fintype.equivFin (↥s)
  refine ⟨Fintype.card (↥s),fun i=>(e.symm i).1,?_⟩
  intro u
  obtain ⟨z,hz'⟩:=mem_iUnion.mp (hs (mem_univ u))
  obtain ⟨hz,hu⟩:=mem_iUnion.mp hz'
  refine ⟨e ⟨z,hz⟩,?_⟩
  change dist (A u) (A (e.symm (e ⟨z,hz⟩)).1)<δ
  rw [e.symm_apply_apply]
  exact hu

def quadCell {n:ℕ} {A:Z→F} (c:Fin n→Z) (δ:ℝ) (i:Fin n):Set (Z):=
  {u|dist (A u) (A (c i))<δ ∧ ∀ j:Fin n,j < i→δ≤dist (A u) (A (c j))}

lemma quadCell_measurable {n:ℕ} (A:Z→F)(hA:Continuous A) (c:Fin n→Z) (δ:ℝ) (i:Fin n):
    MeasurableSet (quadCell (A:=A) c δ i):=by
  have he:quadCell (A:=A) c δ i=
      {u|dist (A u) (A (c i))<δ} ∩ ⋂ j:Fin n,⋂ (_:j < i),{u|δ≤dist (A u) (A (c j))}:=by
    ext u;simp [quadCell,mem_iInter]
  rw [he]
  apply MeasurableSet.inter
  · exact measurableSet_lt (hA.dist continuous_const).measurable measurable_const
  · exact MeasurableSet.iInter (fun j=>MeasurableSet.iInter (fun _=>measurableSet_le measurable_const (hA.dist continuous_const).measurable))

lemma quadCell_disjoint {n:ℕ} (A:Z→F)(hA:Continuous A) (c:Fin n→Z) (δ:ℝ):
    Pairwise (fun i j=>Disjoint (quadCell (A:=A) c δ i) (quadCell (A:=A) c δ j)):=by
  intro i j hij
  rw [Set.disjoint_left]
  intro u hi hj
  rcases lt_or_gt_of_ne hij with h|h
  · exact (not_lt_of_ge (hj.2 i h)) hi.1
  · exact (not_lt_of_ge (hi.2 j h)) hj.1

lemma quadCell_cover {n:ℕ} (A:Z→F)(hA:Continuous A) (c:Fin n→Z) {δ:ℝ}
    (hC:∀ u:Z,∃ i,dist (A u) (A (c i))<δ):
    (⋃ i:Fin n,quadCell (A:=A) c δ i)=univ:=by
  classical
  apply Set.eq_univ_of_forall
  intro u
  let s:Finset (Fin n):=univ.filter (fun i=>dist (A u) (A (c i))<δ)
  have hs:s.Nonempty:=by obtain ⟨i,hi⟩:=hC u;exact ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  let i:=s.min' hs
  have hi:i∈s:=min'_mem _ _
  refine mem_iUnion.mpr ⟨i,?_⟩
  change dist (A u) (A (c i))<δ ∧ ∀ j:Fin n,j < i→δ≤dist (A u) (A (c j))
  refine ⟨(mem_filter.mp hi).2,?_⟩
  intro j hj
  by_contra! h
  have hj':j∈s:=mem_filter.mpr ⟨mem_univ j,h⟩
  exact (not_le_of_gt hj) (min'_le s j hj')

lemma quadCell_integral (μ:Measure Z) {n:ℕ} (A:Z→F)(hA:Continuous A) (c:Fin n→Z) {δ:ℝ}
    (hC:∀ u:Z,∃ i,dist (A u) (A (c i))<δ)
    {g:Z→ℝ} (hg:Integrable g μ):
    (∫ u,g u ∂μ)=∑ i:Fin n,∫ u in quadCell (A:=A) c δ i,g u ∂μ:=by
  have H:=integral_iUnion (quadCell_measurable A hA c δ) (quadCell_disjoint A hA c δ) hg.integrableOn
  rw [quadCell_cover A hA c hC,Measure.restrict_univ,tsum_fintype] at H
  exact H


theorem compact_quadrature (μ:Measure Z)[IsProbabilityMeasure μ](A:Z→F)(hA:Continuous A)
    {δ:ℝ}(hδ:0<δ):
    ∃ n:ℕ,∃ c:Fin n→Z,∃ w:Fin n→ℝ,(∀i,0 ≤ w i) ∧ (∑i,w i)=1 ∧
      ∀g:F→ℝ,Integrable (fun z=>g (A z)) μ →
      (∀i:Fin n,∀z:Z,dist (A z) (A (c i))< δ → g (A (c i))≤ g (A z)+δ) →
        (∑i,w i*g (A (c i)))≤(∫z,g (A z) ∂μ)+δ:=by
  obtain ⟨n,c,hC⟩:=quadrature_cover A hA hδ
  let S:=quadCell (A:=A) c δ
  let w:=fun i:Fin n=>μ.real (S i)
  have hw:∀i,0 ≤ w i:=fun _=>ENNReal.toReal_nonneg
  have hws:(∑i,w i)=1:=by
    have H:=quadCell_integral μ A hA c hC (g:=fun _=>1) (integrable_const _)
    simpa [w,S,setIntegral_const,Measure.real,smul_eq_mul] using H.symm
  refine ⟨n,c,w,hw,hws,?_⟩
  intro g hg hb
  let G:=fun z:Z=>g (A z)+δ
  have hG:Integrable G μ:=hg.add (integrable_const _)
  have hbound (i:Fin n):w i*g (A (c i))≤∫z in S i,G z ∂μ:=by
    have H:=setIntegral_mono_on (integrable_const (g (A (c i)))).integrableOn hG.integrableOn
      (quadCell_measurable A hA c δ i) (fun z hz=>hb i z hz.1)
    simpa [setIntegral_const,w,smul_eq_mul] using H
  calc
    _≤∑i,∫z in S i,G z ∂μ:=Finset.sum_le_sum fun i _=>hbound i
    _=∫z,G z ∂μ:=(quadCell_integral μ A hA c hC hG).symm
    _=_:=by rw [integral_add hg (integrable_const _)];simp

end
end R450
