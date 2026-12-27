module

public import R543.ActualGroupedPrinciple
public import Mathlib.Analysis.InnerProductSpace.Orientation
public import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho

@[expose] public section

namespace R543.Actual

open MeasureTheory Set Metric R543.GroupedConvolution InnerProductSpace
open scoped ENNReal RealInnerProductSpace Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 7000000

def columnMap {d:ℕ}(f:Fin d→EVec d):EVec d →L[ℝ] EVec d :=
  ((EuclideanSpace.basisFun (Fin d) ℝ).toBasis.constr ℝ f).toContinuousLinearMap

theorem columnMap_basis {d:ℕ}(f:Fin d→EVec d)(i:Fin d):
    columnMap f (EuclideanSpace.basisFun (Fin d) ℝ i)=f i := by
  unfold columnMap
  exact Module.Basis.constr_basis (EuclideanSpace.basisFun (Fin d) ℝ).toBasis ℝ f i

theorem columnMap_det {d:ℕ}(f:Fin d→EVec d):
    LinearMap.det (columnMap f).toLinearMap=(EuclideanSpace.basisFun (Fin d) ℝ).toBasis.det f := by
  unfold columnMap
  rw [←LinearMap.det_toMatrix ((EuclideanSpace.basisFun (Fin d) ℝ).toBasis),Module.Basis.det_apply]
  congr
  ext i j
  rw [LinearMap.toMatrix_apply,Module.Basis.toMatrix_apply]
  simp

theorem gram_residual_inner {d:ℕ}(f:Fin d→EVec d)(i:Fin d):
    ⟪gramSchmidt ℝ f i,f i⟫=‖gramSchmidt ℝ f i‖^2 := by
  have he:=congrArg (fun x:EVec d=>⟪gramSchmidt ℝ f i,x⟫) (gramSchmidt_def'' ℝ f i)
  rw [he,inner_add_right,inner_sum]
  simp only [RCLike.ofReal_real_eq_id,id_eq]
  have hz:∑j∈Finset.Iio i,
      ⟪gramSchmidt ℝ f i,(⟪gramSchmidt ℝ f j,f i⟫/(‖gramSchmidt ℝ f j‖)^2)•gramSchmidt ℝ f j⟫=0:=by
    apply Finset.sum_eq_zero
    intro j hj
    rw [real_inner_smul_right,gramSchmidt_orthogonal ℝ f (Finset.mem_Iio.mp hj).ne',mul_zero]
  rw [hz,add_zero,real_inner_self_eq_norm_sq]

/-- Actual Gram-Schmidt determinant product whenever all residuals are
nonzero. The background coordinate map is the literal physical linear map. -/
theorem columnMap_det_lower {d:ℕ}(f:Fin d→EVec d){s:ℝ}(hs:0<s)
    (h:∀i,s≤‖gramSchmidt ℝ f i‖):
    s^d≤|LinearMap.det (columnMap f).toLinearMap| := by
  let b₀:=EuclideanSpace.basisFun (Fin d) ℝ
  let hdim:Module.finrank ℝ (EVec d)=Fintype.card (Fin d):=by simp
  let b:=gramSchmidtOrthonormalBasis hdim f
  letI:Fact (Module.finrank ℝ (EVec d)=d):=⟨by simp⟩
  have he:|b₀.toBasis.det f|=|b.toBasis.det f| :=by
    rw [←b₀.toBasis.orientation.volumeForm_robust' b₀ f,←b₀.toBasis.orientation.volumeForm_robust' b f]
  rw [columnMap_det,he,show b.toBasis.det f=∏i,⟪b i,f i⟫ from gramSchmidtOrthonormalBasis_det hdim f]
  have hh (i:Fin d):⟪b i,f i⟫=‖gramSchmidt ℝ f i‖ :=by
    have hn:0<‖gramSchmidt ℝ f i‖:=hs.trans_le (h i)
    have hne:gramSchmidtNormed ℝ f i≠0:=by
      unfold gramSchmidtNormed
      exact smul_ne_zero (inv_ne_zero hn.ne') (norm_pos_iff.mp hn)
    rw [show b i=gramSchmidtNormed ℝ f i from gramSchmidtOrthonormalBasis_apply hdim hne,
        gramSchmidtNormed,real_inner_smul_left,gram_residual_inner]
    simp only [RCLike.ofReal_real_eq_id,id_eq]
    field_simp [hn.ne']
  simp_rw [hh]
  rw [abs_of_nonneg (Finset.prod_nonneg fun i _=>norm_nonneg _)]
  simpa using (Finset.prod_le_prod₀ (s:=Finset.univ) (fun i _=>hs.le) (fun i _=>h i))

theorem gramSchmidt_measurable {d:ℕ}{X:Type*}[MeasurableSpace X](f:X→Fin d→EVec d)
    (hf:∀i,Measurable (fun x=>f x i))(i:Fin d):
    Measurable (fun x=>gramSchmidt ℝ (f x) i) := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    have hEq:(fun x=>gramSchmidt ℝ (f x) i)=fun x=>f x i-∑j∈Finset.Iio i,
        (⟪gramSchmidt ℝ (f x) j,f x i⟫/(‖gramSchmidt ℝ (f x) j‖)^2)•gramSchmidt ℝ (f x) j :=by
      funext x
      symm
      exact sub_eq_of_eq_add (gramSchmidt_def'' ℝ (f x) i)
    rw [hEq]
    apply (hf i).sub
    apply Finset.measurable_sum
    intro j hj
    have hjM:=ih j (Finset.mem_Iio.mp hj)
    exact ((hjM.inner (hf i)).div (hjM.norm.pow_const 2)).smul hjM

/-- Orthogonal to all other d-1 vectors, with no measurable choice
hypothesis: this normal is selected separately on a fixed Fubini slice. -/
theorem unit_normal_to_other {n:ℕ}(f:Fin n→EVec (n+1)):
    ∃θ:EVec (n+1),‖θ‖=1 ∧ ∀j,⟪θ,f j⟫=0 := by
  let K:=Submodule.span ℝ (Set.range f)
  have hK:Module.finrank ℝ K≤n:=by
    exact (finrank_span_le_card (Set.range f)).trans (by
      rw [Set.toFinset_card];exact (Fintype.card_range_le f).trans (by simp))
  have hdim:=K.finrank_add_finrank_orthogonal
  have hp:0<Module.finrank ℝ Kᗮ:=by rw [finrank_euclideanSpace_fin] at hdim;omega
  obtain ⟨w,hw⟩:=Module.finrank_pos_iff_exists_ne_zero.mp hp
  let z:EVec (n+1):=w
  have hz:z≠0:=fun hh=>hw (Subtype.ext hh)
  let θ:=‖z‖⁻¹•z
  have hn:‖θ‖=1:=by unfold θ;rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)]
  refine ⟨θ,hn,?_⟩
  intro j
  have hOr:θ∈Kᗮ:=Submodule.smul_mem _ _ w.property
  exact Submodule.inner_left_of_mem_orthogonal (Submodule.subset_span (Set.mem_range_self j)) hOr

theorem gram_residual_normal {d:ℕ}(f:Fin d→EVec d)(i:Fin d)(θ:EVec d)(hθ:‖θ‖=1)
    (hOr:∀j,j < i →⟪θ,f j⟫=0):
    |⟪θ,f i⟫|≤‖gramSchmidt ℝ f i‖ := by
  have hK:θ∈(Submodule.span ℝ (f '' Iio i))ᗮ:=by
    rw [Submodule.mem_orthogonal']
    intro z hz
    exact Submodule.span_induction (p:=fun z _=>⟪θ,z⟫=0)
      (fun z hz=>by obtain ⟨j,hj,rfl⟩:=hz;exact hOr j hj)
      (by simp) (fun x y _ _ hx hy=>by simp [inner_add_right,hx,hy])
      (fun a x _ hx=>by simp [real_inner_smul_right,hx]) hz
  have hTerm (j:Fin d)(hj:j∈Finset.Iio i):⟪θ,gramSchmidt ℝ f j⟫=0:=by
    have hm:gramSchmidt ℝ f j∈Submodule.span ℝ (f '' Iio i):=by
      rw [←span_gramSchmidt_Iio ℝ f i]
      exact Submodule.subset_span ⟨j,Finset.mem_Iio.mp hj,rfl⟩
    exact Submodule.inner_left_of_mem_orthogonal hm hK
  have he:=congrArg (fun x:EVec d=>⟪θ,x⟫) (gramSchmidt_def'' ℝ f i)
  rw [he,inner_add_right,inner_sum]
  simp only [RCLike.ofReal_real_eq_id,id_eq]
  have hz:∑j∈Finset.Iio i,
    ⟪θ,(⟪gramSchmidt ℝ f j,f i⟫/(‖gramSchmidt ℝ f j‖)^2)•gramSchmidt ℝ f j⟫=0:=by
    apply Finset.sum_eq_zero
    intro j hj
    rw [real_inner_smul_right,hTerm j hj,mul_zero]
  rw [hz,add_zero]
  simpa [hθ] using abs_real_inner_le_norm θ (gramSchmidt ℝ f i)

end
end R543.Actual
