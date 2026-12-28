module

public import R543.ActualGramDet

@[expose] public section

namespace R543.Actual

open MeasureTheory Set Metric R543.GroupedConvolution InnerProductSpace
open scoped ENNReal RealInnerProductSpace Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 7000000

theorem columnMap_apply_sum {d:ℕ}(f:Fin d→EVec d)(x:EVec d):
    columnMap f x=∑i,x i•f i :=by
  let b:=EuclideanSpace.basisFun (Fin d) ℝ
  have hRep:x=∑i,x i•b i:=by
    have hh:=b.sum_repr x
    simpa [b,EuclideanSpace.basisFun_repr] using hh.symm
  conv_lhs => arg 2;rw [hRep]
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [map_smul]
  change x j•columnMap f (EuclideanSpace.basisFun (Fin d) ℝ j)=x j•f j
  rw [columnMap_basis]

theorem columnMap_norm_bound {d:ℕ}(f:Fin d→EVec d){C:ℝ}(hC:0≤C)(hf:∀i,‖f i‖≤C):
    ‖columnMap f‖≤(d:ℝ)*C :=by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  rw [columnMap_apply_sum]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑i:Fin d,‖x‖*C :=by
      apply Finset.sum_le_sum
      intro i hi
      rw [norm_smul]
      exact mul_le_mul (PiLp.norm_apply_le x i) (hf i) (norm_nonneg _) (norm_nonneg _)
    _ = (d:ℝ)*C*‖x‖:=by simp [Finset.sum_const,nsmul_eq_mul];ring

theorem basisDet_Hadamard {d:ℕ}(f:Fin d→EVec d):
    |(EuclideanSpace.basisFun (Fin d) ℝ).toBasis.det f|≤∏i,‖f i‖ :=by
  let b:=EuclideanSpace.basisFun (Fin d) ℝ
  letI:Fact (Module.finrank ℝ (EVec d)=d):=⟨by simp⟩
  rw [←b.toBasis.orientation.volumeForm_robust' b f]
  exact b.toBasis.orientation.abs_volumeForm_apply_le f

/-- Actual invertible column map, obtained from its positive determinant. -/
def columnEquiv {d:ℕ}(f:Fin d→EVec d)
    (hdet:LinearMap.det (columnMap f).toLinearMap≠0):EVec d ≃L[ℝ] EVec d :=by
  let b:=(EuclideanSpace.basisFun (Fin d) ℝ).toBasis
  have h:IsUnit ((LinearMap.toMatrix b b (columnMap f).toLinearMap).det):=by
    rw [LinearMap.det_toMatrix];exact isUnit_iff_ne_zero.mpr hdet
  exact (LinearEquiv.ofIsUnitDet h).toContinuousLinearEquiv

theorem columnEquiv_coe {d:ℕ}(f:Fin d→EVec d)
    (hdet:LinearMap.det (columnMap f).toLinearMap≠0):
    (columnEquiv f hdet).toContinuousLinearMap=columnMap f :=by
  apply ContinuousLinearMap.ext
  intro x
  unfold columnEquiv
  let b:=(EuclideanSpace.basisFun (Fin d) ℝ).toBasis
  have h:IsUnit ((LinearMap.toMatrix b b (columnMap f).toLinearMap).det):=by
    rw [LinearMap.det_toMatrix];exact isUnit_iff_ne_zero.mpr hdet
  exact congrArg (fun L:EVec d →ₗ[ℝ] EVec d=>L x) (LinearEquiv.coe_ofIsUnitDet h)

/-- Exact Cramer identity using the genuine physical linear inverse. -/
theorem columnEquiv_cramer {d:ℕ}(f:Fin d→EVec d)(hdet:LinearMap.det (columnMap f).toLinearMap≠0)
    (i:Fin d)(x:EVec d):
    (LinearMap.det (columnMap f).toLinearMap)*(columnEquiv f hdet).symm x i =
      (EuclideanSpace.basisFun (Fin d) ℝ).toBasis.det (Function.update f i x) :=by
  let b₀:=(EuclideanSpace.basisFun (Fin d) ℝ).toBasis
  let b:=b₀.map (columnEquiv f hdet).toLinearEquiv
  have he:(b:Fin d→EVec d)=f:=by
    funext j
    rw [Module.Basis.map_apply]
    change (columnEquiv f hdet).toContinuousLinearMap (b₀ j)=_
    rw [columnEquiv_coe]
    exact columnMap_basis f j
  have hli:LinearIndependent ℝ f:=by rw [←he];exact b.linearIndependent
  have hsp:⊤≤Submodule.span ℝ (Set.range f):=by rw [←he,b.span_eq]
  have hB:Module.Basis.mk hli hsp=b:=by
    ext j l
    simpa only [Module.Basis.coe_mk] using congrArg (fun y:EVec d=>y l) (congrFun he j).symm
  have hC:=Module.Basis.det_smul_mk_coord_eq_det_update b₀ hli hsp i
  have hcx:=congrFun (congrArg DFunLike.coe hC) x
  rw [hB] at hcx
  rw [columnMap_det]
  change b₀.det f * (columnEquiv f hdet).symm x i = _
  have hx:b.coord i x=(columnEquiv f hdet).symm x i:=by
    simp [b,b₀,Module.Basis.coord_apply,EuclideanSpace.basisFun_repr]
  rw [←hx]
  exact hcx

theorem columnEquiv_inverse_coordinate {d:ℕ}(hd:0<d)(f:Fin d→EVec d)
    {u C:ℝ}(hu:0<u)(hC:0≤C)(hf:∀i,‖f i‖≤C)
    (hdet:u≤|LinearMap.det (columnMap f).toLinearMap|)
    (hne:LinearMap.det (columnMap f).toLinearMap≠0)(i:Fin d)(x:EVec d):
    |(columnEquiv f hne).symm x i|≤C^(d-1)*‖x‖/u :=by
  have hEq:=congrArg abs (columnEquiv_cramer f hne i x)
  rw [abs_mul] at hEq
  have hH:=basisDet_Hadamard (Function.update f i x)
  have hP: (∏j:Fin d,‖Function.update f i x j‖)≤C^(d-1)*‖x‖ :=by
    rw [←Finset.prod_erase_mul _ _ (Finset.mem_univ i),Function.update_self]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    calc
      _ ≤ ∏j∈Finset.univ.erase i,C:=Finset.prod_le_prod₀ (fun _ _=>norm_nonneg _) (fun j hj=>by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)];exact hf j)
      _ = _ :=by simp [Finset.card_erase_of_mem (Finset.mem_univ i)]
  apply (le_div_iff₀ hu).mpr
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_right hdet (abs_nonneg _)).trans (hEq.trans_le (hH.trans hP))

theorem columnEquiv_inverse_bound {d:ℕ}(hd:0<d)(f:Fin d→EVec d)
    {u C:ℝ}(hu:0<u)(hC:0≤C)(hf:∀i,‖f i‖≤C)
    (hdet:u≤|LinearMap.det (columnMap f).toLinearMap|)
    (hne:LinearMap.det (columnMap f).toLinearMap≠0):
    ‖(columnEquiv f hne).symm.toContinuousLinearMap‖≤(d:ℝ)*C^(d-1)/u :=by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  let b:=EuclideanSpace.basisFun (Fin d) ℝ
  let y:=(columnEquiv f hne).symm x
  change ‖y‖≤_
  have hRep:y=∑i,y i•b i:=by simpa [b,EuclideanSpace.basisFun_repr] using (b.sum_repr y).symm
  rw [hRep]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑i:Fin d,C^(d-1)*‖x‖/u:=by
      apply Finset.sum_le_sum
      intro i hi
      rw [norm_smul,b.orthonormal.1 i,mul_one,Real.norm_eq_abs]
      exact columnEquiv_inverse_coordinate hd f hu hC hf hdet hne i x
    _ = _ :=by simp [Finset.sum_const,nsmul_eq_mul];ring

end
end R543.Actual
