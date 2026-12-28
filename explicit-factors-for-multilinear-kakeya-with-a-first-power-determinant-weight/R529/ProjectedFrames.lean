module
public import R529.ProjectedDeterminant

@[expose] public section
namespace R529
open Set Finset Matrix
open scoped BigOperators ENNReal Topology InnerProductSpace
noncomputable section
set_option maxHeartbeats 500000

variable {n k:ℕ}

def basisFrame {E:Submodule ℝ (Space n)}(b:OrthonormalBasis (Fin k) ℝ E)(i:Fin k):Space n:=(b i).val

lemma projectedGram_basis {E:Plane n k}(b:OrthonormalBasis (Fin k) ℝ E.val)(u:Fin k→Space n):
    projectedGram E u=frameEntries u (basisFrame b)*(frameEntries u (basisFrame b))ᵀ:=by
  ext i j
  unfold projectedGram Matrix.gram
  rw [Matrix.mul_apply]
  let p:Fin k→E.val:=fun i=>E.val.orthogonalProjectionOnto (u i)
  change inner ℝ (p i) (p j)=∑l:Fin k,inner ℝ (u i) (basisFrame b l)*inner ℝ (u j) (basisFrame b l)
  rw [←b.sum_inner_mul_inner]
  apply Finset.sum_congr rfl
  intro l hl
  have he(t:Fin k):inner ℝ (p t) (b l)=inner ℝ (u t) (basisFrame b l):=by
    change inner ℝ (planeProjection E (u t)) (basisFrame b l)=_
    have H:=E.val.starProjection_inner_eq_zero (u t) (basisFrame b l) (b l).property
    rw [inner_sub_left] at H
    exact (sub_eq_zero.mp H).symm
  rw [he i,real_inner_comm (p j) (b l),he j]

lemma projectedDet_basis {E:Plane n k}(b:OrthonormalBasis (Fin k) ℝ E.val)(u:Fin k→Space n):
    projectedDet E u=|(frameEntries u (basisFrame b)).det|:=by
  rw [projectedDet,projectedGram_basis b,Matrix.det_mul,Matrix.det_transpose,←pow_two,Real.sqrt_sq_eq_abs]

def framePlane (v:Fin k→Space n)(hv:Orthonormal ℝ v):Plane n k:=
  ⟨Submodule.span ℝ (Set.range v),by rw [finrank_span_eq_card hv.linearIndependent,Fintype.card_fin]⟩

def actualFrameBasis (v:Fin k→Space n)(hv:Orthonormal ℝ v):OrthonormalBasis (Fin k) ℝ (framePlane v hv).val:=
  (Module.Basis.span hv.linearIndependent).toOrthonormalBasis (by
    rw [orthonormal_iff_ite]
    intro i j
    change inner ℝ ((Module.Basis.span hv.linearIndependent i).val) ((Module.Basis.span hv.linearIndependent j).val)=_
    rw [Module.Basis.span_apply,Module.Basis.span_apply]
    exact orthonormal_iff_ite.mp hv i j)

set_option backward.isDefEq.respectTransparency false in
lemma actualFrameBasis_val (v:Fin k→Space n)(hv:Orthonormal ℝ v)(i:Fin k):
    basisFrame (actualFrameBasis v hv) i=v i:=by
  let b:=Module.Basis.span hv.linearIndependent
  have hb:Orthonormal ℝ b:=by
    rw [orthonormal_iff_ite]
    intro i j
    change inner ℝ (b i).val (b j).val=_
    dsimp [b]
    rw [Module.Basis.span_apply,Module.Basis.span_apply]
    exact orthonormal_iff_ite.mp hv i j
  have h:=congrFun (Module.Basis.coe_toOrthonormalBasis b hb) i
  change (b.toOrthonormalBasis hb i).val=v i
  rw [h]
  exact congrArg Subtype.val (Module.Basis.span_apply hv.linearIndependent i)

theorem projectedDet_for_orthonormal_frame (v:Fin k→Space n)(hv:Orthonormal ℝ v)(u:Fin k→Space n):
    projectedDet (framePlane v hv) u=|(frameEntries u v).det|:=by
  rw [projectedDet_basis (actualFrameBasis v hv)]
  rw [show basisFrame (actualFrameBasis v hv)=v from funext (actualFrameBasis_val v hv)]

lemma coordinateUnits_orthonormal (n:ℕ):Orthonormal ℝ (coordinateUnit (n:=n)):=by
  change Orthonormal ℝ (fun i:Fin n=>EuclideanSpace.single i (1:ℝ))
  exact EuclideanSpace.orthonormal_single

def coordinatePlane (σ:Fin k↪Fin n):Plane n k:=
  framePlane (coordinateUnit∘σ) ((coordinateUnits_orthonormal n).comp σ σ.injective)

lemma coordinatePlane_det (σ:Fin k↪Fin n)(u:Fin k→Space n):
    projectedDet (coordinatePlane σ) u=|(frameEntries u (coordinateUnit∘σ)).det|:=
  projectedDet_for_orthonormal_frame _ _ _

lemma frameEntries_det_column_expansion (u v:Fin k→Space n):
    (frameEntries u v).det=∑σ:(Fin k→Fin n),(∏j:Fin k,v j (σ j))*
      (frameEntries u (fun j=>coordinateUnit (σ j))).det:=by
  classical
  have hE: (frameEntries u v)ᵀ = fun j=>∑i:Fin n,(v j i)•(fun l=>inner ℝ (u l) (coordinateUnit i)):=by
    ext j l
    change inner ℝ (u l) (v j)=(∑i:Fin n,v j i • fun l=>inner ℝ (u l) (coordinateUnit i)) l
    nth_rw 1 [coordinateUnit_expansion (v j)]
    rw [inner_sum]
    simp [real_inner_smul_right,Finset.sum_apply,Pi.smul_apply]
  rw [←Matrix.det_transpose (frameEntries u v),hE]
  change Matrix.detRowAlternating.toMultilinearMap _=_
  rw [MultilinearMap.map_sum]
  apply Finset.sum_congr rfl
  intro σ hσ
  rw [MultilinearMap.map_smul_univ]
  simp only [smul_eq_mul]
  congr 1
  exact Matrix.det_transpose (frameEntries u (fun j=>coordinateUnit (σ j)))

lemma frame_minor_zero_of_not_injective (u:Fin k→Space n)(σ:Fin k→Fin n)(h:¬Function.Injective σ):
    (frameEntries u (fun j=>coordinateUnit (σ j))).det=0:=by
  unfold Function.Injective at h
  push_neg at h
  obtain ⟨i,j,hij,hne⟩:=h
  exact Matrix.det_zero_of_column_eq hne (fun l=>by simp [frameEntries,hij])

theorem projectedDet_coordinate_dom (E:Plane n k)(u:Fin k→Space n):
    projectedDet E u≤∑σ:Fin k↪Fin n,projectedDet (coordinatePlane σ) u:=by
  classical
  let v:=planeFrame E
  rw [projectedDet_frame,frameEntries_det_column_expansion]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  have h(i:Fin k)(j:Fin n):|v i j|≤1:=by
    have H:=PiLp.norm_apply_le (v i) j
    rw [(planeFrame_orthonormal E).norm_eq_one,Real.norm_eq_abs] at H
    exact H
  let f:(Fin k→Fin n)→ℝ:=fun σ=>|(frameEntries u (fun j=>coordinateUnit (σ j))).det|
  have h0:∑σ:(Fin k→Fin n),|(∏j:Fin k,v j (σ j))*(frameEntries u (fun j=>coordinateUnit (σ j))).det|≤
      ∑σ:(Fin k→Fin n),if Function.Injective σ then f σ else 0:=by
    apply Finset.sum_le_sum
    intro σ hσ
    by_cases hs:Function.Injective σ
    · rw [if_pos hs,abs_mul,abs_prod]
      apply mul_le_of_le_one_left (abs_nonneg _)
      exact Finset.prod_le_one₀ (fun j _=>abs_nonneg _) (fun j _=>h j _)
    · rw [if_neg hs,frame_minor_zero_of_not_injective u σ hs,mul_zero,abs_zero]
  apply h0.trans
  rw [←Finset.sum_filter]
  have hh:∑σ∈(Finset.univ.filter Function.Injective),f σ=∑σ:Fin k↪Fin n,f σ:=by
    apply Finset.sum_bij (fun σ hσ=>⟨σ,(Finset.mem_filter.mp hσ).2⟩)
    · intro σ hs;exact Finset.mem_univ _
    · intro σ τ hs ht h;exact congrArg DFunLike.coe h
    · intro σ hs;exact ⟨σ,Finset.mem_filter.mpr ⟨Finset.mem_univ _,σ.injective⟩,rfl⟩
    · intro σ hs;rfl
  rw [hh]
  simp_rw [coordinatePlane_det]
  rfl

end
end R529
