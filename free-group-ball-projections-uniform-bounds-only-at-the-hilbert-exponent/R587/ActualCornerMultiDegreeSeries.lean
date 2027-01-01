module
public import R587.ActualFiniteNoncommTupleSeries
public import R587.ActualCornerSignMass
@[expose] public section
noncomputable section
namespace R587
open Set Complex
open scoped CStarAlgebra ComplexOrder
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000

theorem finiteDegreeProd_smul {A:Type*}[CStarAlgebra A](V:ℕ→ℕ→A)(c:ℕ→ℕ→ℂ)
    (n:ℕ)(m:Fin n→ℕ):
    finiteDegreeProd (fun i j=>c i j•V i j) n m=(∏i:Fin n,c i.val (m i))•finiteDegreeProd V n m:=by
  induction n with
  | zero=>simp [finiteDegreeProd]
  | succ n ih=>
    rw [finiteDegreeProd,finiteDegreeProd,ih,Fin.prod_univ_castSucc,smul_mul_assoc,mul_smul_comm,smul_smul]
    simp only [Fin.val_castSucc,Fin.val_last]

def actualCornerValCLM {A:Type*}[CStarAlgebra A][PartialOrder A][StarOrderedRing A](Q:TracialProjection A):CornerType Q→L[ℂ]A:=
  LinearMap.mkContinuous
    { toFun:=fun X=>(X:A)
      map_add':=fun _ _=>rfl
      map_smul':=fun _ _=>rfl }
    1 (fun X=>by change ‖(X:A)‖≤1*‖(X:A)‖;rw [one_mul])

namespace PaperGenerator
variable {n k:ℕ}

def paperDegreeScalar (δ:ℝ)(α β:ℕ→ℝ)(m:Fin n→ℕ):ℂ:=
  ∏i:Fin n,cornerWaveNormalizedCoeff δ (α i.val) (β i.val) (m i)

def paperDegreeTotal (m:Fin n→ℕ):ℕ:=∑i:Fin n,m i

def paperDegreeTerm (D:SmallRadialProjection k)(δ:ℝ)(α β:ℕ→ℝ)(t:ℝ)(m:Fin n→ℕ):CornerType (paperProjection n D):=
  (toeplitzPhase t^(paperDegreeTotal m)*paperDegreeScalar δ α β m)•freePrefixProduct (paperDegreePoly D m) n

theorem paperDegreeTerm_hasSum (D:SmallRadialProjection k){δ:ℝ}(hδ:0<δ)(hδ1:δ≤1/16)
    (α β:ℕ→ℝ)(t:ℝ):
    HasSum (paperDegreeTerm D δ α β t)
      (freePrefixProduct (fun i=>cornerWaveOperator (cornerPaperRadial n D i) (cornerSigma ((k:ℝ)⁻¹)) δ (α i) (β i) t) n):=by
  let σ:=cornerSigma ((k:ℝ)⁻¹)
  have hσ:=cornerSigma_nonneg (inv_pos.mpr D.k_pos) (paperCorner_t_lt_one D)
  have hσ1:=cornerSigma_lt_one (inv_pos.mpr D.k_pos) (paperCorner_t_lt_one D)
  let a:=cornerPaperRadial n D
  let V:=fun i j=>cornerWaveOperatorCoeff (a i) σ δ (α i) (β i) j
  let W:=fun i j=>toeplitzPhase t^j•V i j
  let X:=fun i=>cornerWaveOperator (a i) σ δ (α i) (β i) t
  have hSA:∀i<n,Summable (fun j:ℕ=>‖W i j‖):=by
    intro i hi
    have H:=cornerWaveOperatorCoeff_summable (actualCornerRadial_selfadjoint (paperProjection n D) (paperFiniteU n k) ((k:ℝ)⁻¹) i)
      (actual_paper_corner_spectrum D hi) hσ hσ1.le hδ (by linarith) (α i) (β i)
    change Summable (fun j=>‖toeplitzPhase t^j•V i j‖)
    simp only [norm_smul,norm_pow,toeplitzPhase_norm,one_pow,one_mul]
    exact H
  have hX:∀i<n,HasSum (W i) (X i):=by
    intro i hi
    exact cornerWaveOperator_hasSum (actualCornerRadial_selfadjoint (paperProjection n D) (paperFiniteU n k) ((k:ℝ)⁻¹) i)
      (actual_paper_corner_spectrum D hi) hσ hσ1.le hδ (by linarith) (α i) (β i) t
  have H:=finiteDegreeProd_hasSum W X n hSA hX
  have he:∀m:Fin n→ℕ,finiteDegreeProd W n m=paperDegreeTerm D δ α β t m:=by
    intro m
    have hW:W=(fun i j=>(toeplitzPhase t^j*cornerWaveNormalizedCoeff δ (α i) (β i) j)•
        (Polynomial.aeval (a i) (cornerScalarPoly σ j):CornerType (paperProjection n D))) :=by
      funext i j
      unfold W V cornerWaveOperatorCoeff
      rw [smul_smul]
    rw [hW,finiteDegreeProd_smul,Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum,
      paperDegreeTerm,paperDegreeScalar,paperDegreeTotal]
    congr 1
    exact finiteDegreeProd_eq_prefix (fun i j=>(Polynomial.aeval (a i) (cornerScalarPoly σ j):CornerType (paperProjection n D))) m le_rfl
  rw [show finiteDegreeProd W n=paperDegreeTerm D δ α β t from funext he] at H
  exact H

theorem paperDegreeTerm_abs (D:SmallRadialProjection k){δ:ℝ}(hδ:0<δ)(hδ1:δ≤1/16)
    (α β:ℕ→ℝ)(t:ℝ):
    Summable (fun m:Fin n→ℕ=>‖paperDegreeTerm D δ α β t m‖):=by
  -- The actual finite product series above is absolutely convergent, not merely weakly convergent.
  let σ:=cornerSigma ((k:ℝ)⁻¹)
  have hσ:=cornerSigma_nonneg (inv_pos.mpr D.k_pos) (paperCorner_t_lt_one D)
  have hσ1:=cornerSigma_lt_one (inv_pos.mpr D.k_pos) (paperCorner_t_lt_one D)
  let a:=cornerPaperRadial n D
  let V:=fun i j=>cornerWaveOperatorCoeff (a i) σ δ (α i) (β i) j
  let W:=fun i j=>toeplitzPhase t^j•V i j
  have hSA:∀i<n,Summable (fun j:ℕ=>‖W i j‖):=by
    intro i hi
    have H:=cornerWaveOperatorCoeff_summable (actualCornerRadial_selfadjoint (paperProjection n D) (paperFiniteU n k) ((k:ℝ)⁻¹) i)
      (actual_paper_corner_spectrum D hi) hσ hσ1.le hδ (by linarith) (α i) (β i)
    change Summable (fun j=>‖toeplitzPhase t^j•V i j‖)
    simp only [norm_smul,norm_pow,toeplitzPhase_norm,one_pow,one_mul]
    exact H
  have H:=finiteDegreeProd_abs W n hSA
  have he:∀m:Fin n→ℕ,finiteDegreeProd W n m=paperDegreeTerm D δ α β t m:=by
    intro m
    have hW:W=(fun i j=>(toeplitzPhase t^j*cornerWaveNormalizedCoeff δ (α i) (β i) j)•
        (Polynomial.aeval (a i) (cornerScalarPoly σ j):CornerType (paperProjection n D))) :=by
      funext i j
      unfold W V cornerWaveOperatorCoeff
      rw [smul_smul]
    rw [hW,finiteDegreeProd_smul,Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum,
      paperDegreeTerm,paperDegreeScalar,paperDegreeTotal]
    congr 1
    exact finiteDegreeProd_eq_prefix (fun i j=>(Polynomial.aeval (a i) (cornerScalarPoly σ j):CornerType (paperProjection n D))) m le_rfl
  simpa only [he] using H

end PaperGenerator
end R587
