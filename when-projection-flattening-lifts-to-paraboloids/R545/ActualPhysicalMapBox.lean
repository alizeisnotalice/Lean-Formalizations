module
public import R545.ActualGoodBoxes
public import R545.ActualFiniteMapDirectional

@[expose] public section
namespace R545.Actual
open MeasureTheory Set Metric R543.Actual R543.GroupedConvolution
open scoped ENNReal NNReal Classical BigOperators Pointwise Topology RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 7000000

def sampleDerivativeMatrix {d n b:ℕ}(DF:EVec d → EVec d→L[ℝ] EVec n)
    (x:Fin b → EVec d):Matrix (Fin n) (Fin b×Fin d) ℝ:=
  fun i k=>DF (x k.1) (EuclideanSpace.basisFun (Fin d) ℝ k.2) i

theorem sampleDerivativeMatrix_block {d n b:ℕ}(DF:EVec d → EVec d→L[ℝ] EVec n)
    (x:Fin b → EVec d) (j:Fin b):
    actualMatrixCLM (matrixBlock (sampleDerivativeMatrix DF x) j)=DF (x j):=by
  apply ContinuousLinearMap.coe_injective
  apply (EuclideanSpace.basisFun (Fin d) ℝ).toBasis.ext
  intro k
  change actualMatrixCLM (matrixBlock (sampleDerivativeMatrix DF x) j) (EuclideanSpace.basisFun (Fin d) ℝ k)=
    DF (x j) (EuclideanSpace.basisFun (Fin d) ℝ k)
  rw[actualMatrixCLM_col]
  ext i
  rfl

theorem sampleDerivativeMatrix_row_bound {d n b:ℕ}(DF:EVec d → EVec d→L[ℝ] EVec n)
    (x:Fin b → EVec d){M:ℝ}(hM:1 ≤ M) (hb:0 < b) (hd:0 < d) (hDF:∀j,‖DF (x j)‖ ≤ M)
    (i:Fin n):
    ‖actualRow (sampleDerivativeMatrix DF x) i‖ ≤ (b:ℝ)*d*M:=by
  let y:=actualRow (sampleDerivativeMatrix DF x) i
  have hCoord (k:Fin b×Fin d):|y k| ≤ M:=by
    have he:‖EuclideanSpace.basisFun (Fin d) ℝ k.2‖=1:=
      (EuclideanSpace.basisFun (Fin d) ℝ).orthonormal.norm_eq_one _
    calc
      _  ≤  ‖DF (x k.1) (EuclideanSpace.basisFun (Fin d) ℝ k.2)‖:=by
        simpa [y,actualRow,sampleDerivativeMatrix,Matrix.row,Real.norm_eq_abs] using
          PiLp.norm_apply_le (DF (x k.1) (EuclideanSpace.basisFun (Fin d) ℝ k.2)) i
      _  ≤  ‖DF (x k.1)‖*‖EuclideanSpace.basisFun (Fin d) ℝ k.2‖:=(DF (x k.1)).le_opNorm _
      _  ≤  M:=by rw[he,mul_one];exact hDF _
  have hSq:‖y‖^2 ≤ (b:ℝ)*d*M^2:=by
    rw[EuclideanSpace.real_norm_sq_eq]
    calc
      _  ≤  ∑_k:Fin b×Fin d,M^2:=Finset.sum_le_sum fun k _=>by
        simpa[sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hCoord k) 2
      _ = _:=by simp[Fintype.card_prod] <;> ring
  have hb':1 ≤ (b:ℝ):=by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hb.ne'
  have hd':1 ≤ (d:ℝ):=by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hd.ne'
  have hbd:1 ≤ (b:ℝ)*d:=by nlinarith
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  exact hSq.trans (by nlinarith [mul_nonneg (show 0 ≤ ((b:ℝ)*d)^2-(b:ℝ)*d by nlinarith) (sq_nonneg M)])

structure PhysicalMapBox {d n b:ℕ}(F:EVec d → EVec n)
    (p:Fin b → EVec d) (r u N I:ℝ) (ell:NNReal) where
  L:EVec n≃L[ℝ] EVec n
  P:Fin b → EVec d→L[ℝ] EVec n
  E:Fin b → EVec d → EVec n
  shift:EVec n
  normalized:normalizedBlocks P
  lip:∀i x y,dist (E i x) (E i y) ≤ (ell:ℝ)/(2*Real.sqrt (b:ℝ))*dist x y
  normBound:‖L.toContinuousLinearMap‖ ≤ N
  inverseBound:‖L.symm.toContinuousLinearMap‖ ≤ I/u
  detBound:u/(Nat.factorial n:ℝ) ≤ |LinearMap.det L.toContinuousLinearMap.toLinearMap|
  agrees:∀x:Fin b → EVec d,(∀i,x i∈ball (p i) r) → 
    mapSum F x=shift+L (blockSum P E x)

theorem actual_physical_map_box {d n b:ℕ}(hd:0 < d) (hn:0 < n) (hb:0 < b)
    (F:EVec d → EVec n) (DF:EVec d → EVec d→L[ℝ] EVec n) (p:Fin b → EVec d)
    {M B r u:ℝ}(hM:1 ≤ M) (hB:0 ≤ B) (hr:0 < r) (hu:0 < u)
    (hDF:∀i,‖DF (p i)‖ ≤ M)
    (hDer:∀i x,x∈ball (p i) r → HasFDerivAt F (DF x) x)
    (hVar:∀i x,x∈ball (p i) r → ‖DF x-DF (p i)‖ ≤ B*r)
    (j:Fin n → Fin b×Fin d) (hDet:u ≤ |(actualMinor (sampleDerivativeMatrix DF p) j).det|)
    (ell:NNReal)
    (hSmall:(lipschitzExtensionConstant (EVec n):ℝ)*
      ((n:ℝ)*((n:ℝ)*((b:ℝ)*d*M))^(n-1)*(Nat.factorial n:ℝ)/u)*B*r ≤ (ell:ℝ)/(2*Real.sqrt (b:ℝ))):
    Nonempty (PhysicalMapBox F p r u ((n:ℝ)^2*((b:ℝ)*d*M))
      ((n:ℝ)*((n:ℝ)*((b:ℝ)*d*M))^(n-1)*(Nat.factorial n:ℝ)) ell):=by
  let A:=sampleDerivativeMatrix DF p
  obtain ⟨W⟩:=actual_row_normalization hn A j (show 0 ≤ (b:ℝ)*d*M by positivity) hu
    (sampleDerivativeMatrix_row_bound DF p hM hb hd hDF) hDet
  have hFact (i:Fin b) (x:EVec d):DF (p i) x=W.L (W.P i x):=by
    rw[←sampleDerivativeMatrix_block DF p i]
    exact W.factor i x
  obtain ⟨E,hLip,hEq⟩:=actual_good_block_extensions F DF p hr hB hDer hVar W.L W.P hFact
  refine ⟨⟨W.L,W.P,E,∑i,(F (p i)-DF (p i) (p i)),W.normalized,?_,
    W.upper,W.inverseUpper,W.determinant,?_⟩⟩
  · intro i x y
    refine (hLip i x y).trans (mul_le_mul_of_nonneg_right ?_ dist_nonneg)
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left W.inverseUpper (by positivity)) hB) hr.le).trans hSmall
  · exact hEq

end
end R545.Actual
