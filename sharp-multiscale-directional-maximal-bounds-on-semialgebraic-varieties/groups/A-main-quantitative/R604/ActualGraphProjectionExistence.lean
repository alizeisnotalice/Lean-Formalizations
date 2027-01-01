module
public import R604.ActualPlaneGraphMeasure

@[expose] public section
namespace R604
open Set Matrix MeasureTheory
open scoped Classical InnerProductSpace ENNReal
noncomputable section
set_option maxHeartbeats 1000000

theorem actual_graph_projection_exists {n d:ℕ}(e:Fin d↪Fin n)
    (J:Matrix (Fin n) (Fin d) ℝ)(hE:J.submatrix e id=1)(hB:∀i j,|J i j|≤1):
    ∃P:PlaneMatrix n,IsPlaneProjection d P∧ActualPlaneGraphChart P e J:=by
  let G:=J.transpose*J
  have hInj:Function.Injective (actualGraphLinear J):=by
    intro t u h
    have hh:=congrArg (coordinateProjection e) h
    have hR:∀v:Ambient d,coordinateProjection e (actualGraphLinear J v)=v:=by
      intro v;ext i
      change actualGraphLinear J v (e i)=v i
      rw [actualGraphLinear_coord]
      have H:∀j:Fin d,J (e i) j=(1:Matrix (Fin d) (Fin d) ℝ) i j:=fun j=>congrFun (congrFun hE i) j
      simp_rw [H]
      simp [Matrix.one_apply]
    rw [hR,hR] at hh
    exact hh
  have hND:(actualGraphLinear J).toLinearMap.normDet≠0:=
    fun h=>(LinearMap.normDet_eq_zero_iff_ker_ne_bot.mp h) (LinearMap.ker_eq_bot.mpr hInj)
  have hEq:=LinearMap.normDet_sq_eq_det_gram (actualGraphLinear J).toLinearMap (EuclideanSpace.basisFun (Fin d) ℝ)
  have hV:(fun i:Fin d=>(actualGraphLinear J).toLinearMap (EuclideanSpace.basisFun (Fin d) ℝ i))=actualGraphVectors J:=by
    funext i;rw [EuclideanSpace.basisFun_apply];exact actualGraphLinear_single J i
  rw [hV] at hEq
  have hGram:Matrix.gram ℝ (actualGraphVectors J)=G:=by
    ext i j
    change ⟪actualGraphVectors J i,actualGraphVectors J j⟫_ℝ=(J.transpose*J) i j
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct,actualGraphVectors,Matrix.mul_apply,mul_comm]
  rw [hGram] at hEq
  have hG:G.det≠0:=by
    rw [←hEq]
    exact_mod_cast pow_ne_zero 2 hND
  have hUG:IsUnit G.det:=isUnit_iff_ne_zero.mpr hG
  have hGT:G.transpose=G:=by simp [G,Matrix.transpose_mul]
  have hInvT:G⁻¹.transpose=G⁻¹:=by rw [Matrix.transpose_nonsing_inv,hGT]
  let P:PlaneMatrix n:=J*G⁻¹*J.transpose
  have hPJ:P*J=J:=by
    simp only [P,Matrix.mul_assoc,←show G=J.transpose*J from rfl,Matrix.nonsing_inv_mul G hUG,Matrix.mul_one]
  have hSym:P.transpose=P:=by simp only [P,Matrix.transpose_mul,Matrix.transpose_transpose,hInvT,Matrix.mul_assoc]
  have hId:P*P=P:=by
    change P*(J*G⁻¹*J.transpose)=P
    rw [←Matrix.mul_assoc,←Matrix.mul_assoc,hPJ]
  have hRankJ:J.rank=d:=by
    apply le_antisymm J.rank_le_width
    have H:=Matrix.rank_submatrix_le_of_finite_width J e id
    rw [hE,Matrix.rank_one,Fintype.card_fin] at H
    exact H
  have hRankP:P.rank=d:=by
    apply le_antisymm
    · exact (Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_mul_le_left _ _).trans hRankJ.le)
    · have H:=Matrix.rank_mul_le_left P J
      rw [hPJ,hRankJ] at H
      exact H
  exact ⟨P,⟨hSym,hId,hRankP⟩,hPJ,hE,hB⟩
end
end R604
