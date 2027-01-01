module
public import R604.ActualPlaneGraphChart

@[expose] public section
namespace R604
open Set Matrix MeasureTheory Metric
open scoped Classical InnerProductSpace ENNReal
noncomputable section
set_option maxHeartbeats 1500000

/-- Exact graph surface measure factor: normalized d-dimensional
Hausdorff measure is the image of ordinary d-dimensional volume
times the actual linear norm determinant. -/
theorem actualGraphLinear_measure {n d:ℕ}{P:PlaneMatrix n}{e:Fin d↪Fin n}
    {J:Matrix (Fin n) (Fin d) ℝ}(hP:IsPlaneProjection d P)(hJ:ActualPlaneGraphChart P e J):
    (Measure.euclideanHausdorffMeasure d).restrict (planeRange P)=
      ENNReal.ofReal (actualGraphLinear J).toLinearMap.normDet •
        Measure.map (actualGraphLinear J) (volume:Measure (Ambient d)):=by
  apply Measure.ext
  intro S hS
  rw [Measure.restrict_apply hS,Measure.smul_apply,Measure.map_apply (actualGraphLinear J).continuous.measurable hS]
  have hImage:(actualGraphLinear J) '' ((actualGraphLinear J) ⁻¹' S)=S∩planeRange P:=by
    rw [Set.image_preimage_eq_inter_range,actualGraphLinear_range hP hJ]
  rw [←hImage]
  change Measure.euclideanHausdorffMeasure d ((actualGraphLinear J).toLinearMap '' _) = _
  simpa only [ambient_finrank,smul_eq_mul] using (LinearMap.euclideanHausdorffMeasure_image_eq_normDet_mul_volume
    (actualGraphLinear J).toLinearMap ((actualGraphLinear J) ⁻¹' S))

theorem actualGraphLinear_single {n d:ℕ}(J:Matrix (Fin n) (Fin d) ℝ)(i:Fin d):
    actualGraphLinear J (EuclideanSpace.single i 1)=actualGraphVectors J i:=by
  ext j
  simp [actualGraphLinear_coord,actualGraphVectors,PiLp.single_apply]

/-- Uniform determinant bound using the actual Gram matrix.
Each entry is at most n in absolute value by the maximal-minor
entry bound; the Leibniz formula supplies one ambient constant. -/
theorem actualGraphLinear_normDet_bound {n d:ℕ}(J:Matrix (Fin n) (Fin d) ℝ)
    (hJ:∀i j,|J i j|≤1):
    (↑(actualGraphLinear J).toLinearMap.normDet:ℝ)≤
      (Fintype.card (Equiv.Perm (Fin d)):ℝ)*(n:ℝ)^d+1:=by
  let G:=Matrix.gram ℝ (actualGraphVectors J)
  have hG:∀i j:Fin d,|G i j|≤(n:ℝ):=by
    intro i j
    have hEq:G i j=∑k:Fin n,J k j*J k i:=by
      change ⟪actualGraphVectors J i,actualGraphVectors J j⟫_ℝ=_
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp [dotProduct,actualGraphVectors]
    rw [hEq]
    calc
      _≤∑k:Fin n,|J k j*J k i|:=Finset.abs_sum_le_sum_abs _ _
      _≤∑k:Fin n,(1:ℝ):=Finset.sum_le_sum (fun k _=>by rw [abs_mul];exact mul_le_one₀ (hJ k j) (abs_nonneg _) (hJ k i))
      _=_:=by simp
  have hDet:|G.det|≤(Fintype.card (Equiv.Perm (Fin d)):ℝ)*(n:ℝ)^d:=by
    rw [Matrix.det_apply]
    calc
      _≤∑p:Equiv.Perm (Fin d),|Equiv.Perm.sign p • ∏i:Fin d,G (p i) i|:=
        Finset.abs_sum_le_sum_abs _ _
      _≤∑p:Equiv.Perm (Fin d),(n:ℝ)^d:=by
        apply Finset.sum_le_sum;intro p _
        rw [Units.smul_def,zsmul_eq_mul,abs_mul,Finset.abs_prod]
        have hs:|((Equiv.Perm.sign p:ℤ):ℝ)|=1:=by exact_mod_cast Equiv.Perm.sign_abs p
        rw [hs,one_mul]
        have H:=Finset.prod_le_prod₀ (s:=Finset.univ) (fun i _=>abs_nonneg (G (p i) i)) (fun i _=>hG (p i) i)
        simpa using H
      _=_:=by simp
  have hEq:=LinearMap.normDet_sq_eq_det_gram (actualGraphLinear J).toLinearMap (EuclideanSpace.basisFun (Fin d) ℝ)
  have hV: (fun i:Fin d=>(actualGraphLinear J).toLinearMap (EuclideanSpace.basisFun (Fin d) ℝ i))=actualGraphVectors J:=by
    funext i;rw [EuclideanSpace.basisFun_apply];exact actualGraphLinear_single J i
  rw [hV] at hEq
  have hNN:0≤(↑(actualGraphLinear J).toLinearMap.normDet:ℝ):=LinearMap.normDet_nonneg _
  have hBound:(↑(actualGraphLinear J).toLinearMap.normDet:ℝ)^2≤
      (Fintype.card (Equiv.Perm (Fin d)):ℝ)*(n:ℝ)^d:=by
    exact (by exact_mod_cast hEq : (↑(actualGraphLinear J).toLinearMap.normDet:ℝ)^2=G.det).le.trans ((le_abs_self _).trans hDet)
  nlinarith [sq_nonneg ((↑(actualGraphLinear J).toLinearMap.normDet:ℝ)-1)]

end
end R604
