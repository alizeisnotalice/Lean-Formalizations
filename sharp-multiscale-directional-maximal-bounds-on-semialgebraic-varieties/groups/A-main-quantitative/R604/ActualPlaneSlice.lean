module
public import R604.ActualPlaneGeometry

@[expose] public section
namespace R604
open Set MeasureTheory Metric
open scoped ENNReal InnerProductSpace
noncomputable section

theorem planeAverage_frame {n d:ℕ} (P:PlaneMatrix n) (hP:IsPlaneProjection d P)
    (R:ℝ) (f:Ambient n→ℂ) (x:Ambient n):
    planeAverage d P R f x=(R^d)⁻¹ * ∫t in ball (0:Ambient d) R, ‖f (x-planeEmbedding P hP t)‖:=by
  unfold planeAverage
  rw [inter_comm (planeRange P),←Measure.restrict_restrict measurableSet_ball,←planeEmbedding_measure P hP]
  rw [(planeEmbedding_isometry P hP).isClosedEmbedding.setIntegral_map]
  have H:planeEmbedding P hP ⁻¹' ball (0:Ambient n) R=ball (0:Ambient d) R:=by
    ext t
    change dist (planeEmbedding P hP t) 0<R ↔ dist t 0<R
    simp only [dist_zero_right,planeEmbedding_norm]
  rw [H]

def planeSliceEquiv {n d:ℕ} (P:PlaneMatrix n) (hP:IsPlaneProjection d P):
    (Ambient d × (planeSubspace P)ᗮ) ≃ᵐ Ambient n :=
  ((planeFrame P hP).toHomeomorph.toMeasurableEquiv.prodCongr (MeasurableEquiv.refl _)).trans
    ((planeSubspace P).measurableEquivProd (0:Ambient n)).symm

theorem planeSliceEquiv_apply {n d:ℕ} (P:PlaneMatrix n) (hP:IsPlaneProjection d P)
    (a:Ambient d) (z:(planeSubspace P)ᗮ):
    planeSliceEquiv P hP (a,z)=planeEmbedding P hP a+(z:Ambient n):=by
  simp [planeSliceEquiv,planeEmbedding]
  rfl

theorem planeSliceEquiv_measurePreserving {n d:ℕ} (P:PlaneMatrix n) (hP:IsPlaneProjection d P):
    MeasurePreserving (planeSliceEquiv P hP) := by
  have H:MeasurePreserving ((planeSubspace P).measurableEquivProd (0:Ambient n)) volume volume:=by
    rw [←InnerProductSpace.euclideanHausdorffMeasure_eq_volume]
    exact (planeSubspace P).measurePreserving_measurableEquivProd (0:Ambient n)
  unfold planeSliceEquiv
  apply H.symm.comp
  exact (planeFrame P hP).measurePreserving.prod (MeasurePreserving.id volume)

theorem planeSliceEquiv_shift {n d:ℕ} (P:PlaneMatrix n) (hP:IsPlaneProjection d P)
    (a t:Ambient d) (z:(planeSubspace P)ᗮ):
    planeSliceEquiv P hP (a-t,z)=planeSliceEquiv P hP (a,z)-planeEmbedding P hP t:=by
  simp only [planeSliceEquiv_apply,planeEmbedding,map_sub,Submodule.coe_sub]
  abel

theorem planeAverage_slice {n d:ℕ} (P:PlaneMatrix n) (hP:IsPlaneProjection d P)
    (R:ℝ) (f:Ambient n→ℂ) (a:Ambient d) (z:(planeSubspace P)ᗮ):
    planeAverage d P R f (planeSliceEquiv P hP (a,z))=
    (R^d)⁻¹ * ∫t in ball (0:Ambient d) R, ‖f (planeSliceEquiv P hP (a-t,z))‖:=by
  rw [planeAverage_frame P hP]
  simp_rw [planeSliceEquiv_shift]

end
end R604
