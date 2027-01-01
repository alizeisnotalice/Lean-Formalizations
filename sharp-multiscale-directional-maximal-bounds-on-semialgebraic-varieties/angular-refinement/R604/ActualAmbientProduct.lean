module
public import R604.ActualPlaneSlopeCarrierDimension
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
@[expose] public section
namespace R604
open Set MeasureTheory Metric
open scoped Classical ENNReal
noncomputable section

def actualAmbientProduct (a b:ℕ):Ambient (a+b)≃L[ℝ] (Ambient a×Ambient b):=
  EuclideanSpace.finAddEquivProd

theorem actualAmbientProduct_concat {a b:ℕ}(u:Ambient a)(v:Ambient b):
    actualAmbientProduct a b (concatAmbient u v)=(u,v):=by
  apply Prod.ext
  · ext i
    change concatAmbient u v (Fin.castAdd b i)=u i
    simp [concatAmbient]
  · ext i
    change concatAmbient u v (Fin.natAdd a i)=v i
    simp [concatAmbient]

theorem actualAmbientProduct_symm {a b:ℕ}(u:Ambient a)(v:Ambient b):
    (actualAmbientProduct a b).symm (u,v)=concatAmbient u v:=
  (actualAmbientProduct a b).symm_apply_eq.mpr (actualAmbientProduct_concat u v).symm

theorem actualAmbientProduct_measure (a b:ℕ):
    MeasurePreserving (actualAmbientProduct a b):=by
  let e:Ambient (a+b)≃ₗᵢ[ℝ] WithLp 2 (Ambient a×Ambient b):=
    (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ finSumFinEquiv.symm).trans
      (PiLp.sumPiLpEquivProdLpPiLp 2 (fun _:Fin a⊕Fin b=>ℝ))
  have H1:MeasurePreserving (fun x:Ambient (a+b)=>e x):=e.measurePreserving
  have H2:=WithLp.volume_preserving_ofLp (Ambient a) (Ambient b)
  change MeasurePreserving (fun x:Ambient (a+b)=>WithLp.ofLp (e x))
  refine ⟨H2.measurable.comp H1.measurable,?_⟩
  change Measure.map (WithLp.ofLp ∘ fun x:Ambient (a+b)=>e x) volume=volume
  rw [←Measure.map_map H2.measurable H1.measurable,H1.map_eq,H2.map_eq]

theorem actual_concat_norm_sq {a b:ℕ}(u:Ambient a)(v:Ambient b):
    ‖concatAmbient u v‖^2=‖u‖^2+‖v‖^2:=by
  simp only [EuclideanSpace.norm_sq_eq]
  rw [Fin.sum_univ_add]
  congr 1 <;> apply Finset.sum_congr rfl <;> intro i _ <;> simp [concatAmbient]

theorem actual_concat_sub {a b:ℕ}(u u':Ambient a)(v v':Ambient b):
    concatAmbient u v-concatAmbient u' v'=concatAmbient (u-u') (v-v'):=by
  apply (actualAmbientProduct a b).injective
  rw [map_sub,actualAmbientProduct_concat,actualAmbientProduct_concat,actualAmbientProduct_concat]
  rfl
end
end R604
