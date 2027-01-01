module
public import R604.ActualPlaneProductEmbedding
@[expose] public section
namespace R604
open Set MeasureTheory Metric
open scoped Classical ENNReal
noncomputable section

def actualScalarIso:ℝ≃ₗᵢ[ℝ]Ambient 1:=
  { toFun:=scalarPoint
    invFun:=fun x=>x 0
    left_inv:=fun _=>rfl
    right_inv:=by intro x;ext i; fin_cases i;rfl
    map_add':=by intro x y;ext i;rfl
    map_smul':=by intro r x;ext i;rfl
    norm_map':=by intro t;change ‖scalarPoint t‖=‖t‖;rw [actual_scalarPoint_norm,Real.norm_eq_abs] }

def actualAmbientRealProduct (a:ℕ):Ambient (a+1)≃L[ℝ](Ambient a×ℝ):=
  (actualAmbientProduct a 1).trans ((ContinuousLinearEquiv.refl ℝ (Ambient a)).prodCongr actualScalarIso.symm.toContinuousLinearEquiv)

theorem actualAmbientRealProduct_concat {a:ℕ}(u:Ambient a)(t:ℝ):
    actualAmbientRealProduct a (concatAmbient u (scalarPoint t))=(u,t):=by
  unfold actualAmbientRealProduct
  rw [ContinuousLinearEquiv.trans_apply,actualAmbientProduct_concat]
  change (u,actualScalarIso.symm (scalarPoint t))=(u,t)
  have H:actualScalarIso t=scalarPoint t:=rfl
  rw [←H,LinearIsometryEquiv.symm_apply_apply]

theorem actualAmbientRealProduct_symm {a:ℕ}(u:Ambient a)(t:ℝ):
    (actualAmbientRealProduct a).symm (u,t)=concatAmbient u (scalarPoint t):=
  (actualAmbientRealProduct a).symm_apply_eq.mpr (actualAmbientRealProduct_concat u t).symm

theorem actualAmbientRealProduct_measure (a:ℕ):
    MeasurePreserving (actualAmbientRealProduct a):=by
  have H1:=actualAmbientProduct_measure a 1
  have H2:MeasurePreserving (fun x:Ambient 1=>actualScalarIso.symm x):=actualScalarIso.symm.measurePreserving
  have H3:=MeasurePreserving.prod (MeasurePreserving.id (volume:Measure (Ambient a))) H2
  have H:MeasurePreserving (fun x:Ambient (a+1)=>Prod.map id (fun z=>actualScalarIso.symm z) (actualAmbientProduct a 1 x)):=by
    refine ⟨H3.measurable.comp H1.measurable,?_⟩
    change Measure.map (Prod.map id (fun z=>actualScalarIso.symm z) ∘ (actualAmbientProduct a 1)) volume=volume
    rw [←Measure.map_map H3.measurable H1.measurable,H1.map_eq]
    exact H3.map_eq
  exact H
end
end R604
