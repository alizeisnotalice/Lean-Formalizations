module
public import R604.ActualAmbientProduct
@[expose] public section
namespace R604
open Set MeasureTheory Metric
open scoped Classical ENNReal
noncomputable section
set_option maxHeartbeats 1000000

def actualPlaneProductEmbed {a b:ℕ}(v:Ambient b)(x:Ambient (a+1)):Ambient (a+b):=
  concatAmbient ((actualAmbientProduct a 1 x).1) (((actualAmbientProduct a 1 x).2 0) • v)

theorem actualPlaneProductEmbed_concat {a b:ℕ}(v:Ambient b)(u:Ambient a)(t:ℝ):
    actualPlaneProductEmbed v (concatAmbient u (scalarPoint t))=concatAmbient u (t•v):=by
  unfold actualPlaneProductEmbed
  rw [actualAmbientProduct_concat]
  rfl

theorem actual_scalarPoint_norm (t:ℝ):‖scalarPoint t‖=|t|:=by
  have H:‖scalarPoint t‖^2=t^2:=by simp [EuclideanSpace.norm_sq_eq,scalarPoint,Real.norm_eq_abs,sq_abs]
  exact (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).mp (H.trans (sq_abs t).symm)

theorem actualPlaneProductEmbed_isometry {a b:ℕ}{v:Ambient b}(hv:‖v‖=1):
    Isometry (actualPlaneProductEmbed (a:=a) v):=by
  apply Isometry.of_dist_eq
  intro x y
  obtain ⟨u,t,rfl⟩:=actual_concat_decomp (a:=a) (b:=1) x
  obtain ⟨u',t',rfl⟩:=actual_concat_decomp (a:=a) (b:=1) y
  have hT:t=scalarPoint (t 0):=by ext i;fin_cases i;rfl
  have hT':t'=scalarPoint (t' 0):=by ext i;fin_cases i;rfl
  rw [hT,hT',actualPlaneProductEmbed_concat,actualPlaneProductEmbed_concat,dist_eq_norm,dist_eq_norm,
    actual_concat_sub,actual_concat_sub]
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [actual_concat_norm_sq,actual_concat_norm_sq,←sub_smul,norm_smul,hv,mul_one]
  have hD:scalarPoint (t 0)-scalarPoint (t' 0)=scalarPoint (t 0-t' 0):=by ext i;rfl
  rw [hD,actual_scalarPoint_norm,Real.norm_eq_abs]

theorem actualPlaneProductEmbed_range {a b:ℕ}(v:Ambient b):
    range (actualPlaneProductEmbed (a:=a) v)={x|∃u:Ambient a,∃t:ℝ,x=concatAmbient u (t•v)}:=by
  ext x
  constructor
  · rintro ⟨q,rfl⟩
    exact ⟨(actualAmbientProduct a 1 q).1,(actualAmbientProduct a 1 q).2 0,rfl⟩
  · rintro ⟨u,t,rfl⟩
    exact ⟨concatAmbient u (scalarPoint t),actualPlaneProductEmbed_concat v u t⟩

theorem actualPlaneProductEmbed_measure {a b:ℕ}{v:Ambient b}(hv:‖v‖=1)
    {P:PlaneMatrix (a+b)}
    (hR:planeRange P={x|∃u:Ambient a,∃t:ℝ,x=concatAmbient u (t•v)}):
    Measure.map (actualPlaneProductEmbed (a:=a) v) (volume:Measure (Ambient (a+1)))=
      (Measure.euclideanHausdorffMeasure (a+1)).restrict (planeRange P):=by
  rw [←EuclideanSpace.euclideanHausdorffMeasure_eq_volume (a+1),
    (actualPlaneProductEmbed_isometry (a:=a) hv).map_euclideanHausdorffMeasure,
    actualPlaneProductEmbed_range,←hR]
end
end R604
