module
public import R604.ActualPlaneLowerGraphShape
public import R604.ActualMainLower
@[expose] public section
namespace R604
open Set Matrix
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000

def actualPlaneSharpCarrier (a c k:ℕ)(h:k≤(a+1)*c):Set (PlaneMatrix (a+(1+c))):=
  actualPlaneSlopeCarrier (actualPlanePivot a c) (actualPlaneFreeSlots a c k h)

theorem actualPlaneSharpCarrier_spec (a c k:ℕ)(h:k≤(a+1)*c):
    ∃D:ℕ,PlaneCarrier (a+1) k D (actualPlaneSharpCarrier a c k h):=
  actual_plane_slope_carrier _ _ (actualPlaneFreeSlots_nonpivot a c k h)

theorem actualPlaneSharpCarrier_lift {a c k:ℕ}(h:k≤(a+1)*c)
    {v:Ambient (1+c)}(hv:v∈actualLowerSlopeLineCarrier c k):
    ∃P∈actualPlaneSharpCarrier a c k h,IsPlaneProjection (a+1) P∧
      planeRange P={x|∃u:Ambient a,∃t:ℝ,x=concatAmbient u (t•v)}:=by
  obtain ⟨z,hz,h0,rfl⟩:=hv
  obtain ⟨P,hP,hRank,hChart⟩:=actualPlaneSlopeCarrier_member _ _ (actualPlaneFreeSlots_nonpivot a c k h) hz
  refine ⟨P,hP,hRank,?_⟩
  rw [←actualGraphLinear_range hRank hChart]
  ext x
  constructor
  · rintro ⟨y,rfl⟩
    obtain ⟨u,t,rfl⟩:=actual_concat_decomp (a:=a) (b:=1) y
    have hT:t=scalarPoint (t 0):=by ext i;fin_cases i;rfl
    rw [hT,actual_lower_graph_embed h z h0]
    exact ⟨u,t 0,rfl⟩
  · rintro ⟨u,t,rfl⟩
    exact ⟨concatAmbient u (scalarPoint t),actual_lower_graph_embed h z h0 u t⟩

theorem actualPlaneSharpCarrier_lift_scaled {a c k:ℕ}(h:k≤(a+1)*c)
    {v:Ambient (1+c)}(hv:v∈actualLowerSlopeLineCarrier c k){s:ℝ}(hs:s≠0):
    ∃P∈actualPlaneSharpCarrier a c k h,IsPlaneProjection (a+1) P∧
      planeRange P={x|∃u:Ambient a,∃t:ℝ,x=concatAmbient u (t•(s•v))}:=by
  obtain ⟨P,hP,hRank,hRange⟩:=actualPlaneSharpCarrier_lift h hv
  refine ⟨P,hP,hRank,?_⟩
  rw [hRange]
  ext x;constructor
  · rintro ⟨u,t,rfl⟩
    refine ⟨u,t/s,?_⟩
    rw [smul_smul,div_mul_cancel₀ _ hs]
  · rintro ⟨u,t,rfl⟩
    exact ⟨u,t*s,by rw [smul_smul]⟩

theorem actualPlaneSharpCarrier_line_input (c k:ℕ):
    ∀v∈actualLowerSlopeLineCarrier c k,IsProjectiveRep v:=by
  rintro _ ⟨z,hz,_,rfl⟩
  exact actualLowerSlopeLine_projective hz

end
end R604
