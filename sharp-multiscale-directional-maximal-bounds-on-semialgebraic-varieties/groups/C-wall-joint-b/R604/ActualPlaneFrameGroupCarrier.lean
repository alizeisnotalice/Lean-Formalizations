module
public import R604.ActualPlaneFrameChoiceFormula
public import R604.ActualGroupChartGraph

@[expose] public section
namespace R604
open Set
open scoped Classical
noncomputable section

def actualCanonicalPlaneFrame (n d:ℕ)(x:Ambient (n*n)):Ambient (d*n):=
  if h:IsPlaneProjection d (unflattenPlane x) then
    Classical.choose (actual_plane_compact_frame_min (unflattenPlane x) h).exists else 0

theorem actualCanonicalPlaneFrame_spec {n d:ℕ}(x:Ambient (n*n))(h:IsPlaneProjection d (unflattenPlane x)):
    actualCanonicalPlaneFrame n d x∈actualPlaneFrameSet (unflattenPlane x)∧
    ∀u∈actualPlaneFrameSet (unflattenPlane x),¬ambientLexLess u (actualCanonicalPlaneFrame n d x):=by
  unfold actualCanonicalPlaneFrame
  rw [dif_pos h]
  exact Classical.choose_spec (actual_plane_compact_frame_min (unflattenPlane x) h).exists

def actualPlaneGroupVectors (n d:ℕ)(x:Ambient (n*n)):Fin d→Ambient n:=
  markerGroupDecode (actualCanonicalPlaneFrame n d x)

theorem actualPlaneGroupVectors_spec {n d:ℕ}(P:PlaneMatrix n)(hP:IsPlaneProjection d P):
    Orthonormal ℝ (actualPlaneGroupVectors n d (flattenPlane P))∧
      ∀i,actualPlaneGroupVectors n d (flattenPlane P) i∈planeRange P:=by
  have h:IsPlaneProjection d (unflattenPlane (flattenPlane P)):=by rw [unflattenPlane_flatten];exact hP
  have H:actualCanonicalPlaneFrame n d (flattenPlane P)∈actualPlaneFrameSet P:=by
    simpa only [unflattenPlane_flatten] using (actualCanonicalPlaneFrame_spec _ h).1
  exact H

/-- A fixed-complexity canonical orthonormal frame gives an honest
joint-vector graph over every original Grassmannian carrier.
The parameter dimension is retained, not the dimension of the
whole Stiefel space of possible frames. -/
theorem actual_plane_frame_group_carrier (n d:ℕ):
    ∃C:ℕ,∀{D k:ℕ}{Z:Set (PlaneMatrix n)},PlaneCarrier d k D Z→
      GroupCarrier (D+C) k (flattenPlane '' Z) (actualPlaneGroupVectors n d):=by
  obtain ⟨F,hF⟩:=actual_plane_frame_choice_formula n d
  let C:=F.size+F.degree+3
  refine ⟨C,?_⟩
  intro D k Z hZ
  obtain ⟨hP,hS,hDim⟩:=hZ
  obtain ⟨A,hAS,hAD,hA⟩:=hS
  let Q:SAExpr (n*n+d*n):=.conj F (groupChartRestriction A)
  have hR:=groupChartRestriction_bound (d:=d*n) A hAS hAD
  have hQS:Q.size≤D+C:=by simp only [Q,SAExpr.size,C];omega
  have hQD:Q.degree≤D+C:=by simp only [Q,SAExpr.degree,C];exact max_le (by omega) (by omega)
  have hGraph:Q.denotation=groupGraphPoint (actualPlaneGroupVectors n d) '' (flattenPlane '' Z):=by
    ext z
    obtain ⟨x,u,rfl⟩:=cadTuplePoint_surj (n:=n*n) (k:=d*n) z
    let w:Ambient (d*n):=WithLp.toLp 2 u
    change Q.holds (concatAmbient x w)↔_
    have hQ:Q.holds (concatAmbient x w)↔x∈flattenPlane '' Z∧
      w∈actualPlaneFrameSet (unflattenPlane x)∧
      ∀v∈actualPlaneFrameSet (unflattenPlane x),¬ambientLexLess v w:=by
      change F.holds _∧(groupChartRestriction A).holds _↔_
      have hAx:A.holds x↔x∈flattenPlane '' Z:=by rw [←hA];rfl
      rw [hF,groupChartRestriction_exact,hAx]
      tauto
    rw [hQ]
    constructor
    · rintro ⟨hx,hw,hW⟩
      have hP':IsPlaneProjection d (unflattenPlane x):=by
        obtain ⟨P,hPZ,rfl⟩:=hx
        rw [unflattenPlane_flatten]
        exact hP P hPZ
      have hSpec:=actualCanonicalPlaneFrame_spec x hP'
      have he:w=actualCanonicalPlaneFrame n d x:=actual_compact_lex_min_unique hw hSpec.1 hW hSpec.2
      refine ⟨x,hx,?_⟩
      change concatAmbient x (markerGroupEncode (markerGroupDecode (actualCanonicalPlaneFrame n d x)))=concatAmbient x w
      rw [markerGroupEncode_decode,←he]
    · rintro ⟨y,hy,he⟩
      change concatAmbient y (markerGroupEncode (markerGroupDecode (actualCanonicalPlaneFrame n d y)))=concatAmbient x w at he
      rw [markerGroupEncode_decode] at he
      obtain ⟨hxy,hw⟩:=concatAmbient_injective_pair he
      subst y
      have hP':IsPlaneProjection d (unflattenPlane x):=by
        obtain ⟨P,hPZ,rfl⟩:=hy
        rw [unflattenPlane_flatten]
        exact hP P hPZ
      exact ⟨hy,hw ▸ actualCanonicalPlaneFrame_spec x hP'⟩
  exact ⟨⟨A,hAS.trans (by omega),hAD.trans (by omega),hA⟩,⟨Q,hQS,hQD,hGraph⟩,hDim.2⟩

end
end R604
