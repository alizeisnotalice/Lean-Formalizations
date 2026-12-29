module
public import R532.CubicStoppingRefinement
public import R532.CubicStoppingLowpassBound

@[expose] public section
namespace R532
open MeasureTheory Set Finset Metric FourierTransform
open scoped SchwartzMap FourierTransform ENNReal Classical BigOperators
noncomputable section
set_option maxHeartbeats 6000000

def cubicGoodParents (P:Finset CubicParent)(Z:ℝ→ℂ)(A:ℝ):Finset CubicParent:=
  P.filter (fun p=>∃x ∈ p.interval,‖Z x‖≤A)

theorem cubicGoodParents_stop (P:Finset CubicParent)(Z:ℝ→ℂ)(A:ℝ):
    cubicParentUnion P \ cubicParentUnion (cubicGoodParents P Z A) ⊆ {x|A<‖Z x‖}:=by
  intro x hx
  obtain ⟨p,hp,hxp⟩:=Set.mem_iUnion₂.mp hx.1
  by_contra h
  have h':‖Z x‖≤A:=le_of_not_gt h
  apply hx.2
  exact Set.mem_iUnion₂.mpr ⟨p,Finset.mem_filter.mpr ⟨hp,x,hxp,h'⟩,hxp⟩

theorem cubicGoodParents_far (P:Finset CubicParent)(Z:ℝ→ℂ)(A L w:ℝ)
    (hL:0<L)(hw:0≤w)(hW:w≤1/(2*L))
    (hP:∀p ∈ P,p.length≤w)
    (hLip:∀x y,‖Z x-Z y‖≤L*|x-y|)
    (x:ℝ)(hx:A+1<‖Z x‖) {p:CubicParent}(hp:p∈cubicGoodParents P Z A)
    {y:ℝ}(hy:y∈p.interval):1/(2*L)≤|x-y|:=by
  obtain ⟨hpP,z,hz,hzA⟩:=Finset.mem_filter.mp hp
  have hDiff:1<‖Z x-Z z‖:=by linarith [norm_sub_norm_le (Z x) (Z z)]
  have hDist:1/L < |x-z|:=(div_lt_iff₀ hL).mpr (by linarith [hLip x z])
  have hY:|z-y|≤w:=by
    apply abs_le.mpr
    change p.lo≤z ∧ z≤p.hi at hz
    change p.lo≤y ∧ y≤p.hi at hy
    have H:=hP p hpP
    unfold CubicParent.length at H
    constructor <;> linarith [hz.1,hz.2,hy.1,hy.2]
  have hTriangle:=abs_sub_le x y z
  rw [abs_sub_comm y z] at hTriangle
  have HH:1/L=2*(1/(2*L)):=by field_simp
  linarith

def cubicParentStateGeometry (P:Finset CubicParent)(B w a T:ℝ):Prop:=
  (∀p ∈ P,-B≤p.lo ∧ p.lo<p.hi ∧ p.hi≤B ∧ p.length≤w ∧ |(p.time:ℝ)-3*a/2|≤T) ∧
  (∀p ∈ P,∀q ∈ P,p≠q→p.hi≤q.lo ∨ q.hi≤p.lo) ∧
  (P.card:ℝ)≤4*B/w

theorem cubicParentStateGeometry_times {P:Finset CubicParent}{B w a T:ℝ}
    (hP:cubicParentStateGeometry P B w a T)(hT:T<a/2):
    ∀p ∈ P,a<(p.time:ℝ) ∧ (p.time:ℝ)<2*a:=by
  intro p hp
  have h:=abs_le.mp (hP.1 p hp).2.2.2.2
  constructor <;> linarith [h.1,h.2]

theorem cubicParentState_initial_rat {B w a T:ℝ}(hB:0<B)(hw:0<w)(hwB:w≤2*B)(hT:0<T):
    ∃P:Finset CubicParent,cubicParentStateGeometry P B w a T ∧
      cubicParentUnion P=Icc (-B) B:=by
  obtain ⟨q,hq₁,hq₂⟩:=exists_rat_btwn (show 3*a/2-T < 3*a/2+T by linarith)
  let P:=cubicSubdivide w (-B) B (fun _=>q)
  have hLt:-B<B:=by linarith
  have hQ:|(q:ℝ)-3*a/2|≤T:=abs_le.mpr ⟨by linarith,by linarith⟩
  have hGeom:=cubicSubdivide_geometry hw hLt (fun _=>q)
  refine ⟨P,⟨?_,?_,?_⟩,cubicSubdivide_union hw hLt _⟩
  · intro p hp
    obtain ⟨hl,hm,hr,hW⟩:=hGeom p hp
    obtain ⟨k,hk,hk'⟩:=Finset.mem_image.mp hp
    have hTime:p.time=q:=by rw [←hk'];rfl
    exact ⟨hl,hm,hr,hW,by rw [hTime];exact hQ⟩
  · exact cubicSubdivide_order hw hLt _
  · change ((cubicSubdivide w (-B) B (fun _=>q)).card:ℝ)≤4*B/w
    rw [cubicSubdivide_card hw hLt]
    have h:= (cubicSubCount_width hw hLt).2.2.2.2
    have h1:1≤2*B/w:=(le_div_iff₀ hw).mpr (by simpa using hwB)
    rw [show B- -B=2*B by ring] at h
    rw [show 4*B/w=2*(2*B/w) by ring]
    linarith
end
end R532
