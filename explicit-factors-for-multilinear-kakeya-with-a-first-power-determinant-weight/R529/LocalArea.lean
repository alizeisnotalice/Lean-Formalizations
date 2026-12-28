module
public import R529.StrictChartVolume
public import R529.TangentJacobian

@[expose] public section
namespace R529
open MeasureTheory MeasureTheory.Measure Set Filter Finset
open scoped ENNReal NNReal Topology BigOperators InnerProductSpace
noncomputable section
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false

variable {n m k:ℕ}

lemma inverseFiber_normDet (P:Space n→Space m)(U:Space n→Space k)(hm:m+k=n)
    {x:Space n}(hx:x∈regularDomain P)
    (e:Space n ≃L[ℝ] (Space m×Space k))
    (he:(e:Space n→L[ℝ] (Space m×Space k))=(fderiv ℝ P x).prod (fderiv ℝ U x)):
    let L:Space k→L[ℝ] Space n:=e.symm ∘L ContinuousLinearMap.inr ℝ (Space m) (Space k)
    tangentJacobian P U hm x*L.toLinearMap.normDet=1:=by
  dsimp only
  let E:=tangentPlane P hm x
  let L:Space k→L[ℝ] Space n:=e.symm ∘L ContinuousLinearMap.inr ℝ (Space m) (Space k)
  have hmem(v:Space k):L v∈E.val:=by
    rw [show E.val=(fderiv ℝ P x).ker from tangentPlane_eq P hm hx]
    change fderiv ℝ P x (e.symm (0,v))=0
    have H:e (e.symm (0,v))=(0,v):=e.apply_symm_apply _
    have hE(w:Space n):e w=(fderiv ℝ P x w,fderiv ℝ U x w):=congrArg (fun D:Space n→L[ℝ] (Space m×Space k)=>D w) he
    rw [hE] at H
    exact congrArg Prod.fst H
  let B:=L.toLinearMap.codRestrict E.val hmem
  let C:=restrictedDerivative U x E
  have hcomp:C.toLinearMap ∘ₗ B=LinearMap.id:=by
    apply LinearMap.ext
    intro v
    change fderiv ℝ U x (e.symm (0,v))=v
    have H:e (e.symm (0,v))=(0,v):=e.apply_symm_apply _
    have hE(w:Space n):e w=(fderiv ℝ P x w,fderiv ℝ U x w):=congrArg (fun D:Space n→L[ℝ] (Space m×Space k)=>D w) he
    rw [hE] at H
    exact congrArg Prod.snd H
  have hr:Module.finrank ℝ (Space k)=Module.finrank ℝ E.val:=by simp [E.property]
  have H:=LinearMap.normDet_comp_of_finrank_eq B C.toLinearMap hr
  rw [hcomp,LinearMap.normDet_id,LinearMap.normDet_codRestrict,
    restrictedDerivative_normDet] at H
  exact H.symm

/-- Actual local area comparison at every nondegenerate point of the
regular fiber. Only a harmless factor two in the Jacobian and the dimension
dependent Lipschitz factor are lost. -/
lemma regularFiber_local_area (P:Space n→Space m)(U:Space n→Space k)
    (hP:ContDiff ℝ 1 P)(hU:ContDiff ℝ 1 U)(hm:m+k=n){x:Space n}
    (hx:x∈regularDomain P)(hPx:P x=0)(hJ:0<tangentJacobian P U hm x):
    ∃ O:Set (Space n),IsOpen O ∧ x∈O ∧
      ∀ s:Set (Space n),MeasurableSet s→s⊆O→(∀y∈s,P y=0)→
        (∀y∈s,y∈regularDomain P)→
        Set.InjOn U s ∧ MeasurableSet (U '' s) ∧
        (∫⁻y in s,ENNReal.ofReal (tangentJacobian P U hm y) ∂μHE[k])≤
          (2:ℝ≥0∞)^(k+1)*volume (U '' s):=by
  let H:Space n→Space m×Space k:=fun y=>(P y,U y)
  obtain ⟨e,he⟩:((fderiv ℝ P x).prod (fderiv ℝ U x)).IsInvertible:=
    (tangentJacobian_positive_iff P U hm hx).mp hJ
  have hD:HasFDerivAt H (e:Space n→L[ℝ] (Space m×Space k)) x:=by
    rw [he]
    exact ((hP.differentiable (by simp)).differentiableAt.hasFDerivAt).prodMk
      ((hU.differentiable (by simp)).differentiableAt.hasFDerivAt)
  have hH:ContDiff ℝ 1 H:=hP.prodMk hU
  have hDs:HasStrictFDerivAt H (e:Space n→L[ℝ] (Space m×Space k)) x:=by
    rw [←hD.fderiv]
    exact hH.hasStrictFDerivAt (by simp)
  let g:=hDs.localInverse H e x
  let ψ:Space k→Space n:=fun t=>g (0,t)
  let L:Space k→L[ℝ] Space n:=e.symm ∘L ContinuousLinearMap.inr ℝ (Space m) (Space k)
  have hg:HasStrictFDerivAt g (e.symm:(Space m×Space k)→L[ℝ] Space n) (0,U x):=by
    simpa only [H,hPx] using hDs.to_localInverse
  have hψ:HasStrictFDerivAt ψ L (U x):=
    hg.comp (U x) ((ContinuousLinearMap.inr ℝ (Space m) (Space k)).hasStrictFDerivAt)
  have hL:Function.Injective L:=fun a b hab=>congrArg Prod.snd (e.symm.injective hab)
  obtain ⟨V₀,hV₀,hUx,ha⟩:=strictChart_volume_bound hψ hL
  have hRight:∀ᶠ t in 𝓝 (U x),H (ψ t)=(0,t):=by
    have h:=hDs.eventually_right_inverse
    have hC: Tendsto (fun t:Space k=>((0:Space m),t)) (𝓝 (U x)) (𝓝 (H x)):=by
      change Tendsto _ _ (𝓝 (P x,U x))
      rw [hPx]
      exact (continuous_const.prodMk continuous_id).continuousAt
    exact hC.eventually h
  have hLeft:∀ᶠ y in 𝓝 x,g (H y)=y:=hDs.eventually_left_inverse
  obtain ⟨V₁,hV₁r,hV₁o,hV₁x⟩:=mem_nhds_iff.mp hRight
  let V₂: Set (Space k):=(fun t:Space k=>((0:Space m),t))⁻¹'
    (hDs.toOpenPartialHomeomorph H).target
  have hV₂o:IsOpen V₂:=(hDs.toOpenPartialHomeomorph H).open_target.preimage
    (continuous_const.prodMk continuous_id)
  have hV₂x:U x∈V₂:=by
    have hT:=hDs.image_mem_toOpenPartialHomeomorph_target
    simpa [V₂,H,hPx] using hT
  let V: Set (Space k):=V₀∩V₁∩V₂
  have hVo:IsOpen V:=(hV₀.inter hV₁o).inter hV₂o
  have hVx:U x∈V:=⟨⟨hUx,hV₁x⟩,hV₂x⟩
  have hTarget:∀t∈V,H (ψ t)=(0,t):=fun t ht=>hV₁r ht.1.2
  have hDst:∀ᶠ y in 𝓝 x,tangentJacobian P U hm y<2*tangentJacobian P U hm x:=by
    have hC:ContinuousAt (tangentJacobian P U hm) x:=
      (tangentJacobian_continuousOn P U hP hU hm x hx).continuousAt
        ((regularDomain_open P hP).mem_nhds hx)
    exact hC (Iio_mem_nhds (by linarith))
  obtain ⟨O₀,hO₀,hOo,hOx⟩:=mem_nhds_iff.mp (hLeft.and hDst)
  let O:=O₀∩U⁻¹' V
  refine ⟨O,hOo.inter (hVo.preimage hU.continuous),⟨hOx,hVx⟩,?_⟩
  intro s hs hsO hPs hsR
  have hS(y:Space n)(hy:y∈s):ψ (U y)=y:=by
    have hh: g (H y)=y:=(hO₀ (hsO hy).1).1
    simpa [H,hPs y hy,ψ] using hh
  have hInj:Set.InjOn U s:=fun a ha b hb hab=>by
    rw [←hS a ha,←hS b hb,hab]
  have hUV:U '' s⊆V:=by rintro _ ⟨y,hy,rfl⟩;exact (hsO hy).2
  have hInv:U '' s=V∩ψ⁻¹' s:=by
    ext t
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact ⟨(hsO hy).2,by rw [Set.mem_preimage,hS y hy];exact hy⟩
    · rintro ⟨ht,hst⟩
      refine ⟨ψ t,hst,?_⟩
      exact congrArg Prod.snd (hTarget t ht)
  have hψon:ContinuousOn ψ V:=by
    intro t ht
    -- The inverse chart is continuous on its actual target; shrink was
    -- already imposed by the strict derivative chart construction.
    have hC:ContinuousWithinAt g ((hDs.toOpenPartialHomeomorph H).target) (0,t):=
      (hDs.toOpenPartialHomeomorph H).continuousOn_symm (0,t) ht.2
    exact hC.comp (continuous_const.prodMk continuous_id).continuousAt.continuousWithinAt
      (fun a ha=>ha.2)
  have hM:MeasurableSet (U '' s):=by
    rw [hInv]
    classical
    have hme:=hψon.measurable_piecewise (continuousOn_const (c:=(0:Space n))) hVo.measurableSet
    have he:V∩ψ⁻¹' s=V∩(V.piecewise ψ (fun _=>0))⁻¹'s:=by
      ext t
      by_cases ht:t∈V<;>simp [ht]
    rw [he]
    exact hVo.measurableSet.inter (hme hs)
  refine ⟨hInj,hM,?_⟩
  have hsimage:s=ψ '' (U '' s):=by
    ext y
    constructor
    · intro hy;exact ⟨U y,mem_image_of_mem _ hy,hS y hy⟩
    · rintro ⟨t,⟨z,hz,rfl⟩,rfl⟩
      rw [hS z hz];exact hz
  have hJbound:∀y∈s,ENNReal.ofReal (tangentJacobian P U hm y)≤
      ENNReal.ofReal (2*tangentJacobian P U hm x):=fun y hy=>
    ENNReal.ofReal_le_ofReal ((hO₀ (hsO hy).1).2.le)
  have hArea:=ha (U '' s) (hUV.trans (inter_subset_left.trans inter_subset_left))
  have hn:(2:ℝ)*tangentJacobian P U hm x*L.toLinearMap.normDet=2:=by
    rw [mul_assoc,inverseFiber_normDet P U hm hx e he,mul_one]
  calc
    _ ≤ ENNReal.ofReal (2*tangentJacobian P U hm x)*μHE[k] s:=by
      calc
        _ ≤ ∫⁻y in s,ENNReal.ofReal (2*tangentJacobian P U hm x) ∂μHE[k]:=
          lintegral_mono_ae (ae_restrict_of_forall_mem hs hJbound)
        _ = _:=by rw [lintegral_const,Measure.restrict_apply_univ]
    _ ≤ ENNReal.ofReal (2*tangentJacobian P U hm x)*((2:ℝ≥0∞)^k*
        ENNReal.ofReal L.toLinearMap.normDet*volume (U '' s)):=by
      exact mul_le_mul' le_rfl ((congrArg (fun s:Set (Space n)=>μHE[k] s) hsimage).le.trans hArea)
    _ = (2:ℝ≥0∞)^(k+1)*volume (U '' s):=by
      rw [pow_succ]
      have he':ENNReal.ofReal (2*tangentJacobian P U hm x)*ENNReal.ofReal L.toLinearMap.normDet=2:=by
        rw [←ENNReal.ofReal_mul (by positivity),hn]
        norm_num
      calc
        _ = (2:ℝ≥0∞)^k*(ENNReal.ofReal (2*tangentJacobian P U hm x)*ENNReal.ofReal L.toLinearMap.normDet)*volume (U '' s):=by ac_rfl
        _ = _:=by rw [he']

end
end R529
