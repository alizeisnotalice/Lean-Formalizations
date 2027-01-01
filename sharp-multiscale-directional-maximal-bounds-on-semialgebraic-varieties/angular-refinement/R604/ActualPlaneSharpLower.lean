module
public import R604.ActualPlaneLowerLift
public import R604.ActualPlaneProductNormTransfer
@[expose] public section
namespace R604
open Set MeasureTheory
open scoped Classical ENNReal
noncomputable section
set_option maxHeartbeats 1100000

def actualUnitDirection {n:ℕ}(v:Ambient n):Ambient n:=‖v‖⁻¹•v

theorem actualUnitDirection_norm {n:ℕ}{v:Ambient n}(hv:v≠0):‖actualUnitDirection v‖=1:=by
  unfold actualUnitDirection
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]

theorem actual_unit_line_family_eq {n:ℕ}(V:Finset (Ambient n))(hV:∀v∈V,v≠0):
    lineMaximal (V.image actualUnitDirection)=lineMaximal V:=by
  funext f x
  rw [lineMaximal_eq_biSup,lineMaximal_eq_biSup]
  apply le_antisymm
  · refine iSup₂_le fun u hu=>?_
    obtain ⟨v,hv,rfl⟩:=Finset.mem_image.mp hu
    rw [actualUnitDirection,lineMaximal_singleton_smul v _ (inv_ne_zero (norm_ne_zero_iff.mpr (hV v hv)))]
    exact le_iSup_of_le v (le_iSup_of_le hv le_rfl)
  · refine iSup₂_le fun v hv=>?_
    have H:=lineMaximal_singleton_smul v ‖v‖⁻¹ (inv_ne_zero (norm_ne_zero_iff.mpr (hV v hv))) f x
    rw [←H]
    exact le_iSup_of_le (actualUnitDirection v) (le_iSup_of_le (Finset.mem_image.mpr ⟨v,hv,rfl⟩) le_rfl)

theorem actual_plane_sharp_line_transfer {a c k:ℕ}(h:k≤(a+1)*c)(N:ℕ)
    (V:Finset (Ambient (1+c)))(hV:∀v∈V,v∈actualLowerSlopeLineCarrier c k)(hN:V.card≤N):
    actualPlaneLowerNormFactor a*strongOperatorNorm 2 (lineMaximal V)≤
      worstSubsetNorm (actualPlaneSharpCarrier a c k h) N (planeMaximal (a+1)) 2:=by
  let U:=V.image actualUnitDirection
  have hV0:∀v∈V,v≠0:=fun v hv=>projectiveRep_ne_zero (actualPlaneSharpCarrier_line_input c k v (hV v hv))
  have hU:∀u∈U,‖u‖=1:=by
    intro u hu
    obtain ⟨v,hv,rfl⟩:=Finset.mem_image.mp hu
    exact actualUnitDirection_norm (hV0 v hv)
  have hLift:∀u∈U,∃P∈actualPlaneSharpCarrier a c k h,IsPlaneProjection (a+1) P∧
      planeRange P={x|∃v:Ambient a,∃t:ℝ,x=concatAmbient v (t•u)}:=by
    intro u hu
    obtain ⟨v,hv,rfl⟩:=Finset.mem_image.mp hu
    exact actualPlaneSharpCarrier_lift_scaled h (hV v hv) (inv_ne_zero (norm_ne_zero_iff.mpr (hV0 v hv)))
  let P:Ambient (1+c)→PlaneMatrix (a+(1+c)):=fun u=>
    if hu:u∈U then Classical.choose (hLift u hu) else 0
  have hPS:∀u∈U,P u∈actualPlaneSharpCarrier a c k h∧IsPlaneProjection (a+1) (P u)∧
      planeRange (P u)={x|∃v:Ambient a,∃t:ℝ,x=concatAmbient v (t•u)}:=by
    intro u hu
    unfold P;rw [dif_pos hu];exact Classical.choose_spec (hLift u hu)
  have hT:∀(A:Finset (Ambient (1+c)))(Q:Ambient (1+c)→PlaneMatrix (a+(1+c))),
      (∀v∈A,‖v‖=1)→(∀v∈A,IsPlaneProjection (a+1) (Q v))→
      (∀v∈A,planeRange (Q v)={x|∃u:Ambient a,∃t:ℝ,x=concatAmbient u (t•v)})→
      actualPlaneLowerNormFactor a*strongOperatorNorm 2 (lineMaximal A)≤
        strongOperatorNorm 2 (planeMaximal (a+1) (A.image Q)):=by
    rw [Nat.add_comm 1 c];exact actual_plane_product_norm_transfer
  have H:=hT U P hU (fun u hu=>(hPS u hu).2.1) (fun u hu=>(hPS u hu).2.2)
  rw [show lineMaximal U=lineMaximal V from actual_unit_line_family_eq V hV0] at H
  apply H.trans
  unfold worstSubsetNorm
  have hSub:(U.image P:Set (PlaneMatrix (a+(1+c))))⊆actualPlaneSharpCarrier a c k h:=by
    intro v hv;obtain ⟨u,hu,rfl⟩:=Finset.mem_image.mp hv;exact (hPS u hu).1
  have hCard:(U.image P).card≤N:=(Finset.card_image_le).trans ((Finset.card_image_le).trans hN)
  exact le_iSup_of_le (U.image P) (le_iSup_of_le hSub (le_iSup_of_le hCard le_rfl))

theorem actual_plane_sharp_lower_aux (a c k:ℕ)(h:k≤(a+1)*c):
    ∃C:ℝ≥0∞,0<C∧C≠⊤∧∀N:ℕ,1≤N→
      C*ENNReal.ofReal (directionalPhi (min k c) N)≤
          worstSubsetNorm (actualPlaneSharpCarrier a c k h) N (planeMaximal (a+1)) 2:=by
  let j:=min k c
  let Z:=actualLowerSlopeLineCarrier c k
  let B:=actualPlaneLowerNormFactor a
  let C:=B*ENNReal.ofReal (lineDimensionLower (c+1) j)
  have hC:0<C:=ENNReal.mul_pos (actualPlaneLowerNormFactor_pos a).ne'
    (ENNReal.ofReal_pos.mpr (lineDimensionLower_pos (Nat.succ_pos c) j)).ne'
  refine ⟨C,hC,ENNReal.mul_ne_top (actualPlaneLowerNormFactor_finite a) ENNReal.ofReal_ne_top,?_⟩
  intro N hN
  have hLower:ENNReal.ofReal (lineDimensionLower (c+1) j*directionalPhi j N)≤
      worstSubsetNorm Z N lineMaximal 2:=by
    have hT:∀(Z':Set (Ambient (1+c))),(∀v∈Z',IsProjectiveRep v)→hasCoordinateInterior Z' j→
      ENNReal.ofReal (lineDimensionLower (c+1) j*directionalPhi j N)≤worstSubsetNorm Z' N lineMaximal 2:=by
      rw [Nat.add_comm 1 c]
      intro Z' hZ' hJ
      exact (actual_L2_lower_by_dimension c j N (by omega) Z' hZ' hJ).1
    exact hT Z (actualPlaneSharpCarrier_line_input c k) (actualLowerSlopeLineCarrier_interior c k)
  calc
    _=B*ENNReal.ofReal (lineDimensionLower (c+1) j*directionalPhi j N):=by
      dsimp [C];rw [ENNReal.ofReal_mul (lineDimensionLower_pos (Nat.succ_pos c) j).le,mul_assoc]
    _≤B*worstSubsetNorm Z N lineMaximal 2:=mul_le_mul' le_rfl hLower
    _≤_ :=by
      unfold worstSubsetNorm
      simp only [ENNReal.mul_iSup]
      refine iSup_le fun V=>iSup_le fun hSub=>iSup_le fun hCard=>?_
      exact actual_plane_sharp_line_transfer h N V (fun v hv=>hSub hv) hCard

end
end R604
