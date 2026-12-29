module
public import R532.ActualAnnularHalflineBound

@[expose] public section
namespace R532.CFJLZSelection
open Set MeasureTheory Filter Function FourierTransform
open scoped ENNReal NNReal FourierTransform ComplexConjugate InnerProductSpace
noncomputable section

theorem lineInv_translate (f:ℝ→ℂ)(a x:ℝ):
    𝓕⁻ (fun y=>f (y+a)) x=linePhase (-a) x*𝓕⁻ f x:=by
  rw[lineFourierInv_function,lineFourierInv_function,←integral_const_mul]
  rw[←integral_add_right_eq_self (fun y=>linePhase (-a) x*(linePhase y x*f y)) (μ:=volume) a]
  apply integral_congr_ae
  exact ae_of_all _ fun y=>by
    dsimp only
    rw[←mul_assoc]
    unfold linePhase
    rw[←Complex.exp_add]
    congr 2
    push_cast
    ring

theorem lineHalflineAt_L4 {f:ℝ→ℂ}(hf:MemLp f 2)(hf1:Integrable f)(a:ℝ):
    (∫x,‖𝓕⁻ ((Ioi a).indicator f) x‖^4)≤8*(∫x,‖𝓕⁻ f x‖^4):=by
  let F:ℝ→ℂ:=(Ioi a).indicator f
  let G:ℝ→ℂ:=(Iic a).indicator f
  have he:F+G=f:=by
    ext x
    by_cases h:a<x
    · simp[F,G,h,not_le.mpr h]
    · simp[F,G,h,le_of_not_gt h]
  have hF:MemLp F 2:=hf.indicator measurableSet_Ioi.nullMeasurableSet
  have hG:MemLp G 2:=hf.indicator measurableSet_Iic.nullMeasurableSet
  have hF1:Integrable F:=hf1.indicator measurableSet_Ioi
  have hG1:Integrable G:=hf1.indicator measurableSet_Iic
  have hm:MeasurePreserving (fun y:ℝ=>y+a) volume volume:=measurePreserving_add_right volume a
  have hFt:MemLp (fun y=>F (y+a)) 2:=hF.comp_measurePreserving hm
  have hGt:MemLp (fun y=>G (y+a)) 2:=hG.comp_measurePreserving hm
  have hFt1:Integrable (fun y=>F (y+a)):=memLp_one_iff_integrable.mp ((memLp_one_iff_integrable.mpr hF1).comp_measurePreserving hm)
  have hGt1:Integrable (fun y=>G (y+a)):=memLp_one_iff_integrable.mp ((memLp_one_iff_integrable.mpr hG1).comp_measurePreserving hm)
  have hFp:∀ᵐ y∂volume,0<y∨F (y+a)=0:=ae_of_all _ fun y=>by
    by_cases h:0<y
    · exact Or.inl h
    · right;apply indicator_of_notMem;exact fun H=>h (by linarith [show a<y+a from H])
  have hGp:∀ᵐ y∂volume,y≤0∨G (y+a)=0:=ae_of_all _ fun y=>by
    by_cases h:y≤0
    · exact Or.inl h
    · right;apply indicator_of_notMem;exact fun H=>h (by linarith [show y+a≤a from H])
  have H:=lineHalfline_L4 hFt hGt hFt1 hGt1 hFp hGp
  have Hsum:(fun y=>F (y+a))+(fun y=>G (y+a))=fun y=>f (y+a):=by
    ext y
    exact congrFun he (y+a)
  rw[Hsum] at H
  simp_rw[lineInv_translate,norm_mul,linePhase_norm,one_mul] at H
  have hnon:0≤∫x,‖𝓕⁻ G x‖^4:=by positivity
  change (∫x,‖𝓕⁻ F x‖^4)≤_
  linarith

theorem lineInterval_L4 {f:ℝ→ℂ}(hf:MemLp f 2)(hf1:Integrable f){a b:ℝ}(hab:a≤b):
    (∫x,‖𝓕⁻ ((Ioc a b).indicator f) x‖^4)≤64*(∫x,‖𝓕⁻ f x‖^4):=by
  let F:ℝ→ℂ:=(Ioi a).indicator f
  let G:ℝ→ℂ:=(Ioi b).indicator F
  let H:ℝ→ℂ:=(Iic b).indicator F
  have he:H=(Ioc a b).indicator f:=by
    ext x
    by_cases h:a<x <;> by_cases k:x≤b <;> simp[H,F,h,k]
  have hF:MemLp F 2:=hf.indicator measurableSet_Ioi.nullMeasurableSet
  have hF1:Integrable F:=hf1.indicator measurableSet_Ioi
  -- The negative half-line has the same bound, by reflection.
  have hneg:∀g:ℝ→ℂ,MemLp g 2→Integrable g→∀c:ℝ,
        (∫x,‖𝓕⁻ ((Iic c).indicator g) x‖^4)≤8*(∫x,‖𝓕⁻ g x‖^4):=by
    intro g hg hg1 c
    let U:ℝ→ℂ:=(Ioi c).indicator g
    let V:ℝ→ℂ:=(Iic c).indicator g
    have hUV:U+V=g:=by
      ext x
      by_cases h:c<x
      · simp[U,V,h,not_le.mpr h]
      · simp[U,V,h,le_of_not_gt h]
    have hU:MemLp U 2:=hg.indicator measurableSet_Ioi.nullMeasurableSet
    have hV:MemLp V 2:=hg.indicator measurableSet_Iic.nullMeasurableSet
    have hU1:Integrable U:=hg1.indicator measurableSet_Ioi
    have hV1:Integrable V:=hg1.indicator measurableSet_Iic
    have hm:MeasurePreserving (fun y:ℝ=>y+c) volume volume:=measurePreserving_add_right volume c
    have hUp:∀ᵐ y∂volume,0<y∨U (y+c)=0:=ae_of_all _ fun y=>by
      by_cases h:0<y
      · exact Or.inl h
      · right;apply indicator_of_notMem;exact fun H=>h (by linarith [show c<y+c from H])
    have hVp:∀ᵐ y∂volume,y≤0∨V (y+c)=0:=ae_of_all _ fun y=>by
      by_cases h:y≤0
      · exact Or.inl h
      · right;apply indicator_of_notMem;exact fun H=>h (by linarith [show y+c≤c from H])
    have K:=lineHalfline_L4 (show MemLp (fun y=>U (y+c)) 2 from hU.comp_measurePreserving hm)
      (show MemLp (fun y=>V (y+c)) 2 from hV.comp_measurePreserving hm)
      (show Integrable (fun y=>U (y+c)) from memLp_one_iff_integrable.mp ((memLp_one_iff_integrable.mpr hU1).comp_measurePreserving hm))
      (show Integrable (fun y=>V (y+c)) from memLp_one_iff_integrable.mp ((memLp_one_iff_integrable.mpr hV1).comp_measurePreserving hm)) hUp hVp
    have Hsum:(fun y=>U (y+c))+(fun y=>V (y+c))=fun y=>g (y+c):=by ext y;exact congrFun hUV (y+c)
    rw[Hsum] at K
    simp_rw[lineInv_translate,norm_mul,linePhase_norm,one_mul] at K
    have hnon:0≤∫x,‖𝓕⁻ U x‖^4:=by positivity
    change (∫x,‖𝓕⁻ V x‖^4)≤_
    linarith
  have H1:=lineHalflineAt_L4 hf hf1 a
  have H2:=hneg F hF hF1 b
  change (∫x,‖𝓕⁻ H x‖^4)≤8*(∫x,‖𝓕⁻ F x‖^4) at H2
  rw[he] at H2
  dsimp [F] at H2
  linarith

end
end R532.CFJLZSelection
