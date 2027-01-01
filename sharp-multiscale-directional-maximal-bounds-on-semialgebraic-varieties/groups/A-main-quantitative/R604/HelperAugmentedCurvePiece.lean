module
public import R604.HelperAugmentedCurveLabels
@[expose] public section
namespace R604
open Set MeasureTheory Filter
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 1000000

theorem finite_iSup_square_le_sum {ι:Type*}[Fintype ι](F:ι→ℝ≥0∞):
    (⨆i,F i)^2≤∑i,F i^2:=by
  rw [ENNReal.iSup_pow_of_ne_zero (by norm_num:2≠0)]
  exact iSup_le (fun i=>Finset.single_le_sum (f:=fun i=>F i^2) (fun _ _=>zero_le) (Finset.mem_univ i))

theorem actual_joint_augmented_curve_piece (n s q:ℕ)(Ψ:AmbientPacket s)(hΨ:JointPsiUnitSupport Ψ):
    ∃C:ℝ≥0∞,C≠⊤∧∀{α:Type*}(E:Finset α)(t:α→ℝ)(v:ℝ→Fin (s+q)→Ambient (n+1))
      (H:JointCurvePiece E t v)(f:AmbientL2 (n+1)),
      (∫⁻x,(augmentedPsiMaxRat Ψ E (fun z i=>v (t z) (Fin.castAdd q i))
        (fun z i=>v (t z) (Fin.natAdd s i)) f x)^2∂volume)≤
         C*(ENNReal.ofReal (Real.log (2+E.card)))^2*ENNReal.ofReal ‖f‖^2:=by
  choose C hC HC using fun p:Fin s→Bool=>actual_prepared_augmented_curve_labels n s q (psiReflectPacket Ψ p hΨ) (psiReflectPacket_unit Ψ p hΨ)
  let L:=ENNReal.ofReal (Real.log 2)^2
  have hL:L≠0:=pow_ne_zero _ (ENNReal.ofReal_pos.mpr (Real.log_pos (by norm_num))).ne'
  have hL':L≠⊤:=by unfold L;finiteness
  let A:ℝ≥0∞:=(jointPsiKernelBound Ψ)^2*24^s/L
  let B:ℝ≥0∞:=A+∑p,C p
  have hK:=jointPsiKernelBound_ne_top Ψ
  have hB:B≠⊤:=by
    unfold B A
    have :=ENNReal.inv_ne_top.mpr hL
    exact ENNReal.add_ne_top.mpr ⟨by rw [div_eq_mul_inv];finiteness,ENNReal.sum_ne_top.mpr (fun p _=>hC p)⟩
  refine ⟨B,hB,?_⟩
  intro α E t v H f
  rcases H with ⟨w,hW⟩|⟨a,c,hac,Q,scale,hT,hScale⟩
  · let vs:Fin s→Ambient (n+1):=fun i=>w (Fin.castAdd q i)
    let us:Fin q→Ambient (n+1):=fun i=>w (Fin.natAdd s i)
    have hEq:=augmentedPsiMaxRat_image Ψ E (fun _=>()) (fun z i=>v (t z) (Fin.castAdd q i))
        (fun z i=>v (t z) (Fin.natAdd s i)) (fun _=>vs) (fun _=>us)
        (fun z hz=>by funext i;rw [hW z hz]) (fun z hz=>by funext i;rw [hW z hz]) f
    simp_rw [hEq]
    have hPt:∀x,augmentedPsiMaxRat Ψ (E.image (fun _=>())) (fun _=>vs) (fun _=>us) f x≤
        augmentedPsiMaxRat Ψ ({()}:Finset Unit) (fun _=>vs) (fun _=>us) f x:=by
      intro x
      unfold augmentedPsiMaxRat
      apply iSup_le;intro z
      apply iSup_le;intro hz
      exact le_iSup_of_le z (le_iSup_of_le (by simp) le_rfl)
    apply (lintegral_mono (fun x=>pow_le_pow_left' (hPt x) 2)).trans
    apply (actual_augmentedPsi_singleton_square Ψ vs us f).trans
    have hLog:Real.log 2≤Real.log (2+(E.card:ℝ)):=Real.log_le_log (by norm_num) (by linarith [Nat.cast_nonneg (α:=ℝ) E.card])
    have hBL:(jointPsiKernelBound Ψ)^2*24^s≤B*(ENNReal.ofReal (Real.log (2+E.card)))^2:=by
      have H':=mul_le_mul' (show A≤B from le_self_add) (show L≤(ENNReal.ofReal (Real.log (2+E.card)))^2 from
        pow_le_pow_left' (ENNReal.ofReal_le_ofReal hLog) 2)
      dsimp only [A] at H'
      rwa [div_eq_mul_inv,mul_assoc,ENNReal.inv_mul_cancel hL hL',mul_one] at H'
    exact mul_le_mul' hBL le_rfl
  · let w:α→Fin (s+q)→Ambient (n+1):=fun z=>curveDirections Q (t z)
    have hW:∀z∈E,∀i,v (t z) i=scale (t z) i • w z i:=by
      intro z hz i
      rw [hScale z hz i]
      unfold w curveDirections
      rw [chainExtended_agrees (Q i) hac 0 (Nat.zero_le _) (hT z hz)]
    let ws:=fun z=>curveDirections (augmentedCurveSmooth (q:=q) Q) (t z)
    let us:=fun z=>curveDirections (augmentedCurveSign (s:=s) Q) (t z)
    have hComp:=actual_augmentedPsi_scaled_le Ψ hΨ E
      (fun z i=>v (t z) (Fin.castAdd q i)) ws (fun z i=>v (t z) (Fin.natAdd s i)) us
      (fun z i=>scale (t z) (Fin.castAdd q i)) (fun z i=>scale (t z) (Fin.natAdd s i))
      (fun z hz i=>hW z hz (Fin.castAdd q i)) (fun z hz i=>hW z hz (Fin.natAdd s i)) f
    apply (lintegral_mono_ae (hComp.mono (fun x hx=>(pow_le_pow_left' hx 2).trans (finite_iSup_square_le_sum _)))).trans
    rw [lintegral_finsetSum' _ (fun p _=>(augmentedPsiMaxRat_measurable _ _ _ _ _).aemeasurable.pow_const 2)]
    calc
      _≤∑p,C p*(ENNReal.ofReal (Real.log (2+E.card)))^2*ENNReal.ofReal ‖f‖^2:=
        Finset.sum_le_sum (fun p _=>HC p E Q hac t hT f)
      _=(∑p,C p)*(ENNReal.ofReal (Real.log (2+E.card)))^2*ENNReal.ofReal ‖f‖^2:=by rw [Finset.sum_mul,Finset.sum_mul]
      _≤_:=mul_le_mul' (mul_le_mul' le_add_self le_rfl) le_rfl

end
end R604
