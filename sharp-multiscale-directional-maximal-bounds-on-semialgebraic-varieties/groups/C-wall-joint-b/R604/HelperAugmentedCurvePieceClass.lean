module
public import R604.HelperPsiReflectClass
public import R604.HelperAugmentedCurvePiece
@[expose] public section
namespace R604
open Set MeasureTheory Filter
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 1000000

theorem actual_joint_augmented_curve_piece_class (n s q:ℕ):
    ∃N P:ℕ,∃C:ℝ≥0∞,C≠⊤∧∀(Ψ:AmbientPacket s)(M:ℝ),0≤M→JointPsiUnitSupport Ψ→jointPsiDerivativeClass Ψ N M→∀{α:Type*}(E:Finset α)(t:α→ℝ)(v:ℝ→Fin (s+q)→Ambient (n+1))
      (H:JointCurvePiece E t v)(f:AmbientL2 (n+1)),
      (∫⁻x,(augmentedPsiMaxRat Ψ E (fun z i=>v (t z) (Fin.castAdd q i))
        (fun z i=>v (t z) (Fin.natAdd s i)) f x)^2∂volume)≤
         C*(ENNReal.ofReal (M+1))^P*(ENNReal.ofReal (Real.log (2+E.card)))^2*ENNReal.ofReal ‖f‖^2:=by
  obtain ⟨N1,P,C,hC,HC⟩:=actual_prepared_augmented_curve_labels_class n s q
  obtain ⟨N2,S,hS,HS⟩:=actual_unitPsi_kernel_class s
  let L:=ENNReal.ofReal (Real.log 2)^2
  have hL:L≠0:=pow_ne_zero _ (ENNReal.ofReal_pos.mpr (Real.log_pos (by norm_num))).ne'
  have hL':L≠⊤:=by unfold L;finiteness
  let A:ℝ≥0∞:=(ENNReal.ofReal S)^2*24^s/L
  let B0:ℝ≥0∞:=A+(Fintype.card (Fin s→Bool):ℝ≥0∞)*C
  have hB0:B0≠⊤:=by
    unfold B0 A
    have :=ENNReal.inv_ne_top.mpr hL
    exact ENNReal.add_ne_top.mpr ⟨by rw [div_eq_mul_inv];finiteness,by finiteness⟩
  refine ⟨max N1 N2,max P 2,B0,hB0,?_⟩
  intro Ψ M hM hΨ hD α E t v H f
  let D0:=ENNReal.ofReal (M+1)
  let B:=B0*D0^(max P 2)
  have hD0:1≤D0:=by simpa [D0] using ENNReal.ofReal_le_ofReal (show 1≤M+1 by linarith)
  have hD1:jointPsiDerivativeClass Ψ N1 M:=fun j hj y=>hD j (hj.trans (le_max_left _ _)) y
  have hD2:jointPsiDerivativeClass Ψ N2 M:=fun j hj y=>hD j (hj.trans (le_max_right _ _)) y
  have hK:=HS Ψ M hM hΨ hD2
  change _≤B*(ENNReal.ofReal (Real.log (2+E.card)))^2*ENNReal.ofReal ‖f‖^2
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
      apply (mul_le_mul' (pow_le_pow_left' hK 2) le_rfl).trans
      rw [ENNReal.ofReal_mul hS.le,mul_pow]
      have hMain:A*D0^2≤B:=mul_le_mul' le_self_add (pow_le_pow_right' hD0 (le_max_right _ _))
      have H':=mul_le_mul' hMain (show L≤(ENNReal.ofReal (Real.log (2+E.card)))^2 from
        pow_le_pow_left' (ENNReal.ofReal_le_ofReal hLog) 2)
      have hEq:A*D0^2*L=(ENNReal.ofReal S)^2*D0^2*24^s:=by
        unfold A;rw [div_eq_mul_inv]
        calc
          _=((ENNReal.ofReal S)^2*D0^2*24^s)*(L⁻¹*L):=by ac_rfl
          _=_:=by rw [ENNReal.inv_mul_cancel hL hL',mul_one]
      rwa [hEq] at H'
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
      _≤∑p:Fin s→Bool,C*D0^P*(ENNReal.ofReal (Real.log (2+E.card)))^2*ENNReal.ofReal ‖f‖^2:=
        Finset.sum_le_sum (fun p _=>HC (psiReflectPacket Ψ p hΨ) M hM (psiReflectPacket_unit Ψ p hΨ)
          (psiReflection_preserves_derivativeClass Ψ hΨ M hM hD1 p) E Q hac t hT f)
      _=(Fintype.card (Fin s→Bool):ℝ≥0∞)*C*D0^P*(ENNReal.ofReal (Real.log (2+E.card)))^2*ENNReal.ofReal ‖f‖^2:=by
        rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul];ring
      _≤_:=mul_le_mul' (mul_le_mul' (mul_le_mul' le_add_self (pow_le_pow_right' hD0 (le_max_left _ _))) le_rfl) le_rfl

end
end R604
