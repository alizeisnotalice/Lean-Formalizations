module
public import R604.HelperAugmentedPsiScale
public import R604.HelperAugmentedCurveLog
public import R604.ActualGeneralCurveGroupBound
@[expose] public section
namespace R604
open Set MeasureTheory Filter
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 1000000

theorem augmentedPsiMaxRat_image {n s q:ℕ}{α β:Type*}[DecidableEq β](Ψ:AmbientPacket s)
    (E:Finset α)(t:α→β)(v:α→Fin s→Ambient n)(u:α→Fin q→Ambient n)
    (w:β→Fin s→Ambient n)(U:β→Fin q→Ambient n)(hv:∀z∈E,v z=w (t z))(hu:∀z∈E,u z=U (t z))
    (f:AmbientL2 n)(x:Ambient n):
    augmentedPsiMaxRat Ψ E v u f x=augmentedPsiMaxRat Ψ (E.image t) w U f x:=by
  unfold augmentedPsiMaxRat
  apply le_antisymm
  · apply iSup_le;intro z
    apply iSup_le;intro hz
    rw [hv z hz,hu z hz]
    exact le_iSup_of_le (t z) (le_iSup_of_le (Finset.mem_image_of_mem t hz) le_rfl)
  · apply iSup_le;intro y
    apply iSup_le;intro hy
    obtain ⟨z,hz,rfl⟩:=Finset.mem_image.mp hy
    rw [←hv z hz,←hu z hz]
    exact le_iSup_of_le z (le_iSup_of_le hz le_rfl)

theorem augmentedPsiMaxRat_cover_square {n s q:ℕ}{α:Type*}(Ψ:AmbientPacket s)
    (E:Finset α)(F:Finset (Finset α))(hF:F.biUnion id=E)(v:α→Fin s→Ambient n)(u:α→Fin q→Ambient n)
    (f:AmbientL2 n)(x:Ambient n):
    (augmentedPsiMaxRat Ψ E v u f x)^2≤∑J∈F,(augmentedPsiMaxRat Ψ J v u f x)^2:=by
  simp_rw [augmentedPsiMaxRat,ENNReal.iSup_pow_of_ne_zero (by norm_num:2≠0)]
  apply iSup_le;intro z
  apply iSup_le;intro hz
  rw [←hF] at hz
  obtain ⟨J,hJ,hzJ⟩:=Finset.mem_biUnion.mp hz
  apply iSup_le;intro r
  apply iSup_le;intro hr
  let W:=fun K=>(augmentedPsiMaxRat Ψ K v u f x)^2
  apply LE.le.trans (b:=W J)
  · unfold W augmentedPsiMaxRat
    simp_rw [ENNReal.iSup_pow_of_ne_zero (by norm_num:2≠0)]
    exact le_iSup_of_le z (le_iSup_of_le hzJ (le_iSup_of_le r (le_iSup_of_le hr le_rfl)))
  · simpa [W,augmentedPsiMaxRat,ENNReal.iSup_pow_of_ne_zero (by norm_num:2≠0)] using
      Finset.single_le_sum (f:=W) (fun _ _=>zero_le) hJ

theorem actual_prepared_augmented_curve_labels (n s q:ℕ)(Ψ:AmbientPacket s)(hΨ:JointPsiUnitSupport Ψ):
    ∃C:ℝ≥0∞,C≠⊤∧∀{α:Type*}(E:Finset α){a c:ℝ}(D:Fin (s+q)→FiberChainData (n+1) a c)
      (hac:a<c)(t:α→ℝ)(ht:∀z∈E,t z∈Ioo a c)(f:AmbientL2 (n+1)),
      (∫⁻x,(augmentedPsiMaxRat Ψ E (fun z=>curveDirections (augmentedCurveSmooth (q:=q) D) (t z))
        (fun z=>curveDirections (augmentedCurveSign (s:=s) D) (t z)) f x)^2∂volume)≤
           C*(ENNReal.ofReal (Real.log (2+E.card)))^2*ENNReal.ofReal ‖f‖^2:=by
  obtain ⟨C,hC,H⟩:=actual_prepared_augmented_curve_log_square n s q Ψ hΨ
  refine ⟨C,hC,?_⟩
  intro α E a c D hac t ht f
  simp_rw [augmentedPsiMaxRat_image Ψ E t _ _ _ _ (fun _ _=>rfl) (fun _ _=>rfl) f]
  have hT:∀u∈E.image t,u∈Ioo a c:=by
    intro u hu
    obtain ⟨z,hz,rfl⟩:=Finset.mem_image.mp hu
    exact ht z hz
  have HH:=H D hac (E.image t) hT f
  have hCard:(E.image t).card≤E.card:=Finset.card_image_le
  have hReal:Real.log (2+((E.image t).card:ℝ))≤Real.log (2+(E.card:ℝ)):=
    Real.log_le_log (by positivity) (by exact_mod_cast Nat.add_le_add_left hCard 2)
  exact HH.trans (mul_le_mul' (mul_le_mul' le_rfl (pow_le_pow_left' (ENNReal.ofReal_le_ofReal hReal) 2)) le_rfl)

end
end R604
