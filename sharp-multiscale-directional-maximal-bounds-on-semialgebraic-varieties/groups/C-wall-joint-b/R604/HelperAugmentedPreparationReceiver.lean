module
public import R604.ActualGroupPreparationInterface
public import R604.HelperParamPolynomialBudget
public import R604.HelperAugmentedPreparedScalingClass
public import R604.HelperAugmentedBaseClass

@[expose] public section
namespace R604
open Set MeasureTheory Filter Polynomial
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 3000000

/-- Assemble the uniform algebraic preparation, the genuine prepared
multiscale estimates and the actual lower-dimensional group theorem.
The original finite labels, zero directions, signed normalization
and arbitrary positive real radii are preserved exactly. -/
theorem actual_augmented_group_preparation_receiver (m n s q LL PL LI PI:ℕ)(hm:1≤m)
    (Q pCount pDegree pL pI:ℕ[X])(CL CI:ℝ≥0∞)(hCL:CL≠⊤)(hCI:CI≠⊤)
    (hPrep:GroupPreparationAvailable m n (s+q) Q pCount pDegree)
    (hLower:AugmentedGroupSquareClass (m+1) n s q m LL PL pL CL)
    (hInd:AugmentedGroupSquareClass m n (s*(n+1)) q m LI PI pI CI):
    ∃L P0:ℕ,∃p:ℕ[X],∃C:ℝ≥0∞,C≠⊤∧AugmentedGroupSquareClass (m+1) n s q (m+1) L P0 p C:=by
  obtain ⟨LP,PP,pP,CP,hCP,HP⟩:=actual_uniform_prepared_augmented_scaled_class m n s q LI PI hm Q pI CI hCI hInd
  let pSum:ℕ[X]:=pL.comp pDegree+pP.comp pDegree
  let C:ℝ≥0∞:=196*CL+CP
  refine ⟨max LL LP,max PL PP,pCount*pSum,C,by dsimp [C];finiteness,?_⟩
  intro Ψ M hM hΨ hMD D S V hV E hES f
  let A0:=ENNReal.ofReal (M+1)
  have hA0:1≤A0:=by simpa [A0] using ENNReal.ofReal_le_ofReal (show 1≤M+1 by linarith)
  let P0:=max PL PP
  have hDL:jointPsiDerivativeClass Ψ LL M:=fun j hj y=>hMD j (hj.trans (le_max_left _ _)) y
  have hDP:jointPsiDerivativeClass Ψ LP M:=fun j hj y=>hMD j (hj.trans (le_max_right _ _)) y
  have hPL:A0^PL≤A0^P0:=pow_le_pow_right' hA0 (le_max_left _ _)
  have hPP:A0^PP≤A0^P0:=pow_le_pow_right' hA0 (le_max_right _ _)
  by_cases hN:E.Nonempty
  · obtain ⟨F,hFC,hCov,hPiece⟩:=hPrep hV E hES
    let N:=E.card
    let U:=groupScaleSquared (m+1) N*ENNReal.ofReal ‖f‖^2
    have hEach:∀J∈F,(∫⁻x,(augmentedPsiMaxRat Ψ J (fun z i=>V z (Fin.castAdd q i)) (fun z i=>V z (Fin.natAdd s i)) f x)^2∂volume)≤
        C*A0^P0*((pSum.eval D:ℕ):ℝ≥0∞)*U:=by
      intro J hJ
      have hSub:J⊆E:=by
        intro z hz
        rw [←hCov]
        exact Finset.mem_biUnion.mpr ⟨J,hJ,hz⟩
      have hJN:J.card≤E.card:=Finset.card_le_card hSub
      rcases hPiece J hJ with ⟨T,hT,hJT⟩|⟨P,hQ,c,hC⟩
      · have H:=hLower Ψ M hM hΨ hDL hT J hJT f
        have hP:(pL.eval (pDegree.eval D))≤pSum.eval D:=by simp [pSum,Polynomial.eval_comp]
        have hScale:groupScaleSquared m J.card≤196*groupScaleSquared (m+1) N:=
          (groupScaleSquared_mono_labels _ _ _ hJN).trans (groupScaleSquared_dim_mono (Nat.le_succ m) (Finset.one_le_card.mpr hN))
        have hP':((pL.eval (pDegree.eval D):ℕ):ℝ≥0∞)≤((pSum.eval D:ℕ):ℝ≥0∞):=by exact_mod_cast hP
        apply H.trans
        apply (mul_le_mul' (mul_le_mul' (mul_le_mul' (mul_le_mul' (le_refl CL) hPL) hP') hScale) le_rfl).trans
        calc
          _=196*CL*A0^P0*((pSum.eval D:ℕ):ℝ≥0∞)*U:=by dsimp [U];ring
          _≤_:=mul_le_mul' (mul_le_mul' (mul_le_mul' (le_self_add) le_rfl) le_rfl) le_rfl
      · by_cases hJ0:J.Nonempty
        · have hEq:∀x,augmentedPsiMaxRat Ψ (Finset.univ:Finset (↥J)) (fun z i=>V z.val (Fin.castAdd q i))
              (fun z i=>V z.val (Fin.natAdd s i)) f x=augmentedPsiMaxRat Ψ J (fun z i=>V z (Fin.castAdd q i)) (fun z i=>V z (Fin.natAdd s i)) f x:=by
            intro x
            have h:=augmentedPsiMaxRat_image Ψ (Finset.univ:Finset (↥J)) Subtype.val
              (fun z i=>V z.val (Fin.castAdd q i)) (fun z i=>V z.val (Fin.natAdd s i))
              (fun z i=>V z (Fin.castAdd q i)) (fun z i=>V z (Fin.natAdd s i)) (fun _ _=>rfl) (fun _ _=>rfl) f x
            have hJ:(Finset.univ:Finset (↥J)).image Subtype.val=J:=by ext z;simp
            rwa [hJ] at h
          simp_rw [←hEq]
          have hN':1≤Fintype.card (↥J):=by rw [Fintype.card_coe];exact Finset.one_le_card.mpr hJ0
          apply (HP Ψ M hM hΨ hDP P hQ hN' (fun z=>V z.val) c hC f).trans
          rw [Fintype.card_coe]
          have hP:(pP.eval (pDegree.eval D))≤pSum.eval D:=by simp [pSum,Polynomial.eval_comp]
          have hP':((pP.eval (pDegree.eval D):ℕ):ℝ≥0∞)≤((pSum.eval D:ℕ):ℝ≥0∞):=by exact_mod_cast hP
          have hCP':CP≤C:=by dsimp [C];exact le_add_self
          exact (mul_le_mul' (mul_le_mul' (mul_le_mul' (mul_le_mul' hCP' hPP) hP')
            (groupScaleSquared_mono_labels _ _ _ hJN)) le_rfl).trans_eq (by dsimp [N,U];ring)
        · have h:J=∅:=Finset.not_nonempty_iff_eq_empty.mp hJ0
          rw [h]
          simp [augmentedPsiMaxRat]
    have hCov':@Finset.biUnion _ _ (Classical.decEq _) F id=E:=by
      have hI:Classical.decEq (Ambient (m+1))=(inferInstance:DecidableEq (Ambient (m+1))):=Subsingleton.elim _ _
      rw [hI]
      exact hCov
    apply (lintegral_mono (augmentedPsiMaxRat_cover_square Ψ E F hCov' (fun z i=>V z (Fin.castAdd q i)) (fun z i=>V z (Fin.natAdd s i)) f)).trans
    rw [lintegral_finsetSum' _ (fun J _=>(augmentedPsiMaxRat_measurable Ψ J _ _ f).aemeasurable.pow_const 2)]
    calc
      _≤∑J∈F,C*A0^P0*((pSum.eval D:ℕ):ℝ≥0∞)*U:=Finset.sum_le_sum hEach
      _=C*A0^P0*((F.card:ℝ≥0∞)*((pSum.eval D:ℕ):ℝ≥0∞))*U:=by rw [Finset.sum_const,nsmul_eq_mul];ring
      _≤_:=by
        simp only [Polynomial.eval_mul,Nat.cast_mul]
        have hFC':(F.card:ℝ≥0∞)≤((pCount.eval D:ℕ):ℝ≥0∞):=by exact_mod_cast hFC
        exact (mul_le_mul' (mul_le_mul' (le_refl (C*A0^P0)) (mul_le_mul' hFC' le_rfl)) le_rfl).trans_eq (by dsimp [U,N];ring)
  · have h:E=∅:=Finset.not_nonempty_iff_eq_empty.mp hN
    subst E
    simp [augmentedPsiMaxRat]


end
end R604
