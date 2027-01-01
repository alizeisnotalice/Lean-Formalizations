module
public import R604.ActualGroupPreparationInterface
public import R604.ActualGroupDimensionChartReceiver

@[expose] public section
namespace R604
open Set MeasureTheory Filter Polynomial
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 3000000

theorem groupMaximal_subtype_eq {a n s:ℕ}(J:Finset (Ambient a))(V:Ambient a→Fin s→Ambient n):
    groupMaximal (Finset.univ:Finset (↥J)) (fun z=>V z.val)=groupMaximal J V:=by
  have h:=actual_group_image_eq (Finset.univ:Finset (↥J)) Subtype.val (fun z=>V z.val) V (fun _ _=>rfl)
  have hJ:(Finset.univ:Finset (↥J)).image Subtype.val=J:=by ext z;simp
  rwa [hJ] at h

/-- Assemble the uniform algebraic preparation, the genuine prepared
multiscale estimates and the actual lower-dimensional group theorem.
The original finite labels, zero directions, signed normalization
and arbitrary positive real radii are preserved exactly. -/
theorem actual_group_preparation_receiver (m n s:ℕ)(hm:1≤m)
    (Q pCount pDegree pL pI:ℕ[X])(CL CI:ℝ≥0∞)(hCL:CL≠⊤)(hCI:CI≠⊤)
    (hPrep:GroupPreparationAvailable m n s Q pCount pDegree)
    (hLower:GroupSquareBound (m+1) n s m pL CL)
    (hInd:GroupSquareBound m n (s*(n+1)) m pI CI):
    ∃p:ℕ[X],∃C:ℝ≥0∞,C≠⊤∧GroupSquareBound (m+1) n s (m+1) p C:=by
  obtain ⟨pP,CP,hCP,HP⟩:=actual_uniform_prepared_group_bound m n s hm Q pI CI hCI hInd
  let pSum:ℕ[X]:=pL.comp pDegree+pP.comp pDegree
  let C:ℝ≥0∞:=196*CL+CP
  refine ⟨pCount*pSum,C,by dsimp [C];finiteness,?_⟩
  intro D S V hV E hES f
  by_cases hN:E.Nonempty
  · obtain ⟨F,hFC,hCov,hPiece⟩:=hPrep hV E hES
    let N:=E.card
    let U:=groupScaleSquared (m+1) N*ENNReal.ofReal ‖f‖^2
    have hEach:∀J∈F,(∫⁻x,(groupMaximal J V f x)^2∂volume)≤
        C*((pSum.eval D:ℕ):ℝ≥0∞)*U:=by
      intro J hJ
      have hSub:J⊆E:=by
        intro z hz
        rw [←hCov]
        exact Finset.mem_biUnion.mpr ⟨J,hJ,hz⟩
      have hJN:J.card≤E.card:=Finset.card_le_card hSub
      rcases hPiece J hJ with ⟨T,hT,hJT⟩|⟨P,hQ,c,hC⟩
      · have H:=hLower hT J hJT f
        have hP:(pL.eval (pDegree.eval D))≤pSum.eval D:=by simp [pSum,Polynomial.eval_comp]
        have hScale:groupScaleSquared m J.card≤196*groupScaleSquared (m+1) N:=
          (groupScaleSquared_mono_labels _ _ _ hJN).trans (groupScaleSquared_dim_mono (Nat.le_succ m) (Finset.one_le_card.mpr hN))
        have hP':((pL.eval (pDegree.eval D):ℕ):ℝ≥0∞)≤((pSum.eval D:ℕ):ℝ≥0∞):=by exact_mod_cast hP
        apply H.trans
        apply (mul_le_mul' (mul_le_mul' (mul_le_mul' (le_refl CL) hP') hScale) le_rfl).trans
        calc
          _=196*CL*((pSum.eval D:ℕ):ℝ≥0∞)*U:=by dsimp [U];ring
          _≤_:=mul_le_mul' (mul_le_mul' (le_self_add) le_rfl) le_rfl
      · by_cases hJ0:J.Nonempty
        · rw [←groupMaximal_subtype_eq]
          have hComp:=actual_group_labels_scaled_le (Finset.univ:Finset (↥J)) (fun z=>V z.val) P.original c
            (fun z _ i=>hC z i) f
          apply (lintegral_mono_ae (hComp.mono (fun _ hx=>pow_le_pow_left' hx 2))).trans
          have hN':1≤Fintype.card (↥J):=by rw [Fintype.card_coe];exact Finset.one_le_card.mpr hJ0
          apply (HP P hQ hN' f).trans
          rw [Fintype.card_coe]
          have hP:(pP.eval (pDegree.eval D))≤pSum.eval D:=by simp [pSum,Polynomial.eval_comp]
          have hP':((pP.eval (pDegree.eval D):ℕ):ℝ≥0∞)≤((pSum.eval D:ℕ):ℝ≥0∞):=by exact_mod_cast hP
          have hCP':CP≤C:=by dsimp [C];exact le_add_self
          exact (mul_le_mul' (mul_le_mul' (mul_le_mul' hCP' hP')
            (groupScaleSquared_mono_labels _ _ _ hJN)) le_rfl).trans_eq (by dsimp [N,U];ring)
        · have h:J=∅:=Finset.not_nonempty_iff_eq_empty.mp hJ0
          rw [h]
          simp [groupMaximal]
    have hCov':@Finset.biUnion _ _ (Classical.decEq _) F id=E:=by
      have hI:Classical.decEq (Ambient (m+1))=(inferInstance:DecidableEq (Ambient (m+1))):=Subsingleton.elim _ _
      rw [hI]
      exact hCov
    apply (lintegral_mono (groupMaximal_cover_square E F hCov' V f)).trans
    rw [lintegral_finsetSum' _ (fun J _=>(groupMaximalL2_aemeasurable J V f).pow_const 2)]
    calc
      _≤∑J∈F,C*((pSum.eval D:ℕ):ℝ≥0∞)*U:=Finset.sum_le_sum hEach
      _=C*((F.card:ℝ≥0∞)*((pSum.eval D:ℕ):ℝ≥0∞))*U:=by rw [Finset.sum_const,nsmul_eq_mul];ring
      _≤_:=by
        simp only [Polynomial.eval_mul,Nat.cast_mul]
        have hFC':(F.card:ℝ≥0∞)≤((pCount.eval D:ℕ):ℝ≥0∞):=by exact_mod_cast hFC
        exact (mul_le_mul' (mul_le_mul' (le_refl C) (mul_le_mul' hFC' le_rfl)) le_rfl).trans_eq (by dsimp [U,N];ring)
  · have h:E=∅:=Finset.not_nonempty_iff_eq_empty.mp hN
    subst E
    simp [groupMaximal]

/-- Induction in the genuine parameter dimension, including dimension
zero and one without any preparation premise. The sole remaining
hypothesis is the explicit, separate geometric preparation theorem
in each nontrivial dimension; no analytic estimate is postulated. -/
theorem actual_group_all_dimensions_receiver
    (hPrep:∀m n s:ℕ,1≤m→∃Q pCount pDegree:ℕ[X],GroupPreparationAvailable m n s Q pCount pDegree)
    (k:ℕ):∀a n s:ℕ,∃p:ℕ[X],∃C:ℝ≥0∞,C≠⊤∧GroupSquareBound a n s k p C:=by
  induction k using Nat.strong_induction_on with
  | ind k ih=>
    intro a n s
    by_cases h0:k=0
    · subst k
      exact actual_groupSquareBound_zero a n s
    by_cases h1:k=1
    · subst k
      exact actual_groupSquareBound_one a n s
    have hk:2≤k:=by omega
    let m:=k-1
    have hm:1≤m:=by dsimp [m];omega
    have hkM:k=m+1:=by dsimp [m];omega
    have hmK:m<k:=by omega
    apply actual_group_chart_bound_receiver
    intro j hj
    by_cases hjK:j<k
    · exact ih j hjK j n s
    have hjEq:j=k:=le_antisymm hj (le_of_not_gt hjK)
    subst j
    obtain ⟨Q,pCount,pDegree,hP⟩:=hPrep m n s hm
    obtain ⟨pL,CL,hCL,hL⟩:=ih m hmK (m+1) n s
    obtain ⟨pI,CI,hCI,hI⟩:=ih m hmK m n (s*(n+1))
    obtain ⟨p,C,hC,H⟩:=actual_group_preparation_receiver m n s hm Q pCount pDegree pL pI CL CI hCL hCI hP hL hI
    have HH:GroupSquareBound k n s k p C :=
      @Eq.mp (GroupSquareBound (m+1) n s (m+1) p C) (GroupSquareBound k n s k p C)
        (congrArg (fun l=>GroupSquareBound l n s l p C) hkM.symm) H
    exact ⟨p,C,hC,HH⟩

end
end R604
