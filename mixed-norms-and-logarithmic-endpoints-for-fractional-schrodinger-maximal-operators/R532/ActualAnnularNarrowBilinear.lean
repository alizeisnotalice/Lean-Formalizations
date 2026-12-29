module
public import R532.ActualAnnularRestrictedForward

@[expose] public section
namespace R532.AnnularPhase
open Set MeasureTheory Filter Function
open scoped ENNReal NNReal BigOperators Classical Interval
noncomputable section
variable {E:Set ℝ}

theorem cutoff_variation_bound (A dA:ℝ→ℂ)(s t B:ℝ)(hst:s≤t)(hLen:t-s≤4)(hB:0≤B)
    (hD:ContinuousOn dA (Icc s t))(hSup:∀x∈Icc s t,‖A x‖≤B∧‖dA x‖≤B):
    variation A dA s t≤5*B:=by
  unfold variation
  rw[intervalIntegral.integral_of_le hst]
  have H:∫x in Ioc s t,‖dA x‖≤∫_ in Ioc s t,B:=by
    apply setIntegral_mono_on (hD.norm.integrableOn_Icc.mono_set Ioc_subset_Icc_self) (integrableOn_const (by simp : volume (Ioc s t) ≠ ⊤)) measurableSet_Ioc
    exact fun x hx=>(hSup x (Ioc_subset_Icc_self hx)).2
  rw[setIntegral_const,Real.volume_real_Ioc,smul_eq_mul,max_eq_left (sub_nonneg.mpr hst)] at H
  have hT:‖A t‖≤B:=(hSup t ⟨hst,le_rfl⟩).1
  nlinarith[mul_le_mul_of_nonneg_right hLen hB]

theorem dyadicForward_bilinear_bound
    (P:AnnularPhase (-2) 2)(G:AnnularGraph E)(hE:MeasurableSet E)(hVol:volume E≠⊤)
    (χ ψ dA dA':ℝ→ℂ)(hχ:Measurable χ)(hψ:Measurable ψ)(hφ:Measurable P.phi)
    (hA:ContinuousOn (cutoffSquare χ) (Icc (-2:ℝ) 2))(hdA:ContinuousOn dA (Icc (-2:ℝ) 2))
    (hDA:∀x∈Icc (-2:ℝ) 2,HasDerivAt (cutoffSquare χ) (dA x) x)
    (hA':ContinuousOn (cutoffSquare ψ) (Icc (-2:ℝ) 2))(hdA':ContinuousOn dA' (Icc (-2:ℝ) 2))
    (hDA':∀x∈Icc (-2:ℝ) 2,HasDerivAt (cutoffSquare ψ) (dA' x) x)
    (s t s' t':ℝ)(hs:-2≤s)(ht:t≤2)(hst:s≤t)(hs':-2≤s')(ht':t'≤2)(hst':s'≤t')
    (hχSupp:∀ξ∉Ioc s t,χ ξ=0)(hψSupp:∀ξ∉Ioc s' t',ψ ξ=0)
    (c:ℝ)(hc:0<c)(hSep:∀x∈Icc s t,∀y∈Icc s' t',c≤|P.dphi x-P.dphi y|)
    (B D C:ℝ)(hB:0≤B)(hD:0≤D)(hC:0≤C)(hχB:∀ξ,‖χ ξ‖≤D)(hψB:∀ξ,‖ψ ξ‖≤D)
    (hSup:∀x∈Icc (-2:ℝ) 2,‖cutoffSquare χ x‖≤B∧‖dA x‖≤B)
    (hSup':∀x∈Icc (-2:ℝ) 2,‖cutoffSquare ψ x‖≤B∧‖dA' x‖≤B)
    (hC0:5*B≤C)(hC1:(20+10*Real.sqrt ((2*P.M+1)/P.c))*(5*B)≤C)
    (hC2:4/annularSeparationConstant P.M c*(5*B)≤C)
    (g f:AnnularL2 baseν)(j k:ℕ)(hk:k<2^j)(hr:annularFreqWidth j≤1):
    ∫u in E,(‖P.dyadicForward G χ g j k u‖*‖P.fullForward G ψ f u‖)^2≤
      (8*C^2*(Real.sqrt G.W)^3*Real.sqrt (annularFreqWidth j))*
        ((∫ξ in Ioc (annularFreqLeft j k) (annularFreqLeft j (k+1)),‖measurableLpRep g ξ‖^2)*‖f‖^2):=by
  let l:=annularFreqLeft j k
  let r:=annularFreqLeft j (k+1)
  let a:=max l s
  let b:=min r t
  have hBds:=annularFreqLeft_bounds j k hk
  have hLen:r-l=annularFreqWidth j:=by unfold l r annularFreqLeft;push_cast;ring
  have hW:0<G.W:=by linarith[G.hW]
  have hC':0≤8*C^2*(Real.sqrt G.W)^3*Real.sqrt (annularFreqWidth j):=by positivity
  by_cases hab:a≤b
  · have ha:-2≤a:=hBds.1.trans (le_max_left _ _)
    have hb:b≤2:=(min_le_left _ _).trans hBds.2
    have hsub:Icc a b⊆Icc s t:=fun x hx=>⟨(le_max_right _ _).trans hx.1,hx.2.trans (min_le_right _ _)⟩
    have hsub':Icc a b⊆Icc (-2:ℝ) 2:=fun x hx=>⟨ha.trans hx.1,hx.2.trans hb⟩
    have hsub2:Icc s' t'⊆Icc (-2:ℝ) 2:=fun x hx=>⟨hs'.trans hx.1,hx.2.trans ht'⟩
    let P1:=P.restrict a b hsub'
    let P2:=P.restrict s' t' hsub2
    have hSubI:Ioc a b⊆Ioc l r:=fun x hx=>⟨(le_max_left _ _).trans_lt hx.1,hx.2.trans (min_le_left _ _)⟩
    have hSubI':Ioc s' t'⊆Ioc (-2:ℝ) 2:=fun x hx=>⟨hs'.trans_lt hx.1,hx.2.trans ht'⟩
    have hχ0:∀ξ∈Ioc l r,ξ∉Ioc a b→χ ξ=0:=by
      intro ξ hξ hno
      apply hχSupp
      intro H
      apply hno
      exact ⟨max_lt hξ.1 H.1,le_min hξ.2 H.2⟩
    have hF:∀u,P.dyadicForward G χ g j k u=
      annularFiniteForward (volume.restrict (Ioc a b)) (P1.frequencyKernel G χ) (measurableLpRep g) u:=fun u=>
      P.restrictedForward_eq G χ g l r a b ha hb hab hχ0 hSubI u
    have hF':∀u,P.fullForward G ψ f u=
      annularFiniteForward (volume.restrict (Ioc s' t')) (P2.frequencyKernel G ψ) (measurableLpRep f) u:=fun u=>
      P.restrictedForward_eq G ψ f (-2) 2 s' t' hs' ht' hst' (fun ξ _ h=>hψSupp ξ h) hSubI' u
    have hS:∀x∈Icc a b,∀y∈Icc s' t',c≤|P1.dphi x-P2.dphi y|:=fun x hx y hy=>hSep x (hsub hx) y hy
    have hBase:Ioc a b⊆Ioc (-2:ℝ) 2:=fun x hx=>⟨ha.trans_lt hx.1,hx.2.trans hb⟩
    have hDyBase:Ioc l r⊆Ioc (-2:ℝ) 2:=fun x hx=>⟨hBds.1.trans_lt hx.1,hx.2.trans hBds.2⟩
    have h1:MemLp (measurableLpRep g) 2 (volume.restrict (Ioc a b)):=
      (measurableLpRep_memLp g).mono_measure (Measure.restrict_mono hBase le_rfl)
    have h2:MemLp (measurableLpRep f) 2 (volume.restrict (Ioc s' t')):=
      (measurableLpRep_memLp f).mono_measure (Measure.restrict_mono hSubI' le_rfl)
    have hV1:=cutoff_variation_bound (cutoffSquare χ) dA a b B hab (by linarith) hB (hdA.mono hsub') (fun x hx=>hSup x (hsub' hx))
    have hV2:=cutoff_variation_bound (cutoffSquare ψ) dA' s' t' B hst' (by linarith) hB (hdA'.mono hsub2) (fun x hx=>hSup' x (hsub2 hx))
    have H:=P1.graph_bilinear2_square P2 G hab hst' (annularFreqWidth j) P.M c (annularFreqWidth_pos _) hr
      (by linarith[le_max_left l s,min_le_left r t]) (by linarith) P.hM hc le_rfl le_rfl hS
      χ ψ dA dA' hχ hψ hφ hφ (hA.mono hsub') (hdA.mono hsub') (fun x hx=>hDA x (hsub' hx))
      (hA'.mono hsub2) (hdA'.mono hsub2) (fun x hx=>hDA' x (hsub2 hx))
      (5*B) C D (by positivity) hC hD hχB hψB
      (fun x hx=>(hSup x (hsub' hx)).1.trans (by linarith))
      (fun x hx=>(hSup' x (hsub2 hx)).1.trans (by linarith)) hV1 hV2 hC0 hC1 hC1 hC2
      E hE subset_rfl hVol (measurableLpRep g) (measurableLpRep f) (measurableLpRep_measurable g) (measurableLpRep_measurable f) h1 h2
    simp_rw[hF,hF',←norm_mul]
    refine H.trans (mul_le_mul_of_nonneg_left ?_ hC')
    apply mul_le_mul
    · apply setIntegral_mono_set
      · exact (measurableLpRep_memLp g).norm.integrable_sq.mono_measure (Measure.restrict_mono hDyBase le_rfl)
      · exact ae_of_all _ fun _=>sq_nonneg _
      · exact ae_of_all _ hSubI
    · rw[←measurableLpRep_energy f]
      exact setIntegral_mono_set (measurableLpRep_memLp f).norm.integrable_sq (ae_of_all _ fun _=>sq_nonneg _) (ae_of_all _ hSubI')
    · exact integral_nonneg fun _=>sq_nonneg _
    · exact integral_nonneg fun _=>sq_nonneg _
  · have hZero:∀u,P.dyadicForward G χ g j k u=0:=by
      intro u
      unfold dyadicForward annularFiniteForward
      have he:∀ξ,P.intervalTest G χ (fun _=>l) (fun _=>r) u ξ=0:=by
        intro ξ
        by_cases hξ:ξ∈Ioc l r
        · rw[intervalTest,indicator_of_mem hξ,frequencyKernel,hχSupp ξ,zero_mul]
          intro H
          have H1:a<ξ:=max_lt hξ.1 H.1
          have H2:ξ≤b:=le_min hξ.2 H.2
          exact hab (H1.le.trans H2)
        · exact indicator_of_notMem hξ _
      change (∫ξ,P.intervalTest G χ (fun _=>l) (fun _=>r) u ξ*g ξ∂baseν)=0
      simp only[he,zero_mul,integral_zero]
    simp only[hZero,norm_zero,zero_mul,zero_pow (by decide:2≠0),integral_zero]
    exact mul_nonneg hC' (mul_nonneg (integral_nonneg fun _=>sq_nonneg _) (sq_nonneg _))
end
end R532.AnnularPhase
