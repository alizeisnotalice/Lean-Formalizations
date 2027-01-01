module
public import R604.HelperAugmentedDescentClass
public import R604.ActualSamplingConcavity
@[expose] public section
namespace R604
open Set MeasureTheory Filter Polynomial
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 1000000

/-- The actual sampling estimate with the literal lower-dimensional
joint-packet bound as its input. The expectation error is obtained from
the genuine spectral probability, not included in that input. -/
theorem actual_augmented_sampling_power_class (m n s q:ℕ):
    ∃N L0 P0:ℕ,∃C:ℝ≥0∞,C≠⊤∧∀(Ψ:AmbientPacket s)(M:ℝ),0≤M→(hΨ:JointPsiUnitSupport Ψ)→jointPsiDerivativeClass Ψ L0 M→∀{E r:ℕ}{α:Type*}[Finite α]
    (P:SamplingPreparedCell m (n+1) (s+q) E α)(Q:ℕ[X])(hQ:P.K≤((Q.eval E:ℕ):ℝ))
    (L:Finset α)(f:AmbientL2 (n+1))(hf:f≠0)(T:ℝ≥0∞)(e:ℝ)(he:0<e)(he1:e≤1),
    let B:=samplingAnalyticBudget m (n+1) (s+q) P.b Q (augmentedRootBudget m (n+1) E)
    let hB:=samplingAnalyticBudget_ge_one m (n+1) (s+q) (augmentedRootBudget m (n+1) E) P.b Q
    let D:=(augmentedSampleCarrierPoly m (n+1) s q P.b).eval E
    (∀(I:Fin s→Finset (Fin (s*(n+1))))(p:Fin (s*(n+1))→Bool)
      (A:Finset α)(S:Set (Ambient m))(W:Ambient m→Fin (s*(n+1)+q)→Ambient (n+1)),
      A⊆L→GroupCarrier D m S W→(∀z∈A,P.y z∈S)→
      (∫⁻x,(augmentedPsiMaxRat (normalizedTermPacket Ψ I B hB p) A
        (fun z i=>W (P.y z) (Fin.castAdd q i)) (fun z i=>W (P.y z) (Fin.natAdd (s*(n+1)) i)) f x)^2∂volume)≤T*(A.card:ℝ≥0∞)^e*ENNReal.ofReal ‖f‖^2)→
    (∫⁻x,(augmentedPsiMaxRat Ψ L (augmentedSmoothOriginal P) (augmentedSignOriginal P) f x)^2∂volume)≤
      2*( (2:ℝ≥0∞)^2* (Fintype.card (Fin s→Finset (Fin (s*(n+1)))):ℝ≥0∞)*
        (Fintype.card (Fin (s*(n+1))→Bool):ℝ≥0∞)*
        (((augmentedSampleCountPoly m (n+1) s q P.b).eval E*(r+1):ℕ):ℝ≥0∞)^(1-e)*(L.card:ℝ≥0∞)^e*T+
        C*(ENNReal.ofReal (M+1))^P0*(ENNReal.ofReal B)^N*(L.card:ℝ≥0∞)*((r+1:ℕ):ℝ≥0∞)⁻¹)*ENNReal.ofReal ‖f‖^2:=by
  obtain ⟨N,L0,P0,C,hC,H⟩:=actual_augmentedComparison_descent_class n s q (s*(n+1)) 1
  refine ⟨N,L0,P0,C,hC,?_⟩
  intro Ψ M hM hΨ hMD E r α _ P Q hQ L f hf T e he he1
  dsimp only
  intro hIH
  let B:=samplingAnalyticBudget m (n+1) (s+q) P.b Q (augmentedRootBudget m (n+1) E)
  let hB:=samplingAnalyticBudget_ge_one m (n+1) (s+q) (augmentedRootBudget m (n+1) E) P.b Q
  obtain ⟨F,g,J,hΨF,hFB,hBad,hReg⟩:=actual_augmented_sampling_geometry_ae Ψ hΨ P Q hQ (r:=r) f hf
  let μ:=actualSpectralProbability f
  letI:IsProbabilityMeasure μ:=actualSpectralProbability_isProbability f hf
  let ν:=Measure.pi (fun _:Fin r=>μ)
  let U:ℝ≥0∞:=ENNReal.ofReal ‖f‖^2
  let K:ℝ≥0∞:=(2:ℝ≥0∞)^2* (Fintype.card (Fin s→Finset (Fin (s*(n+1)))):ℝ≥0∞)*
        (Fintype.card (Fin (s*(n+1))→Bool):ℝ≥0∞)*
        (((augmentedSampleCountPoly m (n+1) s q P.b).eval E*(r+1):ℕ):ℝ≥0∞)^(1-e)*(L.card:ℝ≥0∞)^e*T
  let A:=C*(ENNReal.ofReal (M+1))^P0*(ENNReal.ofReal B)^N
  let err:=fun R:Fin r→Ambient (n+1)=>∑z∈L,μ (actualFiberMarkBad (P.D z) (P.t z) (actualSampleRadius (P.D z) (P.t z) R))
  let Left:ℝ≥0∞:=∫⁻x,(augmentedPsiMaxRat Ψ L (augmentedSmoothOriginal P) (augmentedSignOriginal P) f x)^2∂volume
  have hErrMeas:Measurable err:=by unfold err;exact Finset.measurable_sum _ (fun z _=>actualSampleBadMass_measurable (P.D z) (P.hac z) (P.ht z) μ)
  have hPt:∀ᵐR∂ν,Left≤2*((K+A*err R)*U):=by
    filter_upwards [hReg] with R hR
    have hh:=H Ψ M hM hΨ hMD (F R) (hΨF R) L (g R) f
    have hCount:(L.image (g R)).card≤((augmentedSampleCountPoly m (n+1) s q P.b).eval E*(r+1):ℕ):=
      (Finset.card_le_card (fun _ hx=>by obtain ⟨z,hz,rfl⟩:=Finset.mem_image.mp hx;exact hR.2.1 z)).trans hR.1
    have hOne:∀I:Fin s→Finset (Fin (s*(n+1))),∀p:Fin (s*(n+1))→Bool,
      ∀a∈L.image (g R),(∫⁻x,(augmentedPsiMaxRat (normalizedTermPacket (F R).Ψ I (F R).B (F R).hB p)
        (comparisonGroup (g R) L a) (F R).w (F R).signAt f x)^2∂volume)≤T*((comparisonGroup (g R) L a).card:ℝ≥0∞)^e*U:=by
      intro I p a ha
      have haJ:a∈J R:=by obtain ⟨z,hz,rfl⟩:=Finset.mem_image.mp ha;exact hR.2.1 z
      obtain ⟨S,W,hS,hW⟩:=hR.2.2 a haJ
      let A0:=comparisonGroup (g R) L a
      have hSub:A0⊆L:=fun _ hz=>(Finset.mem_filter.mp hz).1
      have hY:∀z∈A0,P.y z∈S:=fun z hz=>(hW z (Finset.mem_filter.mp hz).2).1
      have hV:∀z∈A0,(F R).w z=(fun i=>W (P.y z) (Fin.castAdd q i)):=by
        intro z hz;funext i;rw [(hW z (Finset.mem_filter.mp hz).2).2];simp
      have hU:∀z∈A0,(F R).signAt z=(fun i=>W (P.y z) (Fin.natAdd (s*(n+1)) i)):=by
        intro z hz;funext i;rw [(hW z (Finset.mem_filter.mp hz).2).2];simp
      have hEq:∀x,augmentedPsiMaxRat (normalizedTermPacket (F R).Ψ I (F R).B (F R).hB p) A0 (F R).w (F R).signAt f x=
        augmentedPsiMaxRat (normalizedTermPacket Ψ I B hB p) A0 (fun z i=>W (P.y z) (Fin.castAdd q i))
          (fun z i=>W (P.y z) (Fin.natAdd (s*(n+1)) i)) f x:=by
        intro x
        have hψ:normalizedTermPacket (F R).Ψ I (F R).B (F R).hB p=normalizedTermPacket Ψ I B hB p:=by
          congr 1
          · exact hΨF R
          · exact hFB R
        rw [hψ]
        unfold augmentedPsiMaxRat
        congr 1;funext z
        congr 1;funext hz
        rw [hV z hz,hU z hz]
      change (∫⁻x,(augmentedPsiMaxRat (normalizedTermPacket (F R).Ψ I (F R).B (F R).hB p) A0 (F R).w (F R).signAt f x)^2∂volume)≤_
      simp_rw [hEq]
      exact hIH I p A0 S W hSub hS hY
    have hComp:(2:ℝ≥0∞)^2*(∑I:Fin s→Finset (Fin (s*(n+1))),∑p:Fin (s*(n+1))→Bool,∑a∈L.image (g R),∫⁻x,
        (augmentedPsiMaxRat (normalizedTermPacket (F R).Ψ I (F R).B (F R).hB p) (comparisonGroup (g R) L a) (F R).w (F R).signAt f x)^2∂volume)≤K*U:=by
      apply (mul_le_mul' le_rfl (Finset.sum_le_sum (fun I _=>Finset.sum_le_sum (fun p _=>Finset.sum_le_sum (fun a ha=>hOne I p a ha))))).trans
      have hInner:∑a∈L.image (g R),T*((comparisonGroup (g R) L a).card:ℝ≥0∞)^e*U≤
        T*(((augmentedSampleCountPoly m (n+1) s q P.b).eval E*(r+1):ℕ):ℝ≥0∞)^(1-e)*(L.card:ℝ≥0∞)^e*U:=by
        rw [←Finset.sum_mul,←Finset.mul_sum]
        apply mul_le_mul' ?_ le_rfl
        apply (mul_le_mul' le_rfl (sampling_card_concavity (g R) L he he1)).trans
        have hCount':((L.image (g R)).card:ℝ≥0∞)≤(((augmentedSampleCountPoly m (n+1) s q P.b).eval E*(r+1):ℕ):ℝ≥0∞):=by exact_mod_cast hCount
        exact (mul_le_mul' le_rfl (mul_le_mul' (ENNReal.rpow_le_rpow hCount' (by linarith:0≤1-e)) le_rfl)).trans_eq (by ac_rfl)
      apply (mul_le_mul' le_rfl (Finset.sum_le_sum (fun I _=>Finset.sum_le_sum (fun p _=>hInner)))).trans_eq
      simp only [Finset.sum_const,nsmul_eq_mul,Finset.card_univ]
      unfold K
      ring
    have hErr:∑z∈L,ENNReal.ofReal ‖(F R).proj z f‖^2=err R*U:=by
      unfold err U;rw [Finset.sum_mul]
      apply Finset.sum_congr rfl;intro z hz
      unfold ActualAugmentedComparisonFamily.proj
      rw [actualSpectralProbability_projection_energy f hf,hBad R z]
    apply hh.trans
    rw [hErr]
    have hCost:C*(ENNReal.ofReal (M+1))^P0*(ENNReal.ofReal (F R).B)^N*(err R*U)=A*(err R*U):=by unfold A B; rw [hFB R]
    rw [hCost]
    exact mul_le_mul' le_rfl ((add_le_add hComp le_rfl).trans_eq (by ring))
  have hU:U≠⊤:=by unfold U;finiteness
  have hA:A≠⊤:=by unfold A;finiteness
  have hConst:(∫⁻_:Fin r→Ambient (n+1),Left∂ν)=Left:=by simp [ν]
  change Left≤2*(K+A*(L.card:ℝ≥0∞)*((r+1:ℕ):ℝ≥0∞)⁻¹)*U
  rw [←hConst]
  apply (lintegral_mono_ae hPt).trans
  rw [lintegral_const_mul' _ _ (by norm_num: (2:ℝ≥0∞)≠⊤),
      lintegral_mul_const' _ _ hU,lintegral_add_left measurable_const,lintegral_const,lintegral_const_mul _ hErrMeas]
  simp only [measure_univ,mul_one]
  have hMass:=actualSampling_total_bad_mass (r:=r) L P.a P.c P.t P.D (fun z _=>P.hac z) (fun z _=>P.ht z) μ
  apply (mul_le_mul' le_rfl (mul_le_mul' (add_le_add le_rfl (mul_le_mul' le_rfl hMass)) le_rfl)).trans_eq
  ring

end
end R604
