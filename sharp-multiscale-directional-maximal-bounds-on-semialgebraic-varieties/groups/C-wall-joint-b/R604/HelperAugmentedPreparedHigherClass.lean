module
public import R604.HelperAugmentedScaleClass
public import R604.HelperAugmentedPrepared2PolynomialClass
@[expose] public section
namespace R604
open Set MeasureTheory Filter Polynomial
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 4000

theorem actual_prepared_augmented_higher_class (m n s q L P0:ℕ)(hm:2≤m)
    (b:Fin (s+q)→ℕ)(Q pL:ℕ[X])(CL:ℝ≥0∞)(hCL:CL≠⊤)
    (hInd:AugmentedGroupSquareClass m n (s*(n+1)) q m L P0 pL CL):
    ∃L' P':ℕ,∃p:ℕ[X],∃C:ℝ≥0∞,C≠⊤∧
    ∀(Ψ:AmbientPacket s)(M:ℝ),0≤M→JointPsiUnitSupport Ψ→jointPsiDerivativeClass Ψ L' M→
    ∀{E:ℕ}{α:Type*}[Fintype α](P:SamplingPreparedCell m (n+1) (s+q) E α)(hb:P.b=b)
      (hQ:P.K≤((Q.eval E:ℕ):ℝ))(hN:1≤Fintype.card α)(f:AmbientL2 (n+1)),
      (∫⁻x,(augmentedPsiMaxRat Ψ Finset.univ (augmentedSmoothOriginal P) (augmentedSignOriginal P) f x)^2∂volume)≤
        C*(ENNReal.ofReal (M+1))^P'*((p.eval E:ℕ):ℝ≥0∞)*groupScaleSquared (m+1) (Fintype.card α)*ENNReal.ofReal ‖f‖^2:=by
  obtain ⟨N,L0,P1,C0,hC0,H⟩:=actual_augmented_sampling_power_class m n s q
  let d:=s*(n+1)
  obtain ⟨A,hA,HA⟩:=actual_normalized_term_class_cost s d L P0
  let c:=ENNReal.ofReal (samplingAnalyticConstant m (n+1) (s+q) b)
  let pB:ℕ[X]:=(samplingAnalyticPoly m (n+1) (s+q) b Q).comp (samplingRootPoly m (n+1))
  let pA:=augmentedSampleCountPoly m (n+1) s q b
  let pD:=pL.comp (augmentedSampleCarrierPoly m (n+1) s q b)
  let p:=pB^(L*P0)*pD*(1+pA)+pB^N
  let K:ℝ≥0∞:=(2:ℝ≥0∞)^2*(Fintype.card (Fin s→Finset (Fin d)):ℝ≥0∞)*(Fintype.card (Fin d→Bool):ℝ≥0∞)
  let C1:=3*K*CL*(ENNReal.ofReal A)^P0*c^(L*P0)
  let C2:=C0*c^N
  let C:=2*(C1+C2)
  refine ⟨max L L0,max ((d+1)*P0) P1,p,C,by unfold C C1 C2 K c;finiteness,?_⟩
  intro Ψ M hM hΨ hD E α _ P hb hQ hN f
  by_cases hf:f=0
  · subst f
    have H0:=actual_augmentedPsi_finite_square Ψ (Finset.univ:Finset α) (augmentedSmoothOriginal P) (augmentedSignOriginal P) (0:AmbientL2 (n+1))
    simpa using H0
  have hDL:jointPsiDerivativeClass Ψ L M:=fun j hj y=>hD j (hj.trans (le_max_left _ _)) y
  have hDL0:jointPsiDerivativeClass Ψ L0 M:=fun j hj y=>hD j (hj.trans (le_max_right _ _)) y
  let a:=ENNReal.ofReal (M+1)
  have ha:1≤a:=by simpa [a] using ENNReal.ofReal_le_ofReal (show 1≤M+1 by linarith)
  let B:=samplingAnalyticBudget m (n+1) (s+q) P.b Q (augmentedRootBudget m (n+1) E)
  let hB:=samplingAnalyticBudget_ge_one m (n+1) (s+q) (augmentedRootBudget m (n+1) E) P.b Q
  let D:=(augmentedSampleCarrierPoly m (n+1) s q P.b).eval E
  let e:ℝ:=((m:ℝ)-1)/(m:ℝ)
  have hmR:(2:ℝ)≤m:=by exact_mod_cast hm
  have he:0<e:=div_pos (by linarith) (by positivity)
  have he1:e≤1:=(div_le_one (by positivity)).mpr (by linarith)
  let T:=CL*((ENNReal.ofReal A)^P0*a^((d+1)*P0)*(ENNReal.ofReal B)^(L*P0))*((pL.eval D:ℕ):ℝ≥0∞)
  have hIH:∀(I:Fin s→Finset (Fin d))(u:Fin d→Bool)(F:Finset α)(S:Set (Ambient m))
      (W:Ambient m→Fin (d+q)→Ambient (n+1)),F⊆Finset.univ→GroupCarrier D m S W→(∀z∈F,P.y z∈S)→
      (∫⁻x,(augmentedPsiMaxRat (normalizedTermPacket Ψ I B hB u) F (fun z i=>W (P.y z) (Fin.castAdd q i))
         (fun z i=>W (P.y z) (Fin.natAdd d i)) f x)^2∂volume)≤T*(F.card:ℝ≥0∞)^e*ENNReal.ofReal ‖f‖^2:=by
    intro I u F S W hF hW hY
    let ψ:=normalizedTermPacket Ψ I B hB u
    obtain ⟨R,hR,hψ,hCost⟩:=HA Ψ M hM hDL I B hB u
    let J:=F.image P.y
    have hJ:∀z∈J,z∈S:=by
      intro z hz;obtain ⟨v,hv,rfl⟩:=Finset.mem_image.mp hz;exact hY v hv
    have hEq:∀x,augmentedPsiMaxRat ψ F (fun z i=>W (P.y z) (Fin.castAdd q i))
        (fun z i=>W (P.y z) (Fin.natAdd d i)) f x=
        augmentedPsiMaxRat ψ J (fun z i=>W z (Fin.castAdd q i)) (fun z i=>W z (Fin.natAdd d i)) f x:=by
      intro x
      exact augmentedPsiMaxRat_image (n:=n+1) (s:=d) (q:=q) ψ F P.y
        (fun z i=>W (P.y z) (Fin.castAdd q i)) (fun z i=>W (P.y z) (Fin.natAdd d i))
        (fun z i=>W z (Fin.castAdd q i)) (fun z i=>W z (Fin.natAdd d i))
        (fun _ _=>rfl) (fun _ _=>rfl) f x
    change (∫⁻x,(augmentedPsiMaxRat ψ F (fun z i=>W (P.y z) (Fin.castAdd q i)) (fun z i=>W (P.y z) (Fin.natAdd d i)) f x)^2∂volume)≤_
    simp_rw [hEq]
    apply (hInd ψ R hR (normalizedTermPacket_unit Ψ I B hB u) hψ hW J hJ f).trans
    have hCard:J.card≤F.card:=Finset.card_image_le
    have hScale:groupScaleSquared m J.card≤(F.card:ℝ≥0∞)^e:=by
      simp [groupScaleSquared,show m≠0 by omega,show m≠1 by omega,e]
      exact ENNReal.rpow_le_rpow (by exact_mod_cast hCard) he.le
    exact mul_le_mul' (mul_le_mul' (mul_le_mul' (mul_le_mul' le_rfl hCost) le_rfl) hScale) le_rfl
  let k:=m+1
  obtain ⟨r,hr,hScale,hTerm⟩:=higherDimensional_scale_ennreal hN (k:=k) (by dsimp [k];omega)
  have hPower:((k:ℝ)-2)/((k:ℝ)-1)=e:=by dsimp [k,e];push_cast;rw [show (m:ℝ)+1-2=(m:ℝ)-1 by ring,show (m:ℝ)+1-1=(m:ℝ) by ring]
  rw [hPower] at hScale
  let z:ℝ≥0∞:=(Fintype.card α:ℝ≥0∞)^(((k:ℝ)-1)/(k:ℝ))
  have hH:=H Ψ M hM hΨ hDL0 (r:=r) P Q hQ Finset.univ f hf T e he he1 hIH
  rw [Finset.card_univ] at hH
  have hBval:ENNReal.ofReal B=c*((pB.eval E:ℕ):ℝ≥0∞):=by
    unfold B pB augmentedRootBudget samplingAnalyticBudget c
    rw [hb,Polynomial.eval_comp,ENNReal.ofReal_mul ((samplingAnalyticConstant_ge_one m (n+1) (s+q) b).trans' zero_le_one),ENNReal.ofReal_natCast]
  rw [hb] at hH
  let aB:ℝ≥0∞:=((pB.eval E:ℕ):ℝ≥0∞)
  let aA:ℝ≥0∞:=((pA.eval E:ℕ):ℝ≥0∞)
  let aD:ℝ≥0∞:=((pD.eval E:ℕ):ℝ≥0∞)
  have hT:T=CL*((ENNReal.ofReal A)^P0*a^((d+1)*P0)*(c*aB)^(L*P0))*aD:=by
    unfold T aD pD D;rw [hBval,hb];simp [aB,pB,Polynomial.eval_comp]
  have hGroup:(((augmentedSampleCountPoly m (n+1) s q b).eval E*(r+1):ℕ):ℝ≥0∞)^(1-e)*(Fintype.card α:ℝ≥0∞)^e≤(1+aA)*(3*z):=by
    rw [Nat.cast_mul,ENNReal.mul_rpow_of_nonneg _ _ (by linarith:0≤1-e),mul_assoc]
    exact mul_le_mul' (ennreal_rpow_le_one_add (by linarith:0≤1-e) (by linarith:1-e≤1)) hScale
  have hCost0:K*((((augmentedSampleCountPoly m (n+1) s q b).eval E*(r+1):ℕ):ℝ≥0∞)^(1-e)*(Fintype.card α:ℝ≥0∞)^e*T)≤
      C1*a^((d+1)*P0)*(aB^(L*P0)*aD*(1+aA))*z:=by
    rw [hT,mul_pow]
    apply (mul_le_mul' le_rfl (mul_le_mul' hGroup le_rfl)).trans_eq
    unfold C1;ring
  have hCost1:C0*a^P1*(ENNReal.ofReal B)^N*(Fintype.card α:ℝ≥0∞)*((r+1:ℕ):ℝ≥0∞)⁻¹≤C2*a^P1*aB^N*z:=by
    rw [hBval,mul_pow,mul_assoc (C0*a^P1*(c^N*aB^N))]
    apply (mul_le_mul' le_rfl hTerm).trans_eq
    unfold C2;ring
  have hZ:groupScaleSquared (m+1) (Fintype.card α)=z:=by
    simp [groupScaleSquared,k,z,show m+1≠0 by omega,show m+1≠1 by omega,show m≠0 by omega]
  have hP1:a^((d+1)*P0)≤a^(max ((d+1)*P0) P1):=pow_le_pow_right' ha (le_max_left _ _)
  have hP2:a^P1≤a^(max ((d+1)*P0) P1):=pow_le_pow_right' ha (le_max_right _ _)
  have hMain: (∫⁻x,(augmentedPsiMaxRat Ψ Finset.univ (augmentedSmoothOriginal P) (augmentedSignOriginal P) f x)^2∂volume)≤
      2*(C1*a^((d+1)*P0)*(aB^(L*P0)*aD*(1+aA))*z+C2*a^P1*aB^N*z)*ENNReal.ofReal ‖f‖^2:=by
    apply hH.trans
    apply mul_le_mul' (mul_le_mul' le_rfl (add_le_add ?_ ?_)) le_rfl
    · simpa [K,d,mul_assoc] using hCost0
    · simpa [a,B,hb] using hCost1
  rw [hZ]
  apply hMain.trans
  apply (mul_le_mul' (mul_le_mul' le_rfl (add_le_add (mul_le_mul' (mul_le_mul' (mul_le_mul' (show C1≤C1+C2 from le_self_add) hP1) le_rfl) le_rfl)
     (mul_le_mul' (mul_le_mul' (mul_le_mul' (show C2≤C1+C2 from le_add_self) hP2) le_rfl) le_rfl))) le_rfl).trans_eq
  unfold C p aB aA aD a
  simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_one,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_one]
  ring

end
end R604
