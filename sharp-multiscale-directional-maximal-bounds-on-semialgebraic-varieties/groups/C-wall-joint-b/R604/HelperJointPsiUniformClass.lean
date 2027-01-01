module
public import R604.PublicPaperVocabulary
public import R604.HelperPsiCompactNormalize
@[expose] public section
namespace R604
open Set Metric MeasureTheory FourierTransform
open scoped ENNReal ContDiff FourierTransform SchwartzMap
noncomputable section
set_option maxHeartbeats 1500000

-- Source declaration relocated unchanged to PublicPaperVocabulary: jointPsiDerivativeClass

theorem jointPsiFormal_uniform_class {s d:ℕ}(N:ℕ)(Q:ℝ)(hQ:1≤Q):
    ∃A:ℝ,0≤A∧∀(Ψ:AmbientPacket s)(M:ℝ),0≤M→jointPsiDerivativeClass Ψ N M→
    ∀(a:Fin s→Ambient d→L[ℝ]ℝ)(B:ℝ)(hB:1≤B),(∀i,‖a i‖≤Q)→
    ∀j≤N,∀y,‖iteratedFDeriv ℝ j (jointPsiFormalPacket Ψ a B hB) y‖≤A*(M+1)^(d+1):=by
  let K:ℝ:=((s:ℝ)+1)*Q
  have hK:0≤K:=by dsimp [K];positivity
  let C:=1+∑j∈Finset.range (N+1),(K^j+SchwartzMap.seminorm ℝ 0 j smoothExtraCutoff)
  have hC:0≤C:=by dsimp [C];positivity
  let I:Finset (Unit⊕Fin d):=Finset.univ
  let A:ℝ:=∑j∈Finset.range (N+1),∑p∈I.sym j,((p:Multiset (Unit⊕Fin d)).countPerms:ℝ)*C^I.card
  refine ⟨A,by dsimp [A];positivity,fun Ψ M hM hΨ a B hB ha j hj y=>?_⟩
  let F:Unit⊕Fin d→Ambient d→ℂ:=Sum.elim
    (fun _ y=>Ψ (jointPsiLinearMap a y))
    (fun i y=>smoothExtraCutoff (B⁻¹*y i))
  have hF:∀i∈I,ContDiff ℝ ∞ (F i):=by
    intro i hi
    cases i with
    | inl u=>exact (Ψ.smooth ⊤).comp (jointPsiLinearMap a).contDiff
    | inr i=>exact (smoothExtraCutoff.smooth ⊤).comp (((B⁻¹:ℝ) • jointCoord d i):Ambient d→L[ℝ]ℝ).contDiff
  have hMC:0≤C*(M+1):=by positivity
  have hBound:∀i∈I,∀j≤N,∀x,‖iteratedFDeriv ℝ j (F i) x‖≤C*(M+1):=by
    intro i hi j hj x
    have hP:K^j+SchwartzMap.seminorm ℝ 0 j smoothExtraCutoff≤
        ∑k∈Finset.range (N+1),(K^k+SchwartzMap.seminorm ℝ 0 k smoothExtraCutoff):=
      Finset.single_le_sum (f:=fun k=>K^k+SchwartzMap.seminorm ℝ 0 k smoothExtraCutoff)
        (fun _ _=>by positivity) (Finset.mem_range.mpr (by omega))
    cases i with
    | inl u=>
      change ‖iteratedFDeriv ℝ j (Function.comp (Ψ:Ambient s→ℂ) (jointPsiLinearMap a)) x‖≤_
      rw [(jointPsiLinearMap a).iteratedFDeriv_comp_right (Ψ.smooth ⊤) x (by simp)]
      apply (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
      simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
      apply (mul_le_mul (hΨ j hj _) (pow_le_pow_left₀ (norm_nonneg _) (jointPsiLinearMap_bound a (by linarith) ha) j) (by positivity) hM).trans
      have hKj:K^j≤C:=by dsimp [C];linarith [apply_nonneg (SchwartzMap.seminorm ℝ 0 j) smoothExtraCutoff]
      calc
        _≤M*C:=mul_le_mul_of_nonneg_left hKj hM
        _≤_:=by nlinarith
    | inr i=>
      let L:Ambient d→L[ℝ] ℝ:=B⁻¹ • jointCoord d i
      have hL:‖L‖≤1:=by
        unfold L
        rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (by linarith))]
        exact (mul_le_mul (inv_le_one_of_one_le₀ hB) (jointCoord_norm i) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
      apply (line_packet_linear_derivative smoothExtraCutoff L j x).trans
      have H:=mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hL j) (apply_nonneg _ _ : 0≤SchwartzMap.seminorm ℝ 0 j smoothExtraCutoff)
      rw [one_pow,mul_one] at H
      have H':SchwartzMap.seminorm ℝ 0 j smoothExtraCutoff≤C:=by dsimp [C];linarith [pow_nonneg hK j]
      exact H.trans (H'.trans (by nlinarith))
  have hEq:(fun y=>∏i∈I,F i y)=(jointPsiFormalPacket Ψ a B hB:Ambient d→ℂ):=by
    funext y
    unfold I F
    rw [Fintype.prod_sum_type,jointPsiFormalPacket_apply,jointPsiFormalValue]
    simp
  rw [←hEq]
  apply (finite_product_derivative_uniform I N hMC F hF hBound j hj y).trans
  simp only [mul_pow]
  have hCard:I.card=d+1:=by simp [I,Nat.add_comm]
  rw [←Finset.sum_mul,hCard]
  unfold A
  rw [hCard]
  rw [←mul_assoc,Finset.sum_mul]

  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact Finset.single_le_sum (f:=fun j=>∑p∈I.sym j,((p:Multiset (Unit⊕Fin d)).countPerms:ℝ)*C^(d+1))
    (fun _ _=>by positivity) (Finset.mem_range.mpr (by omega))

theorem jointPsiFormalKernel_uniform_class {s d:ℕ}(Q:ℝ)(hQ:1≤Q):
    ∃N:ℕ,∃C:ℝ,0<C∧∀(Ψ:AmbientPacket s)(M:ℝ),0≤M→jointPsiDerivativeClass Ψ N M→
      ∀(a:Fin s→Ambient d→L[ℝ]ℝ)(B:ℝ)(hB:1≤B),(∀i,‖a i‖≤Q)→
      kernelDyadicConstant (𝓕⁻ (jointPsiFormalPacket Ψ a B hB))≤C*(M+1)^(d+1)*B^N:=by
  obtain ⟨N,C,hC,H⟩:=actual_kernel_uniform_compact d
  obtain ⟨A,hA,HD⟩:=jointPsiFormal_uniform_class (s:=s) (d:=d) N Q hQ
  refine ⟨N,C*(2*((d:ℝ)+1))^N*(A+1),by positivity,fun Ψ M hM hΨ a B hB ha=>?_⟩
  have hR:1≤2*((d:ℝ)+1)*B:=by
    have H0:1≤(d:ℝ)+1:=by linarith [Nat.cast_nonneg (α:=ℝ) d]
    nlinarith [mul_le_mul H0 hB (by norm_num) (by positivity)]
  have h:=H (jointPsiFormalPacket Ψ a B hB) _ (A*(M+1)^(d+1)) hR (by positivity)
    (jointPsiFormalValue_support Ψ a hB) (HD Ψ M hM hΨ a B hB ha)
  apply h.trans
  rw [mul_pow]
  have hP:1≤(M+1)^(d+1):=one_le_pow₀ (by linarith)
  have h0:A*(M+1)^(d+1)≤(A+1)*(M+1)^(d+1):=by nlinarith
  calc
    _≤C*((2*((d:ℝ)+1))^N*B^N)*((A+1)*(M+1)^(d+1)):=mul_le_mul_of_nonneg_left h0 (by positivity)
    _=_:=by ring

end
end R604
