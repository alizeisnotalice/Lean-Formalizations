module
public import R604.HelperJointPsiFormal

@[expose] public section
namespace R604
open Set Metric MeasureTheory FourierTransform
open scoped ENNReal NNReal ContDiff FourierTransform SchwartzMap
noncomputable section
set_option maxHeartbeats 1000000

theorem ambient_packet_linear_derivative {s d:ℕ}(Ψ:AmbientPacket s)
    (L:Ambient d→L[ℝ] Ambient s)(j:ℕ)(x:Ambient d):
    ‖iteratedFDeriv ℝ j (fun y=>Ψ (L y)) x‖≤SchwartzMap.seminorm ℝ 0 j Ψ*‖L‖^j:=by
  rw [show (fun y:Ambient d=>Ψ (L y))=Function.comp (Ψ:Ambient s→ℂ) (L:Ambient d→Ambient s) by rfl,
    L.iteratedFDeriv_comp_right (Ψ.smooth ⊤) x (by simp)]
  apply (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  exact mul_le_mul_of_nonneg_right (SchwartzMap.norm_iteratedFDeriv_le_seminorm ℝ Ψ j _) (by positivity)

def jointPsiDerivativeBudget {s:ℕ}(Ψ:AmbientPacket s)(d N:ℕ)(Q:ℝ):ℝ:=
  1+∑j∈Finset.range (N+1),
    (SchwartzMap.seminorm ℝ 0 j Ψ*(((s:ℝ)+1)*Q)^j+SchwartzMap.seminorm ℝ 0 j smoothExtraCutoff)

theorem jointPsiDerivativeBudget_nonneg {s:ℕ}(Ψ:AmbientPacket s)(d N:ℕ){Q:ℝ}(hQ:0≤Q):
    0≤jointPsiDerivativeBudget Ψ d N Q:=by
  unfold jointPsiDerivativeBudget
  positivity

theorem jointPsiFormal_derivative_uniform {s d:ℕ}(Ψ:AmbientPacket s)(N:ℕ)(Q:ℝ)(hQ:1≤Q):
    ∃A:ℝ,0≤A∧∀(a:Fin s→Ambient d→L[ℝ] ℝ)(B:ℝ)(hB:1≤B),
      (∀i,‖a i‖≤Q)→∀j≤N,∀y,‖iteratedFDeriv ℝ j (jointPsiFormalPacket Ψ a B hB) y‖≤A:=by
  let C:=jointPsiDerivativeBudget Ψ d N Q
  have hC:0≤C:=jointPsiDerivativeBudget_nonneg Ψ d N (by linarith)
  let I:Finset (Unit⊕Fin d):=Finset.univ
  let A:ℝ:=∑j∈Finset.range (N+1),∑p∈I.sym j,((p:Multiset (Unit⊕Fin d)).countPerms:ℝ)*C^I.card
  refine ⟨A,by dsimp [A];positivity,fun a B hB ha j hj y=>?_⟩
  let F:Unit⊕Fin d→Ambient d→ℂ:=Sum.elim
    (fun _ y=>Ψ (jointPsiLinearMap a y))
    (fun i y=>smoothExtraCutoff (B⁻¹*y i))
  have hF:∀i∈I,ContDiff ℝ ∞ (F i):=by
    intro i hi
    cases i with
    | inl u=>exact (Ψ.smooth ⊤).comp (jointPsiLinearMap a).contDiff
    | inr i=>exact (smoothExtraCutoff.smooth ⊤).comp (((B⁻¹:ℝ) • jointCoord d i):Ambient d→L[ℝ]ℝ).contDiff
  have hBound:∀i∈I,∀j≤N,∀x,‖iteratedFDeriv ℝ j (F i) x‖≤C:=by
    intro i hi j hj x
    let K:ℝ:=((s:ℝ)+1)*Q
    have hK:0≤K:=by dsimp [K];positivity
    have hP:SchwartzMap.seminorm ℝ 0 j Ψ*K^j+SchwartzMap.seminorm ℝ 0 j smoothExtraCutoff≤
      ∑k∈Finset.range (N+1),(SchwartzMap.seminorm ℝ 0 k Ψ*K^k+SchwartzMap.seminorm ℝ 0 k smoothExtraCutoff):=
      Finset.single_le_sum (f:=fun k=>SchwartzMap.seminorm ℝ 0 k Ψ*K^k+SchwartzMap.seminorm ℝ 0 k smoothExtraCutoff)
        (fun _ _=>by positivity) (Finset.mem_range.mpr (by omega))
    cases i with
    | inl u=>
      apply (ambient_packet_linear_derivative Ψ (jointPsiLinearMap a) j x).trans
      have hL:‖jointPsiLinearMap a‖≤K:=jointPsiLinearMap_bound a (by linarith) ha
      have H:=mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hL j) (apply_nonneg _ _ : 0≤SchwartzMap.seminorm ℝ 0 j Ψ)
      apply H.trans
      dsimp [C,jointPsiDerivativeBudget]
      linarith [apply_nonneg (SchwartzMap.seminorm ℝ 0 j) smoothExtraCutoff]
    | inr i=>
      let L:Ambient d→L[ℝ] ℝ:=B⁻¹ • jointCoord d i
      have hL:‖L‖≤1:=by
        unfold L
        rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (by linarith))]
        exact (mul_le_mul (inv_le_one_of_one_le₀ hB) (jointCoord_norm i) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
      apply (line_packet_linear_derivative smoothExtraCutoff L j x).trans
      have H:=mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hL j) (apply_nonneg _ _ : 0≤SchwartzMap.seminorm ℝ 0 j smoothExtraCutoff)
      rw [one_pow,mul_one] at H
      apply H.trans
      dsimp [C,jointPsiDerivativeBudget]
      linarith [mul_nonneg (apply_nonneg (SchwartzMap.seminorm ℝ 0 j) Ψ) (pow_nonneg hK j)]
  have hEq:(fun y=>∏i∈I,F i y)=(jointPsiFormalPacket Ψ a B hB:Ambient d→ℂ):=by
    funext y
    unfold I F
    rw [Fintype.prod_sum_type,jointPsiFormalPacket_apply,jointPsiFormalValue]
    simp
  rw [←hEq]
  exact (finite_product_derivative_uniform I N hC F hF hBound j hj y).trans
    (Finset.single_le_sum (f:=fun j=>∑p∈I.sym j,((p:Multiset (Unit⊕Fin d)).countPerms:ℝ)*C^I.card)
      (fun _ _=>by positivity) (Finset.mem_range.mpr (by omega)))

theorem jointPsiFormalKernel_uniform {s d:ℕ}(Ψ:AmbientPacket s)(Q:ℝ)(hQ:1≤Q):
    ∃N:ℕ,∃C:ℝ,0<C∧∀(a:Fin s→Ambient d→L[ℝ] ℝ)(B:ℝ)(hB:1≤B),
      (∀i,‖a i‖≤Q)→kernelDyadicConstant (𝓕⁻ (jointPsiFormalPacket Ψ a B hB))≤C*B^N:=by
  obtain ⟨N,C,hC,H⟩:=actual_kernel_uniform_compact d
  obtain ⟨A,hA,HD⟩:=jointPsiFormal_derivative_uniform Ψ N Q hQ
  refine ⟨N,C*(2*((d:ℝ)+1))^N*(A+1),by positivity,fun a B hB ha=>?_⟩
  have hR:1≤2*((d:ℝ)+1)*B:=by
    have H0:1≤(d:ℝ)+1:=by linarith [Nat.cast_nonneg (α:=ℝ) d]
    nlinarith [mul_le_mul H0 hB (by norm_num) (by positivity)]
  have h:=H (jointPsiFormalPacket Ψ a B hB) _ A hR hA (jointPsiFormalValue_support Ψ a hB) (HD a B hB ha)
  apply h.trans
  rw [mul_pow]
  nlinarith [mul_nonneg (show 0≤C*(2*((d:ℝ)+1))^N by positivity) (show 0≤B^N by positivity)]

end
end R604
