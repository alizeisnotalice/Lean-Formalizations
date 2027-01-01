module
public import R604.ActualJointPacket

@[expose] public section
namespace R604
open Set Metric MeasureTheory FourierTransform
open scoped ENNReal NNReal ContDiff FourierTransform SchwartzMap
noncomputable section

theorem jointFormalMap_bound {s d:ℕ} (a:Fin s→Ambient d→L[ℝ] ℝ)
    {Q B:ℝ} (hQ:1≤Q) (hB:1≤B) (ha:∀i,‖a i‖≤Q) (i:Fin s⊕Fin d):
    ‖jointFormalMap a B i‖≤Q:=by
  cases i with
  | inl i=> exact ha i
  | inr i=>
    change ‖B⁻¹ • jointCoord d i‖≤Q
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (by linarith))]
    exact (mul_le_mul (inv_le_one_of_one_le₀ hB) (jointCoord_norm i) (norm_nonneg _) zero_le_one).trans (by linarith)

theorem jointFormalKernel_uniform (s d:ℕ) (Q:ℝ) (hQ:1≤Q):
    ∃N:ℕ,∃C:ℝ,0<C∧∀(a:Fin s→Ambient d→L[ℝ] ℝ) (B:ℝ) (hB:1≤B),
      (∀i,‖a i‖≤Q)→kernelDyadicConstant (𝓕⁻ (jointFormalPacket a B hB))≤C*B^N:=by
  obtain ⟨N,C,hC,H⟩:=actual_kernel_uniform_compact d
  obtain ⟨A,hA,HD⟩:=finite_linear_packet_derivative_uniform d
    (Finset.univ:Finset (Fin s⊕Fin d)) jointFormalFactor N Q (by linarith)
  refine ⟨N,C*(2*((d:ℝ)+1))^N*(A+1),by positivity,fun a B hB ha=>?_⟩
  have hR:1≤2*((d:ℝ)+1)*B:=by
    have H0:1≤(d:ℝ)+1:=by linarith [Nat.cast_nonneg (α:=ℝ) d]
    nlinarith [mul_le_mul H0 hB (by norm_num) (by positivity)]
  have hD:∀j≤N,∀x,‖iteratedFDeriv ℝ j (jointFormalPacket a B hB) x‖≤A:=by
    intro j hj x
    have h:=HD (jointFormalMap a B) (fun i _=>jointFormalMap_bound a hQ hB ha i) j hj x
    exact h
  have h:=H (jointFormalPacket a B hB) _ A hR hA (jointFormalValue_support a hB) hD
  apply h.trans
  rw [mul_pow]
  nlinarith [mul_nonneg (show 0≤C*(2*((d:ℝ)+1))^N by positivity) (show 0≤B^N by positivity)]

/-- The full formal-coordinate cutoff kernel has a uniform polynomial
in the comparison factor B. Arbitrary bounded linear forms and
independent formal coordinate cutoffs are allowed. -/
theorem jointFormalKernel_majorant (n s d:ℕ) (Q:ℝ) (hQ:1≤Q):
    ∃N:ℕ,∃C:ℝ,0<C∧∀ (a:Fin s→Ambient d→L[ℝ] ℝ) (B:ℝ) (hB:1≤B),
      (∀i,‖a i‖≤Q)→∀(v:Fin d→Ambient n) (f:AmbientPacket n) (x:Ambient n),
      ENNReal.ofReal ‖∫t,(𝓕⁻ (jointFormalPacket a B hB)) t*f (x-formalLinear v t)‖≤
        ENNReal.ofReal (C*B^N)*groupMaximal ({()}:Finset Unit) (fun _=>v) f x:=by
  obtain ⟨N,C,hC,H⟩:=jointFormalKernel_uniform s d Q hQ
  refine ⟨N,2*C*2^d,by positivity,fun a B hB ha v f x=>?_⟩
  apply (formalKernel_group_majorant v f (𝓕⁻ (jointFormalPacket a B hB)) x).trans
  apply mul_le_mul' _ le_rfl
  calc
    _=ENNReal.ofReal (2*(kernelDyadicConstant (𝓕⁻ (jointFormalPacket a B hB))*2^d)):=by
      simp only [ENNReal.ofReal_mul (by norm_num:0≤(2:ℝ)),ENNReal.ofReal_ofNat]
    _≤_:=?_
  apply ENNReal.ofReal_le_ofReal
  calc
    _≤2*(C*B^N*2^d):=by gcongr; exact H a B hB ha
    _=_:=by ring

end
end R604
