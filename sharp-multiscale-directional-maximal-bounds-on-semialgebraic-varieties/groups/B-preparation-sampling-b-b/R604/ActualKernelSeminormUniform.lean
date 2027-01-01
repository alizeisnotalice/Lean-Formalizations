module
public import R604.ActualFormalKernelMajorant

@[expose] public section
namespace R604
open Set MeasureTheory Metric FourierTransform
open scoped ENNReal NNReal FourierTransform SchwartzMap
noncomputable section

/-- True uniform seminorm control of the actual Fourier inverse by
finitely many original Schwartz seminorms. The finite order depends
only on the formal dimension. -/
theorem kernel_inverse_seminorm_uniform (s:ℕ):
    ∃N:ℕ,∃C:ℝ,0<C∧∀F:AmbientPacket s,
      kernelDyadicConstant (𝓕⁻ F)≤C*∑i∈Finset.range (N+1),∑j∈Finset.range (N+1),SchwartzMap.seminorm ℝ i j F:=by
  let q:Seminorm ℝ (AmbientPacket s):=
    (((2:ℝ≥0)^(s+1)) • SchwartzMap.seminorm ℝ (s+1) 0 + SchwartzMap.seminorm ℝ 0 0).comp
      (fourierInvCLM ℝ (AmbientPacket s)).toLinearMap
  have hq:Continuous q:=by
    have H:Continuous (fun F:AmbientPacket s=>(2:ℝ)^(s+1)*SchwartzMap.seminorm ℝ (s+1) 0 F+SchwartzMap.seminorm ℝ 0 0 F):=
      (continuous_const.mul (SchwartzMap.continuous_seminorm _ _)).add (SchwartzMap.continuous_seminorm _ _)
    change Continuous (fun F:AmbientPacket s=>q F)
    have he:(fun F:AmbientPacket s=>q F)=fun F=>(2:ℝ)^(s+1)*SchwartzMap.seminorm ℝ (s+1) 0 (𝓕⁻ F)+SchwartzMap.seminorm ℝ 0 0 (𝓕⁻ F):=by
      funext F
      simp [q,Seminorm.comp_apply,add_apply,smul_apply,NNReal.smul_def]
    rw [he]
    exact H.comp (fourierInvCLM ℝ (AmbientPacket s)).continuous
  obtain ⟨I,C,hC,hBound⟩:=Seminorm.bound_sum_of_continuous
    (schwartz_withSeminorms ℝ (Ambient s) ℂ) q hq
  let N:=I.sup (fun ij=>max ij.1 ij.2)
  refine ⟨N,C,by exact_mod_cast pos_iff_ne_zero.mpr hC,fun F=>?_⟩
  have H:kernelDyadicConstant (𝓕⁻ F)≤(C:ℝ)*∑ij∈I,SchwartzMap.seminorm ℝ ij.1 ij.2 F:=by
    have h:=Seminorm.le_def.mp hBound F
    simpa [q,kernelDyadicConstant,schwartzSeminormFamily,Seminorm.comp_apply,Seminorm.smul_apply,NNReal.smul_def] using h
  refine H.trans (mul_le_mul_of_nonneg_left ?_ C.coe_nonneg)
  rw [←Finset.sum_product (f:=fun ij:ℕ×ℕ=>SchwartzMap.seminorm ℝ ij.1 ij.2 F)]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro ij hij
    have hm:max ij.1 ij.2≤N:=Finset.le_sup (f:=fun ij:ℕ×ℕ=>max ij.1 ij.2) hij
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),Finset.mem_range.mpr (by omega)⟩
  · intro ij hi hj
    exact apply_nonneg _ _

theorem compact_support_seminorm_bound {s:ℕ} (F:AmbientPacket s) (i j:ℕ) {R A:ℝ}
    (hR:0≤R) (hA:0≤A) (hS:tsupport F⊆closedBall (0:Ambient s) R)
    (hDer:∀x,‖iteratedFDeriv ℝ j F x‖≤A):
    SchwartzMap.seminorm ℝ i j F≤R^i*A:=by
  apply SchwartzMap.seminorm_le_bound
  · positivity
  · intro x
    by_cases hx:x∈closedBall (0:Ambient s) R
    · have h:‖x‖≤R:=by simpa [mem_closedBall,dist_zero_right] using hx
      exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) h _) (hDer x) (norm_nonneg _) (by positivity)
    · have hz:iteratedFDeriv ℝ j F x=0:=by
        by_contra hc
        exact hx (hS (support_iteratedFDeriv_subset j hc))
      rw [hz,norm_zero,mul_zero]
      positivity

/-- Compact support + finitely many derivative bounds give the actual
physical convolution envelope polynomial in the support radius. -/
theorem actual_kernel_uniform_compact (s:ℕ):
    ∃N:ℕ,∃C:ℝ,0<C∧∀F:AmbientPacket s,∀R A:ℝ,
      1≤R→0≤A→tsupport F⊆closedBall (0:Ambient s) R→
      (∀j≤N,∀x,‖iteratedFDeriv ℝ j F x‖≤A)→
      kernelDyadicConstant (𝓕⁻ F)≤C*R^N*A:=by
  obtain ⟨N,C,hC,H⟩:=kernel_inverse_seminorm_uniform s
  refine ⟨N,C*((N:ℝ)+1)^2,by positivity,fun F R A hR hA hS hDer=>?_⟩
  apply (H F).trans
  have hSum:(∑i∈Finset.range (N+1),∑j∈Finset.range (N+1),SchwartzMap.seminorm ℝ i j F)≤
      ((N:ℝ)+1)^2*(R^N*A):=by
    calc
      _≤∑i∈Finset.range (N+1),∑j∈Finset.range (N+1),R^N*A:=by
        apply Finset.sum_le_sum
        intro i hi
        apply Finset.sum_le_sum
        intro j hj
        exact (compact_support_seminorm_bound F i j (by linarith) hA hS (hDer j (by have h:=Finset.mem_range.mp hj;omega))).trans
          (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hR (by have h:=Finset.mem_range.mp hi;omega)) hA)
      _=_:=by simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one];ring
  exact (mul_le_mul_of_nonneg_left hSum hC.le).trans_eq (by ring)

end
end R604
