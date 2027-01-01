module
public import R604.ActualChainSigns

@[expose] public section
namespace R604
open MeasureTheory Set Filter
open scoped ENNReal InnerProductSpace Topology
noncomputable section

/-- The same oriented vector expansion is a sum of magnitudes on a good
frequency.  Every coefficient depends only on the choice of endpoints,
not on the frequency within its sign pattern. -/
theorem actual_chain_exact_decomposition {n:ℕ} {a c:ℝ} (D:FiberChainData n a c) (hac:a<c)
    {u v:ℝ} (huv:u<v) (ξ:Ambient n)
    (hz:∀j≤D.b,∀t∈Ioo u v,⟪ξ,chainExtended D j t⟫_ℝ≠0):
    ∃e:ℕ→ℝ,(∀j,e j=u∨e j=v)∧
      (∀t,chainExtended D 0 t=
        ∑j∈Finset.range (D.b+1),chainCoefficient D e j 0 t • chainExtended D j (e j))∧
      ∀t∈Icc u v,∑j∈Finset.range (D.b+1),
        |chainCoefficient D e j 0 t*⟪ξ,chainExtended D j (e j)⟫_ℝ|=|⟪ξ,chainExtended D 0 t⟫_ℝ|:=by
  have H:∀j:ℕ,∃s:ℝ,(s=1∨s= -1)∧
      (j≤D.b→∀t∈Icc u v,0≤s*⟪ξ,chainExtended D j t⟫_ℝ):=by
    intro j
    by_cases hj:j≤D.b
    · obtain ⟨s,hs,h⟩:=chainSign_on_closed (continuous_const.inner (chainExtended_continuous D hac j)) huv (hz j hj)
      exact ⟨s,hs,fun _=>h⟩
    · exact ⟨1,Or.inl rfl,fun h=>False.elim (hj h)⟩
  choose s hs hsPos using H
  let e:=chainSignEndpoint u v s
  refine ⟨e,fun j=>?_,fun t=>?_,fun t ht=>?_⟩
  · unfold e chainSignEndpoint
    split <;> simp
  · simpa only [Nat.zero_add,Nat.add_zero] using chainEndpoint_expansion D hac e D.b 0 (by omega) t
  · let T:=Finset.range (D.b+1)
    let f:=fun j=>chainCoefficient D e j 0 t*⟪ξ,chainExtended D j (e j)⟫_ℝ
    have hSum:⟪ξ,chainExtended D 0 t⟫_ℝ=∑j∈T,f j:=by
      rw [show chainExtended D 0 t=∑j∈T,chainCoefficient D e j 0 t • chainExtended D j (e j) from by
        simpa only [T,Nat.zero_add,Nat.add_zero] using chainEndpoint_expansion D hac e D.b 0 (by omega) t]
      simp only [inner_sum,real_inner_smul_right,f]
    have hPos:∀j∈T,0≤s 0*f j:=by
      intro j hj
      have hj':j≤D.b:=by dsimp [T] at hj;have :=Finset.mem_range.mp hj;omega
      have A:=chainCoefficient_sign D hac huv.le s hs j 0 (by omega) ht
      have B:=hsPos j hj' (e j) (chainSignEndpoint_mem u v huv.le s j)
      have h:=mul_nonneg A B
      have hs2:s j*s j=1:=by rcases hs j with hj|hj <;> rw [hj] <;> norm_num
      simp only [Nat.zero_add] at h
      change 0≤s 0*(chainCoefficient D e j 0 t*⟪ξ,chainExtended D j (e j)⟫_ℝ)
      calc
        0 ≤ (s 0*s j*chainCoefficient D e j 0 t)*(s j*⟪ξ,chainExtended D j (e j)⟫_ℝ) := h
        _ = _ := by rw [show (s 0*s j*chainCoefficient D e j 0 t)*(s j*⟪ξ,chainExtended D j (e j)⟫_ℝ)=
          (s j*s j)*(s 0*(chainCoefficient D e j 0 t*⟪ξ,chainExtended D j (e j)⟫_ℝ)) by ring,hs2,one_mul]
    change ∑j∈T,|f j|=_
    rw [hSum]
    rcases hs 0 with H|H
    · have hf:∀j∈T,0≤f j:=by intro j hj;simpa [H] using hPos j hj
      rw [Finset.abs_sum_of_nonneg hf]
      exact Finset.sum_congr rfl (fun j hj=>abs_of_nonneg (hf j hj))

    · have hf:∀j∈T,f j≤0:=by intro j hj;simpa [H] using hPos j hj
      rw [abs_of_nonpos (Finset.sum_nonpos hf),←Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro j hj
      exact abs_of_nonpos (hf j hj)

end
end R604
