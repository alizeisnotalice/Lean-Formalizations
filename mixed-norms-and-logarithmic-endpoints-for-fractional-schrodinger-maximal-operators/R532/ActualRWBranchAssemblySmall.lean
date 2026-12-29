module
public import R532.ActualRWBranchAssembly

@[expose] public section
namespace R532
open Set Filter Metric MeasureTheory Finset
open scoped Classical Topology ENNReal NNReal BigOperators
noncomputable section

/-- The actual structured scales of uniform point configurations in
Ren–Wang §6. No externally supplied branching function or entropy
partition: both are obtained from the exact finite grid tree. -/
theorem rw_actual_uniform_branch_partition_small {s t ε:ℝ}
    (hs:0 < s) (hst:s < t) (htu:t < 2-s) (hε:0 < ε):
    ∃η τ:ℝ,0 < η ∧ η ≤ ε ∧ 0 < τ ∧ ∃N₀:ℕ,∀N≥N₀,∀T:ℕ,0 < T → 
      ∀P:Finset (ℤ×ℤ),P.Nonempty → 
      (∀p∈P,0 ≤ p.1∧p.1 < ((2^T)^N:ℕ)∧0 ≤ p.2∧p.2 < ((2^T)^N:ℕ)) → 
      (∀j ≤ N,rwUniformAt P ((2^T)^(N-j))) → 
      ∀C:ℝ,0 < C → C ≤ ((2^T:ℕ):ℝ)^(η^2*N) → 
      ((P.card:ℝ) ≤ ((2^T:ℕ):ℝ)^((t+η^2)*N)) → 
      (∀j ≤ N,∀q:ℤ×ℤ,((P.filter (fun p=>rwParent ((2^T)^(N-j)) p=q)).card:ℝ)≤
        C*(rwScale (2^T) j)^t*(P.card:ℝ)) → 
      let f:=rwBranchActualProfile (2^T) N P
      let B:=(4/(t-s)+8/(2-s-t)+3)*ε^2*N
      ∃F:Finset (ℕ×ℕ),
        (∀p∈F,p.1 < p.2∧p.2 ≤ N∧rwBranchGoodOn f s (2-s) ε N (p.1,p.2)∧τ*N ≤ (p.2:ℝ)-p.1)∧
        (↑F:Set (ℕ×ℕ)).PairwiseDisjoint (fun p=>Set.Ioo (p.1:ℝ) (p.2:ℝ))∧
        (N:ℝ)-B ≤ (∑p∈F,((p.2:ℝ)-p.1))∧
        t*N-η^2*N-2*B ≤ (∑p∈F,rwBranchSlope f p.1 p.2*((p.2:ℝ)-p.1)):=by
  obtain ⟨η₀,τ,hη₀,hτ,N₀,H⟩:=rw_actual_prop64_integer hs hst htu (by linarith) hε
  let η:=min η₀ ε
  have hη:0 < η:=lt_min hη₀ hε
  have hηε:η ≤ ε:=min_le_right _ _
  have hη₁:η ≤ η₀:=min_le_left _ _
  have hηsq:η^2 ≤ η₀^2:=pow_le_pow_left₀ hη.le hη₁ 2
  refine ⟨η,τ,hη,hηε,hτ,N₀,?_⟩
  intro N hN T hT P hP hBox hU C hC hC' hM hD f B
  have hS:1 < 2^T:=one_lt_pow₀ (by norm_num : 1 < (2:ℕ)) hT.ne'
  obtain ⟨hLip,h0,hLo,hHi⟩:=rwBranchActualProfile_input hS hP hBox hU hC hD hC' hM
  have hLo₀:∀x∈Icc (0:ℝ) N,t*x-η₀^2*N ≤ f x:=by
    intro x hx
    have h:=mul_le_mul_of_nonneg_right hηsq (Nat.cast_nonneg (α:=ℝ) N)
    linarith [hLo x hx]
  have hHi₀:f N ≤ (t+η₀^2)*N:=by
    have h:=mul_le_mul_of_nonneg_right hηsq (Nat.cast_nonneg (α:=ℝ) N)
    linarith
  obtain ⟨F,hF,hDisj,hCov⟩:=H N hN f hLip h0 hLo₀ hHi₀
  have hB:0 ≤ B:=by unfold B;positivity
  have hStep:∀j < N,0 ≤ f (j+1:ℕ)-f j∧f (j+1:ℕ)-f j ≤ 2:=by
    intro j hj
    unfold f rwBranchActualProfile
    rw [rwBranchInterp_integer _ (show j+1 ≤ N by omega),rwBranchInterp_integer _ hj.le]
    exact rwBranchValue_step hS hj hP
  obtain ⟨hLength,hMass⟩:=rwBranchStages_entropy F N (fun j=>f j)
    (fun p hp=>⟨(hF p hp).1.le,(hF p hp).2.1⟩) hDisj hStep hB hCov
  refine ⟨F,hF,hDisj,hLength,?_⟩
  have hSum:∑p∈F,rwBranchSlope f p.1 p.2*((p.2:ℝ)-p.1)=∑p∈F,(f p.2-f p.1):=by
    exact Finset.sum_congr rfl (fun p hp=>div_mul_cancel₀ _ (sub_ne_zero.mpr (by exact_mod_cast (hF p hp).1.ne')))
  rw [hSum]
  have hF0:f 0=0:=h0
  have hBot:=hLo N (by exact ⟨by positivity,le_rfl⟩)
  change t*(N:ℝ)-η^2*N ≤ f N at hBot
  simp only [Nat.cast_zero,hF0,sub_zero] at hMass
  linarith only [hMass,hBot]

end
end R532
