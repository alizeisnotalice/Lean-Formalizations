module
public import R532.ActualRWBranchEntropy

@[expose] public section
namespace R532
open Set Filter Metric MeasureTheory Finset
open scoped Classical Topology ENNReal NNReal BigOperators
noncomputable section

/-- The actual structured scales of uniform point configurations in
Ren–Wang §6. No externally supplied branching function or entropy
partition: both are obtained from the exact finite grid tree. -/
theorem rw_actual_uniform_branch_partition {s t ε:ℝ}
    (hs:0 < s) (hst:s < t) (htu:t < 2-s) (hε:0 < ε):
    ∃η τ:ℝ,0 < η ∧ 0 < τ ∧ ∃N₀:ℕ,∀N≥N₀,∀T:ℕ,0 < T → 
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
  obtain ⟨η,τ,hη,hτ,N₀,H⟩:=rw_actual_prop64_integer hs hst htu (by linarith) hε
  refine ⟨η,τ,hη,hτ,N₀,?_⟩
  intro N hN T hT P hP hBox hU C hC hC' hM hD f B
  have hS:1 < 2^T:=one_lt_pow₀ (by norm_num : 1 < (2:ℕ)) hT.ne'
  obtain ⟨hLip,h0,hLo,hHi⟩:=rwBranchActualProfile_input hS hP hBox hU hC hD hC' hM
  obtain ⟨F,hF,hDisj,hCov⟩:=H N hN f hLip h0 hLo hHi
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

/-- Every selected scale block yields its true local point support,
cardinality, full ball AD regularity or literal semi-well spacing at all
dyadic scales. These are the two actual inputs to RW 6.1 and 4.7. -/
theorem rw_actual_branch_local_types {T N c d:ℕ}(hT:0 < T) (hcd:c < d) (hd:d ≤ N)
    {P:Finset (ℤ×ℤ)}(hP:P.Nonempty)
    (hU:∀r ≤ N,rwUniformAt P ((2^T)^(N-r))) {q:ℤ×ℤ}(hq:q∈rwBranchNodes (2^T) N P c)
    {s ε:ℝ}(hs:0 ≤ s) (hs1:s ≤ 1)
    (hGood:rwBranchGoodOn (rwBranchActualProfile (2^T) N P) s (2-s) ε N ((c:ℝ),(d:ℝ))):
    let t:=rwBranchSlope (rwBranchActualProfile (2^T) N P) c d
    let L:=rwBranchLocalNodes (2^T) N P c d q
    let δ:=rwScale 2 (T*(d-c))
    let A:=(1/((2^T:ℕ):ℝ))^(-ε*((d:ℝ)-c))*(2:ℝ)^(2*T)
    L.Nonempty∧(∀p∈L,rwCell δ p⊆Set.Ico (0:ℝ) 1 ×ˢ Set.Ico 0 1)∧
      (L.card:ℝ)=δ^(-t)∧s ≤ t∧t ≤ 2-s∧
      ((rwBallDensity L δ t (100*A)∧rwADRegularParent L (T*(d-c)) t (A^2)∧
        ∀z∈rwCellUnion L δ,∀r:ℝ,δ ≤ r → r ≤ 1 → r^t*(L.card:ℝ)/(16*A) ≤ (rwMeetingCells L δ r z).card)∨
      ∀j ≤ T*(d-c),∀a:ℤ×ℤ,
        ((L.filter (fun p=>rwParent (2^(T*(d-c)-j)) p=a)).card:ℝ) ≤
          A*max ((rwScale 2 j)^(2-s)*(L.card:ℝ)) ((rwScale 2 j/δ)^s)):=by
  intro t L δ A
  have hS:1 < 2^T:=one_lt_pow₀ (by norm_num : 1 < (2:ℕ)) hT.ne'
  have ht:s ≤ t:=hGood.2.2.2.1
  have ht2:t ≤ 2-s:=hGood.2.2.2.2.1
  refine ⟨rwBranchLocalNodes_nonempty (by omega : 0 < 2^T) hcd.le hd hq,
    fun p hp=>rwBranchLocal_unit hT hcd.le hp,?_,ht,ht2,?_⟩
  · change (L.card:ℝ)=(rwScale 2 (T*(d-c)))^(-t)
    rw [rwBranchScale_block]
    exact rwBranchLocal_exact_exponent hS hcd hd hP hU hq
  · rcases hGood.2.2.2.2.2 with H|H
    · left
      obtain ⟨h1,h2,h3⟩:=rwBranchLocal_linear_ball hT hcd hd hP hU hq H (hs.trans ht) (by linarith)
      exact ⟨h1,h3,h2⟩
    · right
      exact rwBranchLocal_tent_dyadic hT hcd hd hP hU hq hs hs1 H

end
end R532
