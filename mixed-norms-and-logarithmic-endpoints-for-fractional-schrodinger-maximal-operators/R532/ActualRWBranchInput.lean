module
public import R532.ActualRWADBall

@[expose] public section
namespace R532
open Set Filter Metric MeasureTheory Finset
open scoped Classical Topology ENNReal NNReal BigOperators
noncomputable section

theorem rwBranchInterp_between (F:ℕ→ℝ){N k:ℕ}(hk:k < N){x:ℝ}
    (hx:x∈Set.Icc (k:ℝ) (k+1)):
    rwBranchInterp F N x=F k+(F (k+1)-F k)*(x-k):=by
  have hL:∀j < k,rwBranchRamp j x=1:=by
    intro j hj
    have hJ:(j:ℝ)+1 ≤ k:=by exact_mod_cast (show j+1 ≤ k by omega)
    unfold rwBranchRamp
    rw [max_eq_right (by linarith [hx.1]),min_eq_left (by linarith [hx.1])]
  have hH:∀j,k+1 ≤ j → rwBranchRamp j x=0:=by
    intro j hj
    have hJ:(k:ℝ)+1 ≤ j:=by exact_mod_cast hj
    unfold rwBranchRamp
    rw [max_eq_left (by linarith [hx.2]),min_eq_right (by norm_num)]
  have hC:rwBranchRamp k x=x-k:=by
    unfold rwBranchRamp
    rw [max_eq_right (sub_nonneg.mpr hx.1),min_eq_right (by linarith [hx.2])]
  have hEq:∑j∈Finset.range N,(F (j+1)-F j)*rwBranchRamp j x=
       ∑j∈Finset.range (k+1),(F (j+1)-F j)*rwBranchRamp j x:=by
    symm
    exact Finset.sum_subset (Finset.range_mono (show k+1 ≤ N by omega))
      (fun j hj hn=>by rw [hH j (Nat.le_of_not_gt (fun h=>hn (Finset.mem_range.mpr h))),mul_zero])
  have hEq2:∑j∈Finset.range k,(F (j+1)-F j)*rwBranchRamp j x=
    ∑j∈Finset.range k,(F (j+1)-F j):=
    Finset.sum_congr rfl (fun j hj=>by rw [hL j (Finset.mem_range.mp hj),mul_one])
  have hTel:∀n:ℕ,∑j∈Finset.range n,(F (j+1)-F j)=F n-F 0:=by
    intro n
    induction n with
    | zero=>simp
    | succ n IH=>rw [Finset.sum_range_succ,IH];ring
  unfold rwBranchInterp
  rw [hEq,Finset.sum_range_succ,hEq2,hTel,hC]
  ring

theorem rwBranchInterp_lower (F:ℕ→ℝ) (N:ℕ){t E:ℝ}
    (h:∀j ≤ N,t*j-E ≤ F j):
    ∀x∈Set.Icc (0:ℝ) N,t*x-E ≤ rwBranchInterp F N x:=by
  intro x hx
  by_cases hxN:x=N
  · rw [hxN,rwBranchInterp_integer F le_rfl];exact h N le_rfl
  · let k:=⌊x⌋₊
    have hk:k < N:=by
      have H:(k:ℝ) < N:=(Nat.floor_le hx.1).trans_lt (lt_of_le_of_ne hx.2 hxN)
      exact_mod_cast H
    have hX:x∈Set.Icc (k:ℝ) (k+1):=⟨Nat.floor_le hx.1,(Nat.lt_floor_add_one x).le⟩
    have h0:0 ≤ x-k:=sub_nonneg.mpr hX.1
    have h1:0 ≤ 1-(x-k):=by linarith [hX.2]
    have H1:=mul_le_mul_of_nonneg_right (h k hk.le) h1
    have H2:=mul_le_mul_of_nonneg_right (h (k+1) hk) h0
    rw [rwBranchInterp_between F hk hX]
    push_cast at H2
    nlinarith only [H1,H2]

theorem rwBranchScale_log {S:ℕ}(hS:1 < S) (j:ℕ):
    Real.log (rwScale S j)=-(j:ℝ)*Real.log (S:ℝ):=by
  unfold rwScale
  rw [Real.log_inv,Real.log_pow]
  ring

theorem rwBranchValue_lower_of_density {S N j:ℕ}(hS:1 < S) (hj:j ≤ N)
    {P:Finset (ℤ×ℤ)}(hP:P.Nonempty)
    (hU:rwUniformAt P (S^(N-j))) {t C:ℝ}(hC:0 < C)
    (hD:∀q:ℤ×ℤ,((P.filter (fun p=>rwParent (S^(N-j)) p=q)).card:ℝ)≤
      C*(rwScale S j)^t*(P.card:ℝ)):
    t*j-Real.log C/Real.log (S:ℝ) ≤ rwBranchValue S N P j:=by
  obtain ⟨a,ha,hA⟩:=hU
  have hCount:P.card=rwBranchCount S N P j*a:=by
    unfold rwBranchCount rwBranchNodes
    rw [Finset.card_eq_sum_card_image (rwParent (S^(N-j))) P]
    exact Finset.sum_const_nat hA
  obtain ⟨p,hp⟩:=hP
  have hAA:=hD (rwParent (S^(N-j)) p)
  rw [hA _ (Finset.mem_image_of_mem _ hp)] at hAA
  have hP0:0 < (a:ℝ):=by exact_mod_cast ha
  have hCCount:(P.card:ℝ)=(rwBranchCount S N P j:ℝ)*a:=by exact_mod_cast hCount
  rw [hCCount] at hAA
  have H:1 ≤ C*(rwScale S j)^t*(rwBranchCount S N P j:ℝ):=by
    apply (mul_le_mul_iff_of_pos_right hP0).mp
    simpa [mul_assoc] using hAA
  have hR:0 < rwScale S j:=rwScale_pos (by omega) _
  have hN:0 < (rwBranchCount S N P j:ℝ):=by exact_mod_cast rwBranchCount_pos (show P.Nonempty from ⟨p,hp⟩) j
  have hLg:0 < Real.log (S:ℝ):=Real.log_pos (by exact_mod_cast hS)
  have HL:=Real.log_le_log zero_lt_one H
  rw [Real.log_one,Real.log_mul (mul_pos hC (Real.rpow_pos_of_pos hR t)).ne' hN.ne',
    Real.log_mul hC.ne' (Real.rpow_pos_of_pos hR t).ne',Real.log_rpow hR,rwBranchScale_log hS] at HL
  unfold rwBranchValue
  apply (le_div_iff₀ hLg).2
  have Hmul:(t*j-Real.log C/Real.log (S:ℝ))*Real.log (S:ℝ)=t*j*Real.log (S:ℝ)-Real.log C:=by field_simp [hLg.ne']
  rw [Hmul]
  nlinarith only [HL]

/-- Actual global branching function satisfies all hypotheses of the
integer-scale partition from the physical uniform Frostman counts. -/
theorem rwBranchActualProfile_input {S N:ℕ}(hS:1 < S)
    {P:Finset (ℤ×ℤ)}(hP:P.Nonempty)
    (hBox:∀p∈P,0 ≤ p.1∧p.1 < (S^N:ℕ)∧0 ≤ p.2∧p.2 < (S^N:ℕ))
    (hU:∀j ≤ N,rwUniformAt P (S^(N-j))) {t η C:ℝ}(hC:0 < C)
    (hD:∀j ≤ N,∀q:ℤ×ℤ,((P.filter (fun p=>rwParent (S^(N-j)) p=q)).card:ℝ)≤
      C*(rwScale S j)^t*(P.card:ℝ))
    (hC':C ≤ (S:ℝ)^(η^2*N))
    (hM:(P.card:ℝ)≤(S:ℝ)^((t+η^2)*N)):
    let f:=rwBranchActualProfile S N P
    LipschitzOnWith 2 f (Set.Icc (0:ℝ) N)∧f 0=0∧
      (∀x∈Set.Icc (0:ℝ) N,t*x-η^2*N ≤ f x)∧f N ≤ (t+η^2)*N:=by
  intro f
  have hS0:0 < (S:ℝ):=zero_lt_one.trans (by exact_mod_cast hS)
  have hLg:0 < Real.log (S:ℝ):=Real.log_pos (by exact_mod_cast hS)
  have hCLog:Real.log C/Real.log (S:ℝ) ≤ η^2*N:=by
    apply (div_le_iff₀ hLg).2
    have H:=Real.log_le_log hC hC'
    rw [Real.log_rpow hS0] at H
    exact H
  refine ⟨rwBranchActualProfile_lip hS hP,?_,?_,?_⟩
  · unfold f rwBranchActualProfile
    rw [show (0:ℝ)=(0:ℕ) by norm_num,rwBranchInterp_integer _ (Nat.zero_le N)]
    simpa only [Nat.cast_zero] using rwBranchValue_zero (by omega : 0 < S) hP hBox
  · apply rwBranchInterp_lower
    intro j hj
    exact (by linarith only [hCLog] : t*j-η^2*N ≤ t*j-Real.log C/Real.log (S:ℝ)).trans
      (rwBranchValue_lower_of_density hS hj hP (hU j hj) hC (hD j hj))
  · unfold f rwBranchActualProfile
    rw [rwBranchInterp_integer _ le_rfl]
    unfold rwBranchValue rwBranchCount rwBranchNodes
    simp only [Nat.sub_self,pow_zero]
    have hI:P.image (rwParent 1)=P:=by simpa only [show rwParent 1=id by funext p;exact rwParent_one p,Finset.image_id]
    rw [hI]
    apply (div_le_iff₀ hLg).2
    have H:=Real.log_le_log (by exact_mod_cast Finset.card_pos.mpr hP : 0 < (P.card:ℝ)) hM
    rw [Real.log_rpow hS0] at H
    exact H

end
end R532
