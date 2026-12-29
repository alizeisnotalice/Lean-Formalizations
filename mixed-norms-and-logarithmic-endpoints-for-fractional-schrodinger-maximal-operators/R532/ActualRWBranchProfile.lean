module
public import R532.ActualRWBranchNodes
public import R532.ActualRWBranchRoundFamily

@[expose] public section
namespace R532
open Set Filter Metric MeasureTheory Finset
open scoped Classical Topology ENNReal NNReal BigOperators
noncomputable section

def rwBranchValue (S N:ℕ) (P:Finset (ℤ×ℤ)) (j:ℕ):ℝ:=
  Real.log (rwBranchCount S N P j:ℝ)/Real.log (S:ℝ)

theorem rwBranchValue_step {S N j:ℕ}(hS:1 < S) (hj:j < N)
    {P:Finset (ℤ×ℤ)}(hP:P.Nonempty):
    0 ≤ rwBranchValue S N P (j+1)-rwBranchValue S N P j ∧
      rwBranchValue S N P (j+1)-rwBranchValue S N P j ≤ 2:=by
  have hSr:1 < (S:ℝ):=by exact_mod_cast hS
  have hLog:0 < Real.log (S:ℝ):=Real.log_pos hSr
  have hA:0 < (rwBranchCount S N P j:ℝ):=by exact_mod_cast rwBranchCount_pos hP j
  have hB:0 < (rwBranchCount S N P (j+1):ℝ):=by exact_mod_cast rwBranchCount_pos hP (j+1)
  have hM:(rwBranchCount S N P j:ℝ) ≤ rwBranchCount S N P (j+1):=by
    exact_mod_cast rwBranchCount_mono (by omega : 0 < S) (by omega : j ≤ j+1) (by omega : j+1 ≤ N) P
  have hL:=Real.log_le_log hA hM
  have hM':(rwBranchCount S N P (j+1):ℝ) ≤ (S:ℝ)^2*rwBranchCount S N P j:=by
    exact_mod_cast rwBranchCount_step (by omega : 0 < S) hj P
  have hL':=Real.log_le_log hB hM'
  rw [Real.log_mul (by positivity : (S:ℝ)^2≠0) hA.ne',Real.log_pow] at hL'
  unfold rwBranchValue
  rw [←sub_div]
  exact ⟨div_nonneg (sub_nonneg.mpr hL) hLog.le,(div_le_iff₀ hLog).2 (by norm_num at hL';linarith)⟩

theorem rwBranchValue_zero {S N:ℕ}(hS:0 < S){P:Finset (ℤ×ℤ)}(hP:P.Nonempty)
    (hBox:∀p∈P,0 ≤ p.1∧p.1 < (S^N:ℕ)∧0 ≤ p.2∧p.2 < (S^N:ℕ)):
    rwBranchValue S N P 0=0:=by
  unfold rwBranchValue rwBranchCount
  rw [rwBranchNodes_root hS hP hBox,Finset.card_singleton,Nat.cast_one,Real.log_one,zero_div]

def rwBranchRamp (j:ℕ) (x:ℝ):ℝ:=min 1 (max 0 (x-j))

theorem rwBranchRamp_eq (j:ℕ) (x:ℝ):
    rwBranchRamp j x=max 0 (x-j)-max 0 (x-(j+1:ℕ)):=by
  unfold rwBranchRamp
  push_cast
  by_cases h1:x ≤ j
  · rw [max_eq_left (by linarith),max_eq_left (by linarith),min_eq_right (by norm_num)]
    ring
  · by_cases h2:x ≤ (j:ℝ)+1
    · rw [max_eq_right (by linarith),max_eq_left (by linarith),min_eq_right (by linarith)]
      ring
    · rw [max_eq_right (by linarith),max_eq_right (by linarith),min_eq_left (by linarith)]
      ring

theorem rwBranchRamp_mono (j:ℕ):Monotone (rwBranchRamp j):=
  fun _ _ h=>min_le_min le_rfl (max_le_max le_rfl (sub_le_sub_right h _))

theorem rwBranchRamp_sum (N:ℕ) (x:ℝ):
    (∑j∈Finset.range N,rwBranchRamp j x)=max 0 x-max 0 (x-N):=by
  induction N with
  | zero=>simp
  | succ N IH =>
    rw [Finset.sum_range_succ,IH,rwBranchRamp_eq]
    ring

def rwBranchInterp (F:ℕ→ℝ) (N:ℕ) (x:ℝ):ℝ:=
  F 0+∑j∈Finset.range N,(F (j+1)-F j)*rwBranchRamp j x

theorem rwBranchInterp_lip {F:ℕ→ℝ}{N:ℕ}
    (hF:∀j < N,0 ≤ F (j+1)-F j∧F (j+1)-F j ≤ 2):
    LipschitzOnWith 2 (rwBranchInterp F N) (Set.Icc (0:ℝ) N):=by
  have hDiff:∀x∈Set.Icc (0:ℝ) N,∀y∈Set.Icc (0:ℝ) N,x ≤ y →
      0 ≤ rwBranchInterp F N y-rwBranchInterp F N x∧
      rwBranchInterp F N y-rwBranchInterp F N x ≤ 2*(y-x):=by
    intro x hx y hy hxy
    have hEq:rwBranchInterp F N y-rwBranchInterp F N x=
        ∑j∈Finset.range N,(F (j+1)-F j)*(rwBranchRamp j y-rwBranchRamp j x):=by
      unfold rwBranchInterp
      simp only [mul_sub,Finset.sum_sub_distrib]
      ring
    rw [hEq]
    constructor
    · exact Finset.sum_nonneg (fun j hj=>mul_nonneg (hF j (Finset.mem_range.mp hj)).1
        (sub_nonneg.mpr (rwBranchRamp_mono j hxy)))
    · calc
        _ ≤ ∑j∈Finset.range N,2*(rwBranchRamp j y-rwBranchRamp j x):=
          Finset.sum_le_sum (fun j hj=>mul_le_mul_of_nonneg_right (hF j (Finset.mem_range.mp hj)).2
            (sub_nonneg.mpr (rwBranchRamp_mono j hxy)))
        _=2*(y-x):=by
          rw [←Finset.mul_sum,Finset.sum_sub_distrib,rwBranchRamp_sum,rwBranchRamp_sum,
            max_eq_right hx.1,max_eq_right hy.1,max_eq_left (sub_nonpos.mpr hx.2),max_eq_left (sub_nonpos.mpr hy.2)]
          ring
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro x hx y hy
  rw [Real.dist_eq,Real.dist_eq]
  change |rwBranchInterp F N x-rwBranchInterp F N y| ≤ 2*|x-y|
  rcases le_total x y with h|h
  · obtain ⟨h1,h2⟩:=hDiff x hx y hy h
    rw [abs_sub_comm (rwBranchInterp F N x),abs_of_nonneg h1,abs_of_nonpos (sub_nonpos.mpr h)]
    linarith
  · obtain ⟨h1,h2⟩:=hDiff y hy x hx h
    rw [abs_of_nonneg h1,abs_of_nonneg (sub_nonneg.mpr h)]
    exact h2

theorem rwBranchInterp_integer (F:ℕ→ℝ){N k:ℕ}(hk:k ≤ N):
    rwBranchInterp F N (k:ℝ)=F k:=by
  have hL:∀j < k,rwBranchRamp j (k:ℝ)=1:=by
    intro j hj
    have hJ:(j:ℝ)+1 ≤ k:=by exact_mod_cast (show j+1 ≤ k by omega)
    unfold rwBranchRamp
    rw [max_eq_right (by linarith),min_eq_left (by linarith)]
  have hH:∀j,N > j → k ≤ j → rwBranchRamp j (k:ℝ)=0:=by
    intro j hj hkj
    have hJ:(k:ℝ) ≤ j:=by exact_mod_cast hkj
    unfold rwBranchRamp
    rw [max_eq_left (by linarith),min_eq_right (by norm_num)]
  have hEq:∑j∈Finset.range N,(F (j+1)-F j)*rwBranchRamp j (k:ℝ)=
       ∑j∈Finset.range k,(F (j+1)-F j):=by
    rw [←Finset.sum_subset (Finset.range_mono hk)
      (fun j hj hn=>by rw [hH j (Finset.mem_range.mp hj) (Nat.le_of_not_gt (fun h=>hn (Finset.mem_range.mpr h))),mul_zero])]
    exact Finset.sum_congr rfl (fun j hj=>by rw [hL j (Finset.mem_range.mp hj),mul_one])
  have hTel:∀n:ℕ,∑j∈Finset.range n,(F (j+1)-F j)=F n-F 0:=by
    intro n
    induction n with
    | zero=>simp
    | succ n IH=>rw [Finset.sum_range_succ,IH];ring
  unfold rwBranchInterp
  rw [hEq,hTel]
  ring

def rwBranchActualProfile (S N:ℕ) (P:Finset (ℤ×ℤ)):ℝ→ℝ:=
  rwBranchInterp (rwBranchValue S N P) N

theorem rwBranchActualProfile_lip {S N:ℕ}(hS:1 < S){P:Finset (ℤ×ℤ)}(hP:P.Nonempty):
    LipschitzOnWith 2 (rwBranchActualProfile S N P) (Set.Icc (0:ℝ) N):=
  rwBranchInterp_lip (fun j hj=>rwBranchValue_step hS hj hP)

theorem rwBranchValue_powRatio {S N j k:ℕ}(hS:1 < S){P:Finset (ℤ×ℤ)}(hP:P.Nonempty):
    (1/(S:ℝ))^(rwBranchValue S N P j-rwBranchValue S N P k)=
      (rwBranchCount S N P k:ℝ)/(rwBranchCount S N P j:ℝ):=by
  have hSr:1 < (S:ℝ):=by exact_mod_cast hS
  have hS0:0 < (S:ℝ):=zero_lt_one.trans hSr
  have hLg:0 < Real.log (S:ℝ):=Real.log_pos hSr
  have hA:0 < (rwBranchCount S N P j:ℝ):=by exact_mod_cast rwBranchCount_pos hP j
  have hB:0 < (rwBranchCount S N P k:ℝ):=by exact_mod_cast rwBranchCount_pos hP k
  rw [Real.rpow_def_of_pos (by positivity : 0 < 1/(S:ℝ)),Real.log_div one_ne_zero hS0.ne',Real.log_one,zero_sub]
  unfold rwBranchValue
  rw [show -Real.log (S:ℝ)*(Real.log (rwBranchCount S N P j:ℝ)/Real.log (S:ℝ)-
      Real.log (rwBranchCount S N P k:ℝ)/Real.log (S:ℝ))=
        Real.log (rwBranchCount S N P k:ℝ)-Real.log (rwBranchCount S N P j:ℝ) by field_simp [hLg.ne'];ring,
    Real.exp_sub,Real.exp_log hA,Real.exp_log hB]

end
end R532
