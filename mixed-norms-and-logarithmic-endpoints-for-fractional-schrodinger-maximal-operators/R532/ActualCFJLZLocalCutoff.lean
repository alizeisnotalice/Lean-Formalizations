module
public import R532.ActualCFJLZLocalKernelBound
public import Mathlib.Analysis.Fourier.LpSpace

@[expose] public section
noncomputable section
namespace R532.CFJLZSelection
open MeasureTheory Set Finset FourierTransform Filter LineDeriv
open scoped Classical BigOperators ENNReal NNReal FourierTransform SchwartzMap ContDiff Topology ComplexConjugate
set_option maxHeartbeats 1000000

def actualLocalCutoff (ξ:ℝ):ℝ:=
  Real.smoothTransition (4*(ξ+3/4))*Real.smoothTransition (4*(3/4-ξ))

theorem actualLocalCutoff_smooth:ContDiff ℝ ∞ actualLocalCutoff:=by
  unfold actualLocalCutoff
  exact (Real.smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_id.add contDiff_const))).mul
    (Real.smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_const.sub contDiff_id)))

theorem actualLocalCutoff_range (ξ:ℝ):0 ≤ actualLocalCutoff ξ∧actualLocalCutoff ξ ≤ 1:=by
  unfold actualLocalCutoff
  exact ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _),
    (mul_le_mul (Real.smoothTransition.le_one _) (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _) (by norm_num : (0:ℝ)≤1)).trans_eq (by norm_num)⟩

theorem actualLocalCutoff_one {ξ:ℝ}(h:ξ ∈ Icc (-(1/2):ℝ) (1/2)):actualLocalCutoff ξ=1:=by
  unfold actualLocalCutoff
  rw [Real.smoothTransition.one_of_one_le (by linarith [h.1]),Real.smoothTransition.one_of_one_le (by linarith [h.2]),mul_one]

theorem actualLocalCutoff_support : Function.support actualLocalCutoff⊆Ioo (-(3/4):ℝ) (3/4):=by
  intro x hx
  by_contra! h
  have H:x ≤  -(3/4:ℝ)∨3/4 ≤ x:=by simpa only [Set.mem_Ioo,not_and_or,not_lt] using h
  apply hx
  unfold actualLocalCutoff
  rcases H with h|h
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith),zero_mul]
  · rw [Real.smoothTransition.zero_of_nonpos (x:=4*(3/4-x)) (by linarith),mul_zero]

theorem actualLocalCutoff_derivativeBound (N:ℕ):
    ∃B:ℝ,0 ≤ B ∧ ∀j ≤ N,∀x ∈ Icc (-1:ℝ) 1,|iteratedDeriv j actualLocalCutoff x| ≤ B:=by
  have hOne (j:ℕ):∃B:ℝ,0 ≤ B∧∀x ∈ Icc (-1:ℝ) 1,|iteratedDeriv j actualLocalCutoff x| ≤ B:=by
    have hC:Continuous (fun x=>|iteratedDeriv j actualLocalCutoff x|):=
      (actualLocalCutoff_smooth.continuous_iteratedDeriv j (by simp)).abs
    obtain ⟨y,hy,hm⟩:=isCompact_Icc.exists_isMaxOn (show (Icc (-1:ℝ) 1).Nonempty from ⟨0,by norm_num⟩) hC.continuousOn
    exact ⟨_,abs_nonneg _,hm⟩
  choose C hC hB using hOne
  refine ⟨∑j ∈ Finset.range (N+1),C j,Finset.sum_nonneg (fun j _=>hC j),?_⟩
  intro j hj x hx
  exact (hB j x hx).trans (Finset.single_le_sum (fun k _=>hC k) (Finset.mem_range.mpr (by omega)))

def localFrequencyCutoff : ℝ → ℂ:=fun x=>(actualLocalCutoff x:ℂ)

theorem localFrequencyCutoff_smooth : ContDiff ℝ ∞ localFrequencyCutoff:=
  Complex.ofRealCLM.contDiff.comp actualLocalCutoff_smooth

theorem localFrequencyCutoff_norm (x:ℝ):‖localFrequencyCutoff x‖ ≤ 1:=by
  unfold localFrequencyCutoff
  rw [Complex.norm_real,Real.norm_of_nonneg (actualLocalCutoff_range x).1]
  exact (actualLocalCutoff_range x).2

theorem localFrequencyCutoff_support : Function.support localFrequencyCutoff⊆Icc (-1:ℝ) 1:=by
  intro x hx
  have H:actualLocalCutoff x≠0:=fun he=>hx (by simp [localFrequencyCutoff,he])
  have hh:=actualLocalCutoff_support H
  exact ⟨by linarith [hh.1],by linarith [hh.2]⟩

theorem localFrequencyCutoff_compact:HasCompactSupport localFrequencyCutoff:=
  HasCompactSupport.of_support_subset_isCompact isCompact_Icc localFrequencyCutoff_support

def actualLocalTestPacket (m:ℝ → ℂ)(hm:ContDiff ℝ ∞ m):LinePacket:=
  (localFrequencyCutoff_compact.mul_right).toSchwartzMap
    (localFrequencyCutoff_smooth.mul hm)

@[simp] theorem actualLocalTestPacket_apply (m:ℝ → ℂ)(hm:ContDiff ℝ ∞ m)(x:ℝ):
    actualLocalTestPacket m hm x=localFrequencyCutoff x*m x:=rfl

theorem actualLocalTestPacket_support (m:ℝ → ℂ)(hm:ContDiff ℝ ∞ m):
    Function.support (actualLocalTestPacket m hm:ℝ → ℂ)⊆Icc (-1:ℝ) 1:=by
  intro x hx
  apply localFrequencyCutoff_support
  intro h
  exact hx (by simp [h])

theorem actualLocalTestPacket_derivative (N:ℕ)(D:ℝ)(hD:0 ≤ D):
    ∃B:ℝ,0 ≤ B∧∀(m:ℝ → ℂ)(hm:ContDiff ℝ ∞ m)(k:ℝ),1 ≤ k → 
      (∀j ≤ N,∀x ∈ Icc (-1:ℝ) 1,‖iteratedDeriv j m x‖ ≤ D*k^j) → 
      ∀x ∈ Icc (-1:ℝ) 1,∀j ≤ N,‖iteratedDeriv j (actualLocalTestPacket m hm) x‖ ≤ B*k^j:=by
  obtain ⟨A,hA,hb⟩:=actualLocalCutoff_derivativeBound N
  let B:=A*D*(2:ℝ)^N
  refine ⟨B,by unfold B;positivity,?_⟩
  intro m hm k hk hmD x hx j hj
  have h₁:ContDiffAt ℝ j localFrequencyCutoff x:=localFrequencyCutoff_smooth.contDiffAt.of_le (by simp)
  have h₂:ContDiffAt ℝ j m x:=hm.contDiffAt.of_le (by simp)
  have he:(actualLocalTestPacket m hm:ℝ → ℂ)=localFrequencyCutoff*m:=rfl
  rw [he,iteratedDeriv_mul h₁ h₂]
  apply (norm_sum_le _ _).trans
  have hTerm:∀i ∈ Finset.range (j+1),‖(j.choose i:ℂ)*iteratedDeriv i localFrequencyCutoff x*iteratedDeriv (j-i) m x‖ ≤ (j.choose i:ℝ)*A*D*k^j:=by
    intro i hi
    have hi':i ≤ j:=Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    have hA':‖iteratedDeriv i localFrequencyCutoff x‖ ≤ A:=by
      unfold localFrequencyCutoff
      rw [complex_cast_iterated_deriv _ actualLocalCutoff_smooth,Complex.norm_real,Real.norm_eq_abs]
      exact hb i (hi'.trans hj) x hx
    have hD':‖iteratedDeriv (j-i) m x‖ ≤ D*k^j:=
      (hmD _ ((Nat.sub_le j i).trans hj) x hx).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hk (Nat.sub_le _ _)) hD)
    rw [norm_mul,norm_mul,Complex.norm_natCast]
    exact (mul_le_mul (mul_le_mul_of_nonneg_left hA' (Nat.cast_nonneg _)) hD' (norm_nonneg _) (by positivity)).trans_eq (by ring)
  calc
    _ ≤ ∑i ∈ Finset.range (j+1),(j.choose i:ℝ)*A*D*k^j:=Finset.sum_le_sum hTerm
    _=(2:ℝ)^j*A*D*k^j:=by rw [←Finset.sum_mul,←Finset.sum_mul,←Finset.sum_mul,←Nat.cast_sum,Nat.sum_range_choose,Nat.cast_pow,Nat.cast_ofNat]
    _ ≤ _:=by unfold B; nlinarith only [mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num:1 ≤ (2:ℝ)) hj) (show 0 ≤ A*D*k^j by positivity)]

end R532.CFJLZSelection
