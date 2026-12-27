module

public import R466.ActualCDModifiedKernelSeries
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Tactic

@[expose] public section

/-! Actual normalized Haar integrals of modified one-dimensional Szegő
kernels. No positive-overlap surrogate is used in the complex Gram bound. -/
namespace R466.CD
noncomputable section
open Classical MeasureTheory Set Complex
open scoped ENNReal BigOperators ComplexConjugate
local instance : Fact (0<(1:ℝ)) := ⟨zero_lt_one⟩

abbrev CAngle := AddCircle (1:ℝ)
abbrev cHaar : Measure CAngle := AddCircle.haarAddCircle

def circPhase (θ : CAngle) : ℂ := (AddCircle.toCircle θ : ℂ)

lemma circPhase_norm (θ : CAngle) : ‖circPhase θ‖=1 := Circle.norm_coe _

lemma circPhase_cont : Continuous circPhase := by
  unfold circPhase
  fun_prop

lemma circPhase_pow_fourier (n : ℕ) (θ : CAngle) :
    circPhase θ^n = AddCircle.fourier (n:ℤ) θ := by
  simp [circPhase,AddCircle.fourier_apply,AddCircle.toCircle_nsmul]

def modifiedKernel (k : ℕ) (lam : ℂ) (θ : CAngle) : ℂ :=
  (1-lam*circPhase θ)⁻¹^(k+1)

lemma modifiedKernel_cont (k : ℕ) {lam : ℂ} (hlam : ‖lam‖<1) :
    Continuous (modifiedKernel k lam) := by
  apply Continuous.pow
  apply Continuous.inv₀ (continuous_const.sub (continuous_const.mul circPhase_cont))
  intro θ h
  change 1-lam*circPhase θ=0 at h
  have hz : lam*circPhase θ=1 := by linear_combination -h
  have he := congrArg norm hz
  rw [norm_mul,circPhase_norm,mul_one,norm_one] at he
  exact hlam.ne he

def modifiedTerm (k : ℕ) (lam : ℂ) (n : ℕ) (θ : CAngle) : ℂ :=
  ((n+k).choose k:ℂ)*lam^n*circPhase θ^n

lemma modifiedTerm_cont (k : ℕ) (lam : ℂ) (n : ℕ) :
    Continuous (modifiedTerm k lam n) := continuous_const.mul (circPhase_cont.pow n)

lemma modifiedTerm_norm (k : ℕ) (lam : ℂ) (n : ℕ) (θ : CAngle) :
    ‖modifiedTerm k lam n θ‖=((n+k).choose k:ℝ)*‖lam‖^n := by
  simp [modifiedTerm,norm_mul,norm_pow,circPhase_norm]

lemma modifiedTerm_sum_norm (k : ℕ) {lam : ℂ} (hlam : ‖lam‖<1) :
    Summable (fun n:ℕ=>((n+k).choose k:ℝ)*‖lam‖^n) :=
  summable_choose_mul_geometric_of_norm_lt_one k (by rwa [Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)])

lemma modifiedKernel_hasSum (k : ℕ) {lam : ℂ} (hlam : ‖lam‖<1) (θ : CAngle) :
    HasSum (fun n:ℕ=>modifiedTerm k lam n θ) (modifiedKernel k lam θ) := by
  have h : ‖lam*circPhase θ‖<1 := by simpa [norm_mul,circPhase_norm] using hlam
  convert hasSum_choose_mul_geometric_of_norm_lt_one k h using 1
  · funext n
    simp [modifiedTerm,mul_pow,mul_assoc]
  · simp [modifiedKernel,inv_pow,one_div]

lemma circPhase_pair (n m : ℕ) :
    (∫θ:CAngle,circPhase θ^n * conj (circPhase θ^m) ∂cHaar) =
      if n=m then 1 else 0 := by
  simp_rw [circPhase_pow_fourier,←AddCircle.fourier_neg]
  change (∫θ:CAngle,AddCircle.fourier (n:ℤ) θ*AddCircle.fourier (-(m:ℤ)) θ ∂cHaar)=_
  simp_rw [mul_comm (AddCircle.fourier (n:ℤ) _)]
  change AddCircle.fourierCoeff (AddCircle.fourier (n:ℤ)) (m:ℤ)=_
  rw [AddCircle.fourierCoeff_fourier]
  by_cases h:n=m <;> simp [h,Pi.single_apply,Int.natCast_inj]

lemma modified_integral_term_pair (k : ℕ) (lam μ : ℂ) (n m : ℕ) :
    (∫θ:CAngle,modifiedTerm k lam n θ*conj (modifiedTerm k μ m θ) ∂cHaar) =
      if n=m then ((n+k).choose k:ℂ)^2*(lam*conj μ)^n else 0 := by
  have hEq : (fun θ=>modifiedTerm k lam n θ*conj (modifiedTerm k μ m θ)) =
      fun θ=>(((n+k).choose k:ℂ)*lam^n*(((m+k).choose k:ℂ)*(conj μ)^m))*
        (circPhase θ^n*conj (circPhase θ^m)) := by
    funext θ
    simp [modifiedTerm,map_mul,map_pow]
    ring
  rw [hEq,integral_const_mul,circPhase_pair]
  split
  · rename_i h; subst m; simp [mul_pow]; ring
  · simp

lemma modified_term_kernel_pair (k : ℕ) (lam : ℂ) {μ : ℂ} (hμ : ‖μ‖<1) (n : ℕ) :
    (∫θ:CAngle,modifiedTerm k lam n θ*conj (modifiedKernel k μ θ) ∂cHaar) =
      ((n+k).choose k:ℂ)^2*(lam*conj μ)^n := by
  have hfun : (fun θ=>modifiedTerm k lam n θ*conj (modifiedKernel k μ θ)) =
      fun θ=>∑'m:ℕ,modifiedTerm k lam n θ*conj (modifiedTerm k μ m θ) := by
    funext θ
    have hs := modifiedKernel_hasSum k hμ θ
    have hc := Complex.conjCLE.toContinuousLinearMap.hasSum hs
    exact (hc.mul_left _).tsum_eq.symm
  rw [hfun,←integral_tsum_of_summable_integral_norm]
  · simp_rw [modified_integral_term_pair]
    rw [tsum_eq_single n]
    · simp
    · intro m hm
      simp [Ne.symm hm]
  · intro m
    exact ((modifiedTerm_cont k lam n).mul
      (continuous_conj.comp (modifiedTerm_cont k μ m))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  · have hs := (modifiedTerm_sum_norm k hμ).mul_left (((n+k).choose k:ℝ)*‖lam‖^n)
    convert hs using 1
    funext m
    simp [norm_mul,modifiedTerm_norm,integral_const,measureReal_def]

/-- Actual complex pairing, not an inequality on absolute-value overlaps. -/
theorem modifiedKernel_pair_exact (k : ℕ) {lam μ : ℂ} (hlam : ‖lam‖<1) (hμ : ‖μ‖<1) :
    (∫θ:CAngle,modifiedKernel k lam θ*conj (modifiedKernel k μ θ) ∂cHaar) =
      ∑'n:ℕ,((n+k).choose k:ℂ)^2*(lam*conj μ)^n := by
  have hfun : (fun θ=>modifiedKernel k lam θ*conj (modifiedKernel k μ θ)) =
      fun θ=>∑'n:ℕ,modifiedTerm k lam n θ*conj (modifiedKernel k μ θ) := by
    funext θ
    exact ((modifiedKernel_hasSum k hlam θ).mul_right _).tsum_eq.symm
  rw [hfun,←integral_tsum_of_summable_integral_norm]
  · simp_rw [modified_term_kernel_pair k lam hμ]
  · intro n
    exact ((modifiedTerm_cont k lam n).mul
      (continuous_conj.comp (modifiedKernel_cont k hμ))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  · have hInt : Integrable (fun θ=>‖modifiedKernel k μ θ‖) cHaar :=
      (modifiedKernel_cont k hμ).norm.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hs := (modifiedTerm_sum_norm k hlam).mul_right (∫θ,‖modifiedKernel k μ θ‖ ∂cHaar)
    convert hs using 1
    funext n
    simp only [norm_mul,Complex.norm_conj,modifiedTerm_norm,integral_const_mul]

theorem modifiedKernel_pair_bound (k : ℕ) {lam μ : ℂ} (hlam : ‖lam‖<1) (hμ : ‖μ‖<1) :
    ‖∫θ:CAngle,modifiedKernel k lam θ*conj (modifiedKernel k μ θ) ∂cHaar‖ ≤
      squareCoeffConstant k / ‖1-lam*conj μ‖^(2*k+1) := by
  rw [modifiedKernel_pair_exact k hlam hμ]
  apply squareCoeffSeries_bound
  rw [norm_mul,Complex.norm_conj]
  nlinarith [norm_nonneg lam,norm_nonneg μ]

lemma modifiedKernel_L2_base {lam : ℂ} (hlam : ‖lam‖<1) :
    (∫θ:CAngle,‖modifiedKernel 0 lam θ‖^2 ∂cHaar) = (1-‖lam‖^2)⁻¹ := by
  have h := congrArg Complex.re (modifiedKernel_pair_exact 0 hlam hlam)
  have hi : Integrable (fun θ=>modifiedKernel 0 lam θ*conj (modifiedKernel 0 lam θ)) cHaar :=
    ((modifiedKernel_cont 0 hlam).mul (continuous_conj.comp (modifiedKernel_cont 0 hlam))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hRe : (∫θ:CAngle,(modifiedKernel 0 lam θ*conj (modifiedKernel 0 lam θ)).re ∂cHaar)=
      (∫θ:CAngle,modifiedKernel 0 lam θ*conj (modifiedKernel 0 lam θ) ∂cHaar).re := integral_re hi
  rw [←hRe] at h
  simp only [Complex.mul_conj,Complex.ofReal_re] at h
  have hlam' : ‖lam*conj lam‖<1 := by rw [norm_mul,norm_conj]; nlinarith [norm_nonneg lam]
  simp only [Nat.add_zero,Nat.choose_zero_right,Nat.cast_one,one_pow,one_mul] at h
  simp_rw [Complex.normSq_eq_norm_sq] at h
  have hq : ‖((‖lam‖^2:ℝ):ℂ)‖<1 := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    nlinarith [norm_nonneg lam]
  rw [(hasSum_geometric_of_norm_lt_one hq).tsum_eq,←Complex.ofReal_one,←Complex.ofReal_sub,
      ←Complex.ofReal_inv,Complex.ofReal_re] at h
  exact h

/-- Uniform H¹ estimate for higher kernel powers, by the exact Poisson
normalization and the elementary denominator lower bound. -/
theorem modifiedKernel_L1_bound (k : ℕ) (hk : 1≤k) {lam : ℂ} (hlam : ‖lam‖<1) :
    (∫θ:CAngle,‖modifiedKernel k lam θ‖ ∂cHaar) ≤
      (2:ℝ)^(k-1)/(1-‖lam‖^2)^k := by
  have hPos : 0<1-‖lam‖ := by linarith
  have hW : 0<1-‖lam‖^2 := by nlinarith [norm_nonneg lam]
  have hInt : Integrable (fun θ=>‖modifiedKernel k lam θ‖) cHaar := (modifiedKernel_cont k hlam).norm.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  have hNorm : ∀θ:CAngle,‖modifiedKernel k lam θ‖ ≤
      ((1-‖lam‖)⁻¹)^(k-1)*‖modifiedKernel 0 lam θ‖^2 := by
    intro θ
    have hD : 1-‖lam‖≤‖1-lam*circPhase θ‖ := by
      have h:=norm_sub_norm_le (1:ℂ) (lam*circPhase θ)
      simpa [norm_mul,circPhase_norm] using h
    have hInv : ‖(1-lam*circPhase θ)⁻¹‖≤(1-‖lam‖)⁻¹ := by
      rw [norm_inv]
      exact inv_anti₀ hPos hD
    simp only [modifiedKernel,norm_pow,Nat.zero_add,pow_one]
    rw [show k+1=k-1+2 by omega,pow_add]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hInv _) (sq_nonneg _)
  calc
    _ ≤ ∫θ,((1-‖lam‖)⁻¹)^(k-1)*‖modifiedKernel 0 lam θ‖^2 ∂cHaar := by
      apply integral_mono hInt _ hNorm
      exact ((modifiedKernel_cont 0 hlam).norm.pow 2).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _) |>.const_mul _
    _ = ((1-‖lam‖)⁻¹)^(k-1)*(1-‖lam‖^2)⁻¹ := by rw [integral_const_mul,modifiedKernel_L2_base hlam]
    _ ≤ _ := by
      have hi : (1-‖lam‖)⁻¹≤2*(1-‖lam‖^2)⁻¹ := by
        field_simp [hPos.ne',hW.ne']; nlinarith [norm_nonneg lam]
      calc
        _ ≤ (2*(1-‖lam‖^2)⁻¹)^(k-1)*(1-‖lam‖^2)⁻¹ :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hi _) (by positivity)
        _ = _ := by
          rw [mul_pow,mul_assoc,←pow_succ,show k-1+1=k by omega,inv_pow,div_eq_mul_inv]

end
end R466.CD
