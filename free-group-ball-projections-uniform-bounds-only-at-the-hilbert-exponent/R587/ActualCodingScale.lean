module
public import R587.PublicPaperVocabulary
public import R587.ActualGapConcentration
public import R587.ActualSelectorRounding
@[expose] public section
noncomputable section
namespace R587
namespace PaperGenerator

-- R587.PaperGenerator.codingN is defined in the literal public mathematical vocabulary.
-- R587.PaperGenerator.codingK is defined in the literal public mathematical vocabulary.

theorem codingK_bounds {A₀:ℝ}(hA:0  <  A₀){M:ℕ}(hM:0  <  M):
    A₀*(M:ℝ)^3 ≤ codingK A₀ M ∧ codingK A₀ M ≤ (A₀+1)*(M:ℝ)^3:=by
  have h:=Nat.le_ceil (A₀*(M:ℝ)^3)
  have h' := Nat.ceil_lt_add_one (show 0 ≤ A₀*(M:ℝ)^3 by positivity)
  have hm1:1 ≤ (M:ℝ):=by exact_mod_cast hM
  have hm3 : 1 ≤ (M:ℝ)^3:=one_le_pow₀ hm1
  exact ⟨h,by unfold codingK; nlinarith [h']⟩

theorem codingK_natUpper {A₀:ℝ}(hA:0 < A₀){M K:ℕ}(hM:0 < M)
    (hK:A₀+1 ≤ (K:ℝ)):
    codingK A₀ M ≤ K*M^3:=by
  have h:((codingK A₀ M:ℕ):ℝ) ≤ (K:ℝ)*(M:ℝ)^3:=
    (codingK_bounds hA hM).2.trans (mul_le_mul_of_nonneg_right hK (by positivity))
  exact_mod_cast h

theorem codingK_ge_two {A₀:ℝ}(hA:0 < A₀){M:ℕ}(hM:0 < M)(hLarge:2 ≤ A₀*(M:ℝ)^3):
    2 ≤ codingK A₀ M:=by exact_mod_cast hLarge.trans (codingK_bounds hA hM).1

theorem codingN_pos {M:ℕ}(hM:0 < M):0 < codingN M:=by unfold codingN;positivity

theorem codingRoot_upper {A₀:ℝ}(hA:0 < A₀){M K:ℕ}(hM:0 < M)(hK:A₀+1 ≤ (K:ℝ))
    (D:SmallRadialProjection (codingK A₀ M)):
    gapRoot (codingK A₀ M) ≤ (K+1:ℝ)*M:=by
  have hm1:(1:ℝ) ≤ M:=by exact_mod_cast hM
  have hk1:(1:ℝ) ≤ K+1:=by linarith [show (0:ℝ)≤K by positivity]
  apply (pow_le_pow_iff_left₀ (gapRoot_pos D).le (by positivity) (by norm_num: (3:ℕ)≠0)).mp
  rw [gapRoot_cube D]
  calc
    _ ≤ (K:ℝ)*(M:ℝ)^3:=by exact_mod_cast codingK_natUpper hA hM hK
    _ ≤ (K+1:ℝ)^3*(M:ℝ)^3:=by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      have h:K+1 ≤ (K+1:ℝ)^3:=by
        have H:=pow_le_pow_right₀ hk1 (show 1≤(3:ℕ) by decide)
        simpa using H
      linarith
    _=_:=by ring

theorem codingN_log_upper {M:ℕ}(hM:0 < M):
    Real.log (2*(codingN M:ℝ)) ≤ 5*(M:ℝ):=by
  have hp:(0:ℝ) < M:=by exact_mod_cast hM
  have hm1:1 ≤ (M:ℝ):=by exact_mod_cast hM
  unfold codingN
  rw [Nat.cast_pow,Real.log_mul (by norm_num) (by positivity),Real.log_pow]
  have h:=Real.log_le_sub_one_of_pos hp
  have h₂:=Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)
  norm_num at *
  linarith

theorem codingBitWidth_upper {n k:ℕ}{M K:ℕ}(hM:0 < M)
    (hn:n=M^4)(hk:k ≤ K*M^3)(hK:1+2*K ≤ 2^K):
    bitWidth n k ≤ 4*M+K:=by
  unfold bitWidth
  apply (Nat.clog_le_iff_le_pow (by norm_num:1 < 2)).mpr
  subst n
  have hm:M ≤ 2^M:=by
    clear hk hM
    induction M with
    | zero=>simp
    | succ M ih=>
      rw [pow_succ]
      have hp:0<2^M:=by positivity
      omega
  have hm':M^3 ≤ M^4:=by
    rw [pow_succ]
    exact Nat.le_mul_of_pos_right (M^3) hM
  calc
    _ ≤ M^4+2*(K*M^3):=by omega
    _ ≤ M^4+2*(K*M^4):=by gcongr
    _=(1+2*K)*M^4:=by ring
    _ ≤ 2^K*(2^M)^4:=Nat.mul_le_mul hK (Nat.pow_le_pow_left hm _)
    _=2^(4*M+K):=by rw [←pow_mul,pow_add];ring

theorem codingBitWidth_linear {M K B:ℕ}(hM:0 < M)(hk:codingK (K:ℝ) M ≤ B*M^3)
    (hB:1+2*B ≤ 2^B):
    bitWidth (codingN M) (codingK (K:ℝ) M) ≤ (4+B)*M:=by
  have H:=codingBitWidth_upper hM (show codingN M=M^4 from rfl) hk hB
  exact H.trans (by nlinarith)

end PaperGenerator
end R587
