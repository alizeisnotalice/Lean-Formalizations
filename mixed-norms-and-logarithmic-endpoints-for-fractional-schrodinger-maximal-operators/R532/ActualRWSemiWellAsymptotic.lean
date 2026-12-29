module
public import R532.ActualRWSemiWellInductionStep
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset Metric Asymptotics
open scoped Classical ENNReal NNReal Topology BigOperators
noncomputable section
set_option maxHeartbeats 4000000

theorem rwDyadic_poly_eventual {η:ℝ}(hη:0<η)(C:ℝ)(hC:0≤ C)(k:ℕ):
    ∃n₀:ℕ,∀n≥ n₀,C*((n:ℝ)+3)^k≤(2:ℝ)^(η*n):=by
  have hlog:0<Real.log 2:=Real.log_pos (by norm_num)
  have hE:=isLittleO_pow_exp_pos_mul_atTop k (mul_pos hlog hη)
  have hPos:0<C*4^k+1:=by positivity
  have hε:0<1/(C*4^k+1):=by positivity
  obtain ⟨x,hx⟩:=eventually_atTop.1 (hE.bound hε)
  obtain ⟨n₀,hn₀⟩:=exists_nat_gt (max x 1)
  refine ⟨n₀,?_⟩
  intro n hn
  have hN:(n₀:ℝ)≤ n:=by exact_mod_cast hn
  have hn1:1≤(n:ℝ):=(le_max_right _ _).trans (hn₀.le.trans hN)
  have hx':x≤(n:ℝ):=(le_max_left _ _).trans (hn₀.le.trans hN)
  have H:=hx n hx'
  rw [Real.norm_of_nonneg (by positivity : 0≤(n:ℝ)^k),
      Real.norm_of_nonneg (Real.exp_pos _).le] at H
  have hBound:(n:ℝ)+3≤4*n:=by linarith
  have hB:=pow_le_pow_left₀ (by positivity : 0≤(n:ℝ)+3) hBound k
  have hE':Real.exp ((Real.log 2*η)*(n:ℝ))=(2:ℝ)^(η*n):=by rw [Real.rpow_def_of_pos (by norm_num)];congr 1;ring
  have H':(C*4^k+1)*(n:ℝ)^k≤ Real.exp ((Real.log 2*η)*(n:ℝ)):=by
    have h' := mul_le_mul_of_nonneg_left H hPos.le
    exact h'.trans_eq (by field_simp [hPos.ne'] <;> ring)
  calc
    _≤ C*(4*(n:ℝ))^k:=mul_le_mul_of_nonneg_left hB hC
    _=C*4^k*(n:ℝ)^k:=by rw [mul_pow];ring
    _≤(C*4^k+1)*(n:ℝ)^k:=mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity)
    _≤_:=H'.trans_eq hE'

theorem rwDyadic_poly_uniform {η:ℝ}(hη:0<η)(C:ℝ)(hC:0≤ C)(k:ℕ):
    ∃K:ℝ,1≤ K∧∀n:ℕ,C*((n:ℝ)+3)^k≤ K*(2:ℝ)^(η*n):=by
  obtain ⟨n₀,h₀⟩:=rwDyadic_poly_eventual hη C hC k
  let K:=C*((n₀:ℝ)+3)^k+1
  have hK:1≤ K:=by
    dsimp[K]
    have H:0≤C*((n₀:ℝ)+3)^k:=by positivity
    linarith only [H]
  refine ⟨K,hK,?_⟩
  intro n
  have hR:1≤(2:ℝ)^(η*n):=Real.one_le_rpow (by norm_num) (by positivity)
  by_cases hn:n₀≤ n
  · exact (h₀ n hn).trans (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hK (by positivity : 0≤(2:ℝ)^(η*n)))
  · have hn':(n:ℝ)≤ n₀:=by exact_mod_cast (le_of_lt (lt_of_not_ge hn))
    have H:=pow_le_pow_left₀ (show 0≤(n:ℝ)+3 by positivity) (show (n:ℝ)+3≤(n₀:ℝ)+3 by linarith only [hn']) k
    have H':C*((n:ℝ)+3)^k≤ K:=by
      have H':=mul_le_mul_of_nonneg_left H hC
      dsimp[K];linarith only [H']
    exact H'.trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hR (zero_le_one.trans hK))

theorem rwLowLevels_pow_le (s:ℕ):rwLowLevels (2^s)≤ s+3:=by
  have hL:=Nat.pow_log_le_self 2 (show 7*2^s≠0 by positivity)
  unfold rwLowLevels
  by_contra h
  have H: s+3≤ Nat.log 2 (7*2^s):=by omega
  have hP:=Nat.pow_le_pow_right (by norm_num : 0<2) H
  rw [pow_add] at hP
  norm_num at hP
  have hPos:0<2^s:=by positivity
  omega

theorem rwScale_real_loss (η:ℝ)(N:ℕ):
    (rwScale 2 N)^(-5*η)=(2:ℝ)^(5*η*N):=by
  unfold rwScale
  push_cast
  rw [Real.inv_rpow (by positivity : 0≤(2:ℝ)^N),←Real.rpow_natCast_mul (by norm_num : 0≤(2:ℝ)),←Real.rpow_neg (by norm_num : 0≤(2:ℝ))]
  congr 1;ring

theorem rwScale_real_threshold (η:ℝ)(N:ℕ):
    (rwScale 2 N)^(1-2*η)=(2:ℝ)^(-(1-2*η)*N):=by
  unfold rwScale
  push_cast
  rw [Real.inv_rpow (by positivity : 0≤(2:ℝ)^N),←Real.rpow_natCast_mul (by norm_num : 0≤(2:ℝ)),←Real.rpow_neg (by norm_num : 0≤(2:ℝ))]
  congr 1;ring

theorem rwDyadic_loss_coarsen (η:ℝ){N s:ℕ}(hs:s≤ N):
    (rwScale 2 (N-s))^(-5*η)*(2:ℝ)^(5*η*s)=(rwScale 2 N)^(-5*η):=by
  rw [rwScale_real_loss,rwScale_real_loss,←Real.rpow_add (by norm_num : 0<(2:ℝ)),Nat.cast_sub hs]
  congr 1;ring

theorem rwDyadic_threshold_coarsen (η:ℝ){N s:ℕ}(hs:s≤ N):
    (rwScale 2 (N-s))^(1-2*η)=(2:ℝ)^((1-2*η)*s)*(rwScale 2 N)^(1-2*η):=by
  rw [rwScale_real_threshold,rwScale_real_threshold,←Real.rpow_add (by norm_num : 0<(2:ℝ)),Nat.cast_sub hs]
  congr 1;ring

end
end R532
