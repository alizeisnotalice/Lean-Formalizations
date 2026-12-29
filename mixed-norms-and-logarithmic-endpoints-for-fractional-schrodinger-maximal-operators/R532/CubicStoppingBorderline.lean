module
public import R532.CubicStoppingDivergence
public import Mathlib.Analysis.PSeries

@[expose] public section
namespace R532
open Filter Set MeasureTheory
open scoped Topology ENNReal SchwartzMap Classical
noncomputable section
set_option maxHeartbeats 5000000

theorem cubic_borderline_series_diverges:
    ¬Summable (fun j:ℕ=>((j+2:ℕ):ℝ)^(-2*(1/2:ℝ))*
      (Real.log ((j+2:ℕ):ℝ))^(-2*(1/2:ℝ))):=by
  let f:ℕ→ℝ:=fun j=>if j≤1 then 2 else 1/((j:ℝ)*Real.log j)
  have hlog2:0<Real.log 2:=Real.log_pos (by norm_num)
  have hNonneg:∀j,0≤f j:=by
    intro j;unfold f;split
    · norm_num
    · have hj:1<(j:ℝ):=by exact_mod_cast (by omega:1<j)
      have hLog:0<Real.log j:=Real.log_pos hj
      positivity
  have hMon:∀⦃m n:ℕ⦄,0<m→m≤n→f n≤f m:=by
    intro m n hm hmn
    by_cases hm₁:m≤1
    · by_cases hn₁:n≤1
      · simp [f,hm₁,hn₁]
      · have hn:2≤(n:ℝ):=by exact_mod_cast (by omega:2≤n)
        have hLog:Real.log 2≤Real.log n:=Real.log_le_log (by norm_num) hn
        have hh:1/2≤Real.log n:=by linarith [Real.log_two_gt_d9]
        have hPos:0<(n:ℝ)*Real.log n:=by positivity
        simp only [f,if_pos hm₁,if_neg hn₁]
        apply (div_le_iff₀ hPos).mpr
        nlinarith [mul_le_mul hn hh (show 0≤(1/2:ℝ) by norm_num) (show 0≤(n:ℝ) by positivity)]
    · have hn₁:¬n≤1:=by omega
      have hmR:1<(m:ℝ):=by exact_mod_cast (by omega:1<m)
      have hmnR:(m:ℝ)≤n:=by exact_mod_cast hmn
      have hPos:0<(m:ℝ)*Real.log m:=mul_pos (by linarith) (Real.log_pos hmR)
      simp only [f,if_neg hm₁,if_neg hn₁]
      exact div_le_div_of_nonneg_left (by norm_num) hPos (mul_le_mul hmnR (Real.log_le_log (by linarith) hmnR) (Real.log_nonneg hmR.le) (by positivity:0≤(n:ℝ)))
  intro hS
  have H:Summable (fun j:ℕ=>f (j+2)):=by
    apply hS.congr
    intro j
    simp [f,show ¬j+2≤1 by omega,show (-2:ℝ)*(1/2)= -1 by norm_num,Real.rpow_neg_one,one_div,mul_inv,mul_comm]
  have hAll:Summable f:=(summable_nat_add_iff 2).mp H
  have hCond:Summable (fun k:ℕ=>(2:ℝ)^k*f (2^k)):=(summable_condensed_iff_of_nonneg hNonneg hMon).mpr hAll
  have hShift:Summable (fun k:ℕ=>(2:ℝ)^(k+1)*f (2^(k+1))):=(summable_nat_add_iff 1).mpr hCond
  have HH:Summable (fun k:ℕ=>((k+1:ℕ):ℝ)⁻¹):=by
    apply (hShift.mul_left (Real.log 2)).congr
    intro k
    have hk:¬(2:ℕ)^(k+1)≤1:=by
      rw [pow_succ]
      have H:0<(2:ℕ)^k:=by positivity
      omega
    simp only [f,if_neg hk,Nat.cast_pow,Nat.cast_ofNat,Real.log_pow]
    have hK:0<((k+1:ℕ):ℝ):=by positivity
    field_simp [hlog2.ne',hK.ne'] <;> ring
  exact Real.not_summable_natCast_inv ((summable_nat_add_iff 1).mp HH)

theorem actual_cubic_borderline_divergence {α:ℝ}(hα:0<α)(hα1:α<1):
    ∃f:GlideL2,(∀ᵐ x∂volume,(f x).im=0) ∧
      (∃g₂:Lp ℂ 2 (volume:Measure ℝ),∃gInf:Lp ℂ ⊤ (volume:Measure ℝ),
        TemperedDistribution.fourierMultiplierCLM ℂ (glidePaperSymbol (α/6) 0 (1/2) (1/2))
          (f:TemperedDistribution ℝ ℂ)=(g₂:TemperedDistribution ℝ ℂ) ∧
        TemperedDistribution.fourierMultiplierCLM ℂ (glidePaperSymbol (α/6) 0 (1/2) (1/2))
          (f:TemperedDistribution ℝ ℂ)=(gInf:TemperedDistribution ℝ ℂ)) ∧
      ∀ᵐ x∂volume,GlideDiverges α f x:=by
  apply actual_cubic_endpoint_divergence hα hα1 _ cubic_borderline_series_diverges
  apply Eventually.of_forall
  intro x
  unfold actualLogWeight
  rw [Real.rpow_zero,one_mul]
  exact one_le_mul_of_one_le_of_one_le (Real.one_le_rpow (actualLogLevel_ge_one 2 _) (by norm_num))
    (Real.one_le_rpow (actualLogLevel_ge_one 3 _) (by norm_num))

end
end R532
