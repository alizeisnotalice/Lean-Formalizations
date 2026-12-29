module
public import R532.CubicStoppingLogWeights

@[expose] public section
namespace R532
open Filter Set Finset
open scoped Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 7000000

theorem cubicTable_log_levels {N₀:ℝ}(hN:Real.exp 1≤N₀){D:ℕ}(hD:16≤D):
    ∃C₂ C₃:ℝ,1≤C₂ ∧ 1≤C₃ ∧ ∀j:ℕ,2≤j →
      (j:ℝ)≤actualLogLevel 2 (cubicTableFreq N₀ D j) ∧
      actualLogLevel 2 (cubicTableFreq N₀ D j)≤C₂*j ∧
      Real.log j≤actualLogLevel 3 (cubicTableFreq N₀ D j) ∧
      actualLogLevel 3 (cubicTableFreq N₀ D j)≤C₃*Real.log j:=by
  have hN0:0<N₀:=(Real.exp_pos 1).trans_le hN
  have hN1:1≤N₀:=(Real.one_le_exp (by norm_num)).trans hN
  have hNlog:1≤Real.log N₀:=by rw [←Real.log_exp 1];exact Real.log_le_log (by positivity) hN
  have hDlog:1≤Real.log D:=by
    rw [←Real.log_exp 1]
    apply Real.log_le_log (by positivity)
    exact (Real.exp_one_lt_three.le.trans (by norm_num: (3:ℝ)≤16)).trans (by exact_mod_cast hD)
  let C₀:=Real.log (Real.exp 1+Real.log (Real.exp 1+2)+1)
  let C₂:=Real.log D+Real.log (Real.log N₀)+C₀
  have hC₀:0≤C₀:=Real.log_nonneg (by
    have h:=Real.log_nonneg (show 1≤Real.exp 1+2 by linarith [Real.exp_pos 1])
    linarith [Real.exp_pos 1])
  have hC₂:1≤C₂:=by dsimp [C₂];linarith [Real.log_nonneg hNlog]
  let C₃:=1+Real.log (Real.exp 1+C₂)/Real.log 2
  have hlog2:0<Real.log 2:=Real.log_pos (by norm_num)
  have hC₃:1≤C₃:=by
    dsimp [C₃]
    have h:0≤Real.log (Real.exp 1+C₂):=Real.log_nonneg (by linarith [Real.exp_pos 1])
    linarith [div_nonneg h hlog2.le]
  refine ⟨C₂,C₃,hC₂,hC₃,?_⟩
  intro j hj
  let N:=cubicTableFreq N₀ D j
  have hjR:(2:ℝ)≤j:=by exact_mod_cast hj
  have hN':Real.exp 1≤N:=hN.trans (cubicTableFreq_ge hN1 (by omega) j)
  have hL:=glideLogLevel_two_bounds hN'
  have hEq:Real.log (Real.log N)=(j:ℝ)*Real.log D+Real.log (Real.log N₀):=by
    dsimp [N]
    rw [cubicTableFreq_log hN0,Real.log_mul (by positivity:D^j≠(0:ℝ)) (by linarith:Real.log N₀≠0),Real.log_pow]
  have h₁:(j:ℝ)≤actualLogLevel 2 N:=by
    rw [hEq] at hL
    nlinarith [mul_nonneg (show 0≤(j:ℝ) by positivity) (show 0≤Real.log D-1 by linarith),Real.log_nonneg hNlog]
  have h₂:actualLogLevel 2 N≤C₂*j:=by
    rw [hEq] at hL
    dsimp [C₂]
    nlinarith [mul_nonneg (show 0≤(j:ℝ)-1 by linarith) (Real.log_nonneg hNlog),
      mul_nonneg (show 0≤(j:ℝ)-1 by linarith) hC₀]
  have hjPos:0<(j:ℝ):=by linarith
  have h₃:Real.log j≤actualLogLevel 3 N:=by
    change Real.log j≤Real.log (Real.exp 1+actualLogLevel 2 N)
    exact Real.log_le_log hjPos (by linarith [Real.exp_pos 1])
  have h₄:actualLogLevel 3 N≤C₃*Real.log j:=by
    change Real.log (Real.exp 1+actualLogLevel 2 N)≤_
    have hLog:Real.log 2≤Real.log j:=Real.log_le_log (by norm_num) hjR
    calc
      _≤Real.log ((Real.exp 1+C₂)*j):=Real.log_le_log (by have H:=actualLogLevel_pos 2 N;positivity) (by
        nlinarith [mul_nonneg (Real.exp_nonneg 1) (show 0≤(j:ℝ)-1 by linarith)])
      _=Real.log (Real.exp 1+C₂)+Real.log j:=Real.log_mul (by positivity) hjPos.ne'
      _ ≤ C₃*Real.log j:=by
        dsimp [C₃]
        have hNonneg:0≤Real.log (Real.exp 1+C₂):=Real.log_nonneg (by linarith [Real.exp_pos 1])
        have hh:1≤Real.log j/Real.log 2:=(le_div_iff₀ hlog2).mpr (by simpa using hLog)
        calc
          _ ≤ Real.log (Real.exp 1+C₂)*(Real.log j/Real.log 2)+Real.log j:=add_le_add (by simpa using mul_le_mul_of_nonneg_left hh hNonneg) le_rfl
          _ = _:=by ring
  exact ⟨h₁,h₂,h₃,h₄⟩

theorem cubic_rpow_compare {b x C q:ℝ}(hb:0<b)(hC:1≤C)(hL:b≤x)(hU:x≤C*b):
    x^q≤C^|q| * b^q:=by
  by_cases hq:0≤q
  · rw [abs_of_nonneg hq,←Real.mul_rpow (by linarith:C≥0) hb.le]
    exact Real.rpow_le_rpow (hb.le.trans hL) hU hq
  · exact (Real.rpow_le_rpow_of_nonpos hb hL (le_of_not_ge hq)).trans
      (le_mul_of_one_le_left (Real.rpow_nonneg hb.le _) (Real.one_le_rpow hC (abs_nonneg q)))

theorem cubicTable_log_weight_upper {N₀:ℝ}(hN:Real.exp 1≤N₀){D:ℕ}(hD:16≤D)(γ κ:ℝ):
    ∃C:ℝ,0<C ∧ ∀j:ℕ,2≤j →
      actualLogWeight 0 γ κ (cubicTableFreq N₀ D j)≤C*(j:ℝ)^γ*(Real.log j)^κ:=by
  obtain ⟨C₂,C₃,hC₂,hC₃,h⟩:=cubicTable_log_levels hN hD
  let C:=C₂^|γ| * C₃^|κ|
  have hC:0<C:=by dsimp [C];positivity
  refine ⟨C,hC,?_⟩
  intro j hj
  obtain ⟨h1,h2,h3,h4⟩:=h j hj
  have hjR:(2:ℝ)≤j:=by exact_mod_cast hj
  have hj0:0<(j:ℝ):=by linarith
  have hjLog:0<Real.log j:=Real.log_pos (by linarith)
  have H:=mul_le_mul (cubic_rpow_compare hj0 hC₂ h1 h2 (q:=γ))
    (cubic_rpow_compare hjLog hC₃ h3 h4 (q:=κ))
    (Real.rpow_nonneg (actualLogLevel_pos 3 _).le _) (by positivity:C₂^|γ| * (j:ℝ)^γ≥0)
  unfold actualLogWeight
  rw [Real.rpow_zero,one_mul]
  exact H.trans_eq (by dsimp [C];ring)

theorem cubicTable_coeff_diverges {N₀:ℝ}(hN:Real.exp 1≤N₀){D:ℕ}(hD:16≤D)(γ κ:ℝ)
    (hSeries:¬Summable (fun j:ℕ=>((j+2:ℕ):ℝ)^(-2*γ)*(Real.log ((j+2:ℕ):ℝ))^(-2*κ))):
    Tendsto (fun n:ℕ=>∑j∈Finset.range n,(actualLogWeight 0 γ κ (cubicTableFreq N₀ D (j+1)))⁻¹^2) atTop atTop:=by
  let c:=fun j:ℕ=>(actualLogWeight 0 γ κ (cubicTableFreq N₀ D (j+1)))⁻¹^2
  apply (not_summable_iff_tendsto_nat_atTop_of_nonneg (f:=c) (fun j=>sq_nonneg _)).mp
  intro hSum
  obtain ⟨C,hC,hW⟩:=cubicTable_log_weight_upper hN hD γ κ
  have hShift:Summable (fun j:ℕ=>c (j+1)):=(summable_nat_add_iff 1).mpr hSum
  apply hSeries
  apply Summable.of_nonneg_of_le (fun j=>by positivity [Real.log_nonneg (show (1:ℝ)≤((j+2:ℕ):ℝ) by exact_mod_cast (by omega:1≤j+2))])
    _ (hShift.mul_left (C^2))
  intro j
  let z:ℝ:=((j+2:ℕ):ℝ)
  have hz:1<z:=by dsimp [z];exact_mod_cast (by omega:1<j+2)
  have hz0:0<z:=by linarith
  have hzl:0<Real.log z:=Real.log_pos hz
  let w:=actualLogWeight 0 γ κ (cubicTableFreq N₀ D (j+2))
  have hw:0<w:=actualLogWeight_pos _ _ _ _
  have hU:w≤C*z^γ*(Real.log z)^κ:=hW (j+2) (by omega)
  have hT:w*(z^γ*(Real.log z)^κ)⁻¹≤C:=by
    rw [←div_eq_mul_inv]
    exact (div_le_iff₀ (show 0<z^γ*(Real.log z)^κ by positivity)).mpr (by convert hU using 1 <;> ring)
  have hI:(z^γ*(Real.log z)^κ)⁻¹≤C*w⁻¹:=by
    rw [←div_eq_mul_inv]
    exact (le_div_iff₀ hw).mpr (by simpa [mul_comm] using hT)
  have H:=pow_le_pow_left₀ (inv_nonneg.mpr (show 0≤z^γ*(Real.log z)^κ by positivity)) hI 2
  have hEq:(z^γ*(Real.log z)^κ)⁻¹ ^2=z^(-2*γ)*(Real.log z)^(-2*κ):=by
    rw [mul_inv,mul_pow,←Real.rpow_neg hz0.le,←Real.rpow_neg hzl.le,←Real.rpow_natCast (z^(-γ)) 2,←Real.rpow_natCast ((Real.log z)^(-κ)) 2,←Real.rpow_mul hz0.le,←Real.rpow_mul hzl.le]
    congr 2 <;> ring
  rw [hEq,mul_pow] at H
  exact H

end
end R532
