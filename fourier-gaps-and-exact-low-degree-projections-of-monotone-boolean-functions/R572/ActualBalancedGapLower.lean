module
public import R572.ActualAffineIntegerMoments
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R572
open Set Finset Filter Topology
open scoped BigOperators Classical

theorem two_pow_ge_four_mul {m:ℕ} (hm:4 ≤ m):4*m≤2^m := by
  obtain ⟨k,rfl⟩:=Nat.exists_eq_add_of_le hm
  induction k with
  | zero=>decide
  | succ k ih =>
    rw [show 4+(k+1)=4+k+1 by omega,pow_succ]
    omega

theorem grid_parameters_for_gap (C:ℝ) (hC:1≤C) :
    ∃ c:ℝ,0<c∧∃N:ℕ,∀n≥N,∃d:ℕ,2≤d∧c*(n:ℝ)^(1/3:ℝ)≤(d:ℝ)∧
      ∃J:ℝ,0<J∧feasible C n d J∧integerMoments d (affine (1/2:ℝ) (J/n):Cube n→ℝ) := by
  let t:ℝ:=1/(10*C)
  have ht:0<t := by unfold t;positivity
  have ht1:t≤1 := by unfold t;apply (div_le_iff₀ (by positivity : 0<10*C)).mpr;linarith
  have hSmall:∀ᶠ x:ℝ in atTop,‖Real.log x‖≤(t/2)*‖x^(1/3:ℝ)‖ :=
    (isLittleO_log_rpow_atTop (by norm_num : 0<(1/3:ℝ))).bound (by positivity : 0<t/2)
  obtain ⟨R,hR⟩:=eventually_atTop.mp hSmall
  obtain ⟨N1,hN1⟩:=exists_nat_gt R
  obtain ⟨N2,hN2⟩:=exists_nat_gt ((4/t)^(3:ℕ))
  let N:=max 16 (max N1 N2)
  refine ⟨t/2,by positivity,N,?_⟩
  intro n hn
  have hN1n:(N1:ℝ)≤n:=by exact_mod_cast (((le_max_left N1 N2).trans (le_max_right 16 _)).trans hn)
  have hN2n:(N2:ℝ)≤n:=by exact_mod_cast (((le_max_right N1 N2).trans (le_max_right 16 _)).trans hn)
  have hn16:16≤n:=(le_max_left _ _).trans hn
  have hNp:0<(n:ℝ):=by positivity
  let x:ℝ:=(n:ℝ)^(1/3:ℝ)
  have hx:0<x := Real.rpow_pos_of_pos hNp _
  have hx3:x^3=n:=by unfold x;rw [←Real.rpow_mul_natCast hNp.le];norm_num
  have h4x:4≤t*x := by
    have h4: (4/t)^(3:ℕ)≤(n:ℝ):=hN2.le.trans hN2n
    have hx4:4/t≤x:=le_of_pow_le_pow_left₀ (n:=3) (by decide) hx.le (by rwa [hx3])
    have hh:4≤x*t:=(div_le_iff₀ ht).mp hx4
    linarith
  let d:=⌊t*x⌋₊
  have hD:(d:ℝ)≤t*x:=Nat.floor_le (by positivity)
  have hDf:t*x<(d:ℝ)+1:=Nat.lt_floor_add_one _
  have hDlow:(t/2)*x≤(d:ℝ):=by linarith
  have hd2:2≤d:=by exact_mod_cast (show (2:ℝ)≤d by linarith)
  have hLog:=hR (n:ℝ) (hN1.le.trans hN1n)
  change ‖Real.log (n:ℝ)‖≤(t/2)*‖x‖ at hLog
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (Real.log_nonneg (by exact_mod_cast (show 1≤n by omega))),abs_of_nonneg hx.le] at hLog
  have hLogd:Real.log n≤d:=hLog.trans hDlow
  have hD3:(d:ℝ)^3≤t^3*(n:ℝ) := by
    have H:=pow_le_pow_left₀ (show 0≤(d:ℝ) by positivity) hD 3
    rwa [mul_pow,hx3] at H
  have hD3':(d:ℝ)^3≤n := by
    have hh:=pow_le_pow_left₀ ht.le ht1 3
    norm_num at hh
    exact hD3.trans (by nlinarith [mul_nonneg (sub_nonneg.mpr hh) hNp.le])
  have hd2n:2*d≤n := by
    have hD2:(2:ℝ)≤d:=by exact_mod_cast hd2
    have H:(2:ℝ)*(d:ℝ)≤(d:ℝ)^3:=by nlinarith [mul_nonneg (sub_nonneg.mpr hD2) (sq_nonneg (d:ℝ))]
    exact_mod_cast H.trans hD3'
  have hdn:d+1≤n:=by omega
  let m:=n-d-1
  have hm:4 ≤ m:=by unfold m;omega
  have hPow:n≤2^m:=(show n≤4*m by unfold m;omega).trans (two_pow_ge_four_mul hm)
  let Δ:ℝ:=n/(2:ℝ)^m
  have hΔ:0<Δ:=by unfold Δ;positivity
  have hΔ1:Δ≤1 := by unfold Δ;apply (div_le_iff₀ (by positivity : (0:ℝ)<2^m)).mpr;simpa only [one_mul] using (show (n:ℝ)≤(2:ℝ)^m by exact_mod_cast hPow)
  let q:=⌈2*C*(d:ℝ)/Δ⌉₊
  let J:= (q:ℝ)*Δ
  have hJlo:2*C*(d:ℝ)≤J:=(div_le_iff₀ hΔ).mp (Nat.le_ceil _)
  have hq: (q:ℝ)<2*C*(d:ℝ)/Δ+1:=Nat.ceil_lt_add_one (by positivity)
  have hJhi:J≤3*C*(d:ℝ) := by
    have h:=mul_lt_mul_of_pos_right hq hΔ
    have he:(2*C*(d:ℝ)/Δ+1)*Δ=2*C*(d:ℝ)+Δ:=by field_simp
    rw [he] at h
    change J<_ at h
    nlinarith [show (2:ℝ)≤d by exact_mod_cast hd2,mul_nonneg (sub_nonneg.mpr hC) (show 0≤(d:ℝ) by positivity)]
  have hJ:0<J:=lt_of_lt_of_le (by positivity) hJlo
  have hFeas:feasible C n d J := by
    constructor
    · nlinarith [mul_nonneg (by linarith : 0≤C) (sub_nonneg.mpr hLogd)]
    · apply (le_div_iff₀ (sq_pos_of_pos hJ)).mpr
      have hJ2:=pow_le_pow_left₀ hJ.le hJhi 2
      have h1:=mul_le_mul_of_nonneg_left hJ2 (show 0≤C*(d:ℝ) by positivity)
      have h2:=mul_le_mul_of_nonneg_left hD3 (show 0≤9*C^3 by positivity)
      have h3:9*C^3*t^3*(n:ℝ)≤n := by
        unfold t
        have hE:9*C^3*(1/(10*C))^3=(9/1000:ℝ):=by field_simp <;> ring
        rw [hE]
        linarith
      nlinarith only [h1,h2,h3]
  have hInt:integerMoments d (affine (1/2:ℝ) (J/n):Cube n→ℝ) := by
    have he:J/(n:ℝ)=(q:ℝ)/(2:ℝ)^m:=by unfold J Δ;field_simp
    rw [he]
    simpa only [Int.cast_natCast,m] using affine_grid_integer hdn (q:ℤ)
  exact ⟨d,hd2,hDlow,J,hJ,hFeas,hInt⟩

theorem actual_balanced_gap_lower :
    ∃ c:ℝ,0<c∧∃N:ℕ,∀n≥N,∃d:ℕ,∃J:ℝ,∃f:BoolFunction n,
      c*(n:ℝ)^(1/3:ℝ)≤(d:ℝ)∧0<J∧Monotone f∧balanced f∧equalInfluence f J∧dependsAll f∧gap f d := by
  obtain ⟨a,C,hA,hC,N1,hReal⟩:=actual_realization_affine_card_lower
  let B:=max C 1
  obtain ⟨c,hc,N2,hGrid⟩:=grid_parameters_for_gap B (le_max_right _ _)
  refine ⟨c,hc,max 2 (max N1 N2),?_⟩
  intro n hn
  have hn2:2≤n:=(le_max_left _ _).trans hn
  have hN1:N1≤n:=((le_max_left N1 N2).trans (le_max_right 2 _)).trans hn
  have hN2:N2≤n:=((le_max_right N1 N2).trans (le_max_right 2 _)).trans hn
  obtain ⟨d,hd,hLow,J,hJ,hF,hInt⟩:=hGrid n hN2
  have hCount:=hReal n hN1 d hd J hJ (feasible_mono (by omega) (le_max_left _ _) hF) hInt
  have hPos:0<equalGapCount n d J:=by exact_mod_cast (lt_of_lt_of_le (Real.exp_pos _) hCount)
  unfold equalGapCount at hPos
  obtain ⟨f⟩:=(Nat.card_pos_iff.mp hPos).1
  have hDep:dependsAll f.val:=by
    rw [dependsAll_iff_pos]
    intro i
    rw [f.property.2.2.1]
    positivity
  exact ⟨d,J,f.val,hLow,hJ,f.property.1,f.property.2.1,f.property.2.2.1,hDep,f.property.2.2.2.2⟩

end R572
