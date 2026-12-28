module
public import R572.ActualUpperCoarse
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R572
open Set Finset Filter Topology
open scoped BigOperators Classical

theorem gapWitness_eventual_linear_small (η:ℝ) (hη:0 < η) :
    ∃ n₀:ℕ,∀ n ≥ n₀,∀ d:ℕ,gapWitness n d→(d:ℝ) ≤ η*n := by
  obtain ⟨N,hN⟩:=exists_nat_gt (max 2 (64/η^3+1))
  refine ⟨N,?_⟩
  intro n hn d hw
  have hNN : (N:ℝ) ≤ n := by exact_mod_cast hn
  have hn2:2 ≤ n := by
    have h:=lt_of_le_of_lt (le_max_left 2 (64/η^3+1)) hN
    exact_mod_cast (show (2:ℝ) ≤ n by linarith)
  have hnpos : 0 < (n:ℝ) := by positivity
  have hn1 : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hLarge : 64 ≤ η^3*(n:ℝ)^2 := by
    have he : 64/η^3 ≤ (n:ℝ) := by linarith [(le_max_right 2 (64/η^3+1)).trans hN.le]
    have he' := (div_le_iff₀ (show 0 < η^3 by positivity)).mp he
    calc 64 ≤ (n:ℝ)*η^3 := he'
      _ ≤ η^3*(n:ℝ)^2 := by nlinarith [mul_nonneg (show 0 ≤ η^3 by positivity) (show 0 ≤ (n:ℝ)^2-n by nlinarith)]
  have hB := gapWitness_cube_bound hn2 hw
  apply le_of_pow_le_pow_left₀ (n:=3) (by decide) (by positivity)
  calc (d:ℝ)^3 ≤ 64*n := hB
    _ ≤ (η^3*(n:ℝ)^2)*n := mul_le_mul_of_nonneg_right hLarge hnpos.le
    _=(η*(n:ℝ))^3 := by ring

theorem sharp_parameter (K:ℝ) (hK:(1/2:ℝ) < K) :
    ∃ η:ℝ,0 < η ∧ η < 1 ∧ (1+η)^2 ≤ 2*K*(1-η)^4 := by
  have hC : Continuous (fun η:ℝ=>2*K*(1-η)^4-(1+η)^2) := by fun_prop
  have h0:0 < 2*K*(1-0)^4-(1+0)^2 := by norm_num;linarith
  have hEv : ∀ᶠ η in 𝓝 (0:ℝ),0 < 2*K*(1-η)^4-(1+η)^2 :=
    hC.continuousAt.eventually (Ioi_mem_nhds h0)
  obtain ⟨r,hr,hB⟩:=Metric.mem_nhds_iff.mp hEv
  let η:=min (r/2) (1/2)
  have hη:0 < η := lt_min (by positivity) (by norm_num)
  have hη1:η < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hηr:η<r := (min_le_left _ _).trans_lt (by linarith)
  have hηB:η∈Metric.ball (0:ℝ) r := by simp [Metric.mem_ball,Real.dist_eq,abs_of_pos hη,hηr]
  have H:=hB hηB
  change 0 < 2*K*(1-η)^4-(1+η)^2 at H
  exact ⟨η,hη,hη1,by linarith⟩

theorem finite_sharp_cube {N d m h:ℕ} {η K:ℝ} (hη:0 < η) (hη1:η < 1)
    (hK:(1+η)^2 ≤ 2*K*(1-η)^4)
    (hN:0 < N) (hd:5 ≤ d) (hdN:d ≤ N) (hm:m=(d-1)/2)
    (hh:1 ≤ h) (hhm:h ≤ m) (hηh:1 ≤ η*h) (hηm:1 ≤ η*m)
    (hηd:2*(h:ℝ) ≤ η*d) (hsmall:(m:ℝ) ≤ η*(N+1))
    (hFinite:(d:ℝ)*(1-1/(m:ℝ))  ≤  (N:ℝ)*(h+1)/
      (2*h*Real.sqrt (((m-h+1:ℕ):ℝ)*((N-m+1:ℕ):ℝ)))) :
    (d:ℝ)^3 ≤ K*(N+1) := by
  have hM:0 < m := by omega
  have hmN:m ≤ N := by omega
  have hDp:0 < (d:ℝ) := by positivity
  have hHp:0 < (h:ℝ) := by positivity
  have hMp:0 < (m:ℝ) := by positivity
  have hNp:0 < ((N:ℝ)+1) := by positivity
  have hηp:0 < 1-η := by linarith
  let A:ℝ:=(m-h+1:ℕ)
  let B:ℝ:=(N-m+1:ℕ)
  let Z:=Real.sqrt (A*B)
  have hZ:0 < Z := by unfold Z A B;positivity
  have hFloor:(d:ℝ) ≤ 2*(m:ℝ)+2 := by exact_mod_cast (show d ≤ 2*m+2 by omega)
  have hA : (1-η)*(d:ℝ)/2 ≤ A := by
    unfold A
    rw [Nat.cast_add,Nat.cast_sub hhm]
    push_cast
    nlinarith only [hFloor,hηd]
  have hB : (1-η)*((N:ℝ)+1) ≤ B := by
    unfold B
    rw [Nat.cast_add,Nat.cast_sub hmN]
    push_cast
    nlinarith only [hsmall]
  have h1 : (1-η) ≤ 1-1/(m:ℝ) := by
    have h := (div_le_iff₀ hMp).mpr hηm
    linarith
  have h2 : (h:ℝ)+1 ≤ (1+η)*(h:ℝ) := by linarith [hηh]
  have hD:0 < 2*(h:ℝ)*Z := by positivity
  have hF : (d:ℝ)*(1-1/(m:ℝ))*(2*h*Z) ≤ (N:ℝ)*(h+1) :=
    (le_div_iff₀ hD).mp hFinite
  have hF' : (2*(d:ℝ)*(1-η)*Z)*(h:ℝ) ≤ (((N:ℝ)+1)*(1+η))*(h:ℝ) := by
    calc _=(d:ℝ)*(1-η)*(2*h*Z) := by ring
      _ ≤ (d:ℝ)*(1-1/(m:ℝ))*(2*h*Z) := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hDp.le) hD.le
      _ ≤ (N:ℝ)*(h+1) := hF
      _ ≤ ((N:ℝ)+1)*((1+η)*h) := mul_le_mul (by linarith) h2 (by positivity) (by positivity)
      _=_ := by ring
  have hF'' := le_of_mul_le_mul_right hF' hHp
  have hSq := pow_le_pow_left₀ (show 0 ≤ 2*(d:ℝ)*(1-η)*Z by positivity) hF'' 2
  have hz2:Z^2=A*B := Real.sq_sqrt (by unfold A B;positivity)
  have hS : 4*(d:ℝ)^2*(1-η)^2*(A*B) ≤ ((N:ℝ)+1)^2*(1+η)^2 := by
    simp_rw [mul_pow,hz2] at hSq
    nlinarith only [hSq]
  have hAB : ((1-η)*(d:ℝ)/2)*((1-η)*((N:ℝ)+1)) ≤ A*B :=
    mul_le_mul hA hB (by positivity) (by unfold A;positivity)
  have hMul:=mul_le_mul_of_nonneg_left hAB (show 0 ≤ 4*(d:ℝ)^2*(1-η)^2 by positivity)
  have hC : (2*(1-η)^4*(d:ℝ)^3)*((N:ℝ)+1) ≤ 
      ((((N:ℝ)+1)*(1+η)^2))*((N:ℝ)+1) := by
    nlinarith only [hMul,hS]
  have hC' := le_of_mul_le_mul_right hC hNp
  have hK' := mul_le_mul_of_nonneg_left hK hNp.le
  apply le_of_mul_le_mul_left (a:=2*(1-η)^4) _ (by positivity)
  nlinarith only [hC',hK']

theorem actual_gap_cube_sharp (K:ℝ) (hK:(1/2:ℝ) < K) :
    ∃ n₀:ℕ,∀ n ≥ n₀,((gapLength n:ℝ))^3 ≤ K*n := by
  obtain ⟨η,hη,hη1,hparam⟩:=sharp_parameter K hK
  obtain ⟨h,hh⟩:=exists_nat_gt (1/η+1)
  have hpos:1 ≤ h := by
    have h':(1:ℝ) ≤ h := by linarith [show 0 ≤ 1/η by positivity]
    exact_mod_cast h'
  have hhEta:1 ≤ η*(h:ℝ) := by
    have h':1/η ≤ (h:ℝ) := by linarith
    have h'' := (div_le_iff₀ hη).mp h'
    simpa [mul_comm] using h''
  obtain ⟨D,hD⟩:=exists_nat_gt (max (5:ℝ) (max (2*(h:ℝ)+2) (2*(h:ℝ)/η+2)))
  have hD5 : 5 ≤ D := by exact_mod_cast (show (5:ℝ) ≤ D from (le_max_left _ _).trans hD.le)
  obtain ⟨n₁,hn₁⟩:=gapWitness_eventual_linear_small η hη
  obtain ⟨n₂,hn₂⟩:=exists_nat_gt (max 2 ((D:ℝ)^3/K))
  refine ⟨max n₁ n₂,?_⟩
  intro n hn
  have hn1:n₁ ≤ n := (le_max_left _ _).trans hn
  have hn2:n₂ ≤ n := (le_max_right _ _).trans hn
  have hn2R:(n₂:ℝ) ≤ n := by exact_mod_cast hn2
  have hnBig:2 ≤ n := by exact_mod_cast (show (2:ℝ) ≤ n from ((le_max_left _ _).trans hn₂.le).trans hn2R)
  let d:=gapLength n
  have hw:gapWitness n d := (actual_gapLength_greatest hnBig).1
  by_cases hDsmall:d ≤ D
  · have h1 := pow_le_pow_left₀ (show 0 ≤ (d:ℝ) by positivity) (by exact_mod_cast hDsmall : (d:ℝ) ≤ D) 3
    have h2:(D:ℝ)^3/K ≤ n := ((le_max_right _ _).trans hn₂.le).trans hn2R
    have h3 := (div_le_iff₀ (by linarith : 0 < K)).mp h2
    change (d:ℝ)^3 ≤ K*n
    linarith
  · obtain ⟨N,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (show n≠0 by omega)
    have hd5:5 ≤ d := by omega
    have hdN : d ≤ N := by
      obtain ⟨f,hf,hA,hg⟩:=hw
      have h:=gap_lt_dim hnBig hf hA hg;omega
    let m:ℕ:=(d-1)/2
    have hhM:h ≤ m := by
      have h1: (2*(h:ℝ)+2) ≤ D := ((le_max_left _ _).trans (le_max_right _ _)).trans hD.le
      have h2 : 2*h+2 ≤ D := by exact_mod_cast h1
      unfold m;omega
    have hηm:1 ≤ η*(m:ℝ) := hhEta.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hhM) hη.le)
    have hηd:2*(h:ℝ) ≤ η*(d:ℝ) := by
      have h1:2*(h:ℝ)/η ≤ D := by
        have h2:=((le_max_right (2*(h:ℝ)+2) (2*(h:ℝ)/η+2)).trans (le_max_right _ _)).trans hD.le
        linarith
      have h2:2*(h:ℝ)/η ≤ d := h1.trans (by exact_mod_cast (show D ≤ d by omega))
      have h3:2*(h:ℝ) ≤ (d:ℝ)*η := (div_le_iff₀ hη).mp h2
      linarith
    have hsmall: (m:ℝ) ≤ η*((N:ℝ)+1) := by
      have h1:=hn₁ (N+1) hn1 d hw
      have h2 : (m:ℝ) ≤ d := by exact_mod_cast (show m ≤ d by unfold m;omega)
      exact h2.trans (by simpa only [Nat.cast_succ] using h1)
    have hFinite:=actual_gap_finite_upper (by omega : 0 < N) hd5 hw h hpos hhM
    have hBound:=finite_sharp_cube hη hη1 hparam (by omega : 0 < N) hd5 hdN rfl hpos hhM hhEta hηm hηd hsmall hFinite
    simpa only [Nat.cast_succ] using hBound

theorem actual_gapLength_sharp :
    ∀ ε:ℝ,0 < ε→∃ n₀:ℕ,∀ n ≥ n₀,
      (gapLength n:ℝ)*(n:ℝ)^(-(1/3:ℝ)) ≤ (2:ℝ)^(-(1/3:ℝ))+ε := by
  intro ε hε
  let c:ℝ:=(2:ℝ)^(-(1/3:ℝ))
  have hc:0 < c := by unfold c;positivity
  have hc3:c^3=1/2 := by
    unfold c
    rw [←Real.rpow_mul_natCast (by norm_num : 0  ≤  (2:ℝ))]
    norm_num [Real.rpow_neg_one]
  have hK:(1/2:ℝ) < (c+ε)^3 := by
    rw [←hc3]
    exact pow_lt_pow_left₀ (by linarith) hc.le (by decide : (3:ℕ)≠0)
  obtain ⟨n₀,hn₀⟩:=actual_gap_cube_sharp ((c+ε)^3) hK
  refine ⟨max n₀ 2,?_⟩
  intro n hn
  have hN : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n from by have :=(le_max_right n₀ 2).trans hn;omega)
  have hB := hn₀ n ((le_max_left _ _).trans hn)
  have hR : ((n:ℝ)^(-(1/3:ℝ)))^3=(n:ℝ)⁻¹ := by
    rw [←Real.rpow_mul_natCast hN.le]
    norm_num [Real.rpow_neg_one]
  apply le_of_pow_le_pow_left₀ (n:=3) (by decide) (by positivity)
  rw [mul_pow,hR]
  calc _ ≤ ((c+ε)^3*(n:ℝ))*(n:ℝ)⁻¹:=mul_le_mul_of_nonneg_right hB (by positivity)
    _=_ := by field_simp; rfl
end R572
