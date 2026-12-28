module
public import R572.ActualUpperFinite
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R572
open Set Finset Filter Topology
open scoped BigOperators Classical

theorem gapWitness_cube_bound {n d:ℕ} (hn:2 ≤ n) (hg:gapWitness n d) :
    (d:ℝ)^3 ≤ (64:ℝ)*n := by
  obtain ⟨f,hf,hAll,hgap⟩:=hg
  have hdn:=gap_lt_dim hn hf hAll hgap
  by_cases hd:d < 5
  · have hD : (d:ℝ) ≤ 4 := by exact_mod_cast (show d ≤ 4 by omega)
    have hN : (2:ℝ) ≤ n := by exact_mod_cast hn
    nlinarith [pow_le_pow_left₀ (show 0 ≤ (d:ℝ) by positivity) hD 3]
  · obtain ⟨N,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (show n≠0 by omega)
    let m:ℕ:=(d-1)/2
    have hm:2 ≤ m := by unfold m;omega
    have hmN:m ≤ N := by unfold m;omega
    have hmD:d ≤ 3*m := by unfold m;omega
    have hN2:N ≤ 2*(N-m+1) := by unfold m;omega
    have hD:=actual_gap_finite_upper (n:=N) (d:=d) (by omega) (by omega) ⟨f,hf,hAll,hgap⟩ 1 (by omega) (by omega)
    norm_num only [Nat.cast_one] at hD
    change (d:ℝ)*(1-1/(m:ℝ))  ≤  (N:ℝ)*2/(2*Real.sqrt (((m-1+1:ℕ):ℝ)*((N-m+1:ℕ):ℝ))) at hD
    rw [show m-1+1=m by omega] at hD
    let Z:ℝ:=Real.sqrt ((m:ℝ)*((N-m+1:ℕ):ℝ))
    have hZ:0 < Z := Real.sqrt_pos.mpr (mul_pos (by exact_mod_cast (show 0 < m by omega)) (by positivity))
    have h1 : (1/2:ℝ) ≤ 1-1/(m:ℝ) := by
      have hh : (2:ℝ) ≤ m := by exact_mod_cast hm
      have hmpos : 0 < (m:ℝ) := by positivity
      have hu : 1/(m:ℝ) ≤ 1/2 := (div_le_iff₀ hmpos).mpr (by linarith)
      linarith
    have h2 : (d:ℝ)/2 ≤ (N:ℝ)/Z := by
      calc (d:ℝ)/2=(d:ℝ)*(1/2) := by ring
        _ ≤ (d:ℝ)*(1-1/(m:ℝ)) := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ ≤ _ := by convert hD using 1;unfold Z;ring
    have h3 : (d:ℝ)*Z ≤ 2*N := by
      have hh: (d:ℝ)/2*Z ≤ N := (le_div_iff₀ hZ).mp h2
      linarith
    have h4 : (d:ℝ)^2*((m:ℝ)*((N-m+1:ℕ):ℝ)) ≤ (2*(N:ℝ))^2 := by
      have hsq := pow_le_pow_left₀ (show 0 ≤ (d:ℝ)*Z by positivity) h3 2
      rw [mul_pow] at hsq
      unfold Z at hsq
      rwa [Real.sq_sqrt (by positivity)] at hsq
    have hA : (d:ℝ) ≤ 3*(m:ℝ) := by exact_mod_cast hmD
    have hB : (N:ℝ) ≤ 2*((N-m+1:ℕ):ℝ) := by exact_mod_cast hN2
    have hC : (d:ℝ)*(N:ℝ)  ≤  6*((m:ℝ)*((N-m+1:ℕ):ℝ)) := by
      calc _ ≤ (3*(m:ℝ))*(2*((N-m+1:ℕ):ℝ)) := mul_le_mul hA hB (by positivity) (by positivity)
        _=_ := by ring
    have hDN : (d:ℝ)^3*(N:ℝ) ≤ 24*(N:ℝ)^2 := by
      have hh:=mul_le_mul_of_nonneg_left hC (sq_nonneg (d:ℝ))
      nlinarith only [hh,h4]
    have hNpos : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
    have hCube : (d:ℝ)^3 ≤ 24*N := by
      apply le_of_mul_le_mul_right _ hNpos
      linarith
    push_cast
    nlinarith

theorem actual_gapLength_cube_bound {n:ℕ} (hn:2 ≤ n) : ((gapLength n:ℝ))^3 ≤ 64*(n:ℝ) :=
  gapWitness_cube_bound hn (actual_gapLength_greatest hn).1

theorem actual_gapLength_coarse :
    ∀ n:ℕ,2 ≤ n→(gapLength n:ℝ)  ≤  4*(n:ℝ)^(1/3:ℝ) := by
  intro n hn
  have h := actual_gapLength_cube_bound hn
  have hR:0 ≤ (n:ℝ) := by positivity
  have hP : ((n:ℝ)^(1/3:ℝ))^3=n := by
    rw [←Real.rpow_mul_natCast hR]
    norm_num
  have he : (4*(n:ℝ)^(1/3:ℝ))^3=64*n := by rw [mul_pow,hP];ring
  apply le_of_pow_le_pow_left₀ (n:=3) (by decide) (by positivity)
  rwa [he]

end R572
