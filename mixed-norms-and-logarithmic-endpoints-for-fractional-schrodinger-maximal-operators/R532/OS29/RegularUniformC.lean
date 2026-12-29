module
public import R532.OS29.BranchMidpoint
public import R532.ActualOS29RegularReceiver

@[expose] public section
namespace R532.OS29
open Set Filter Finset
open scoped Classical Topology BigOperators
noncomputable section
set_option maxHeartbeats 4000000
theorem actual_OS29_A1_failure_uniform_C {s t:ℝ}(hs:0 < s)(hs1:s < 1)(hst:s < t)(ht2:t ≤ 2):
    ∃η:ℝ,0 < η ∧ η ≤ 1 ∧ ∀C:ℝ,1 ≤ C→∃N:ℕ,∀n ≥ N,IsEmpty (A1Input n s t ((delta n)^(-η)) C):=by
  obtain ⟨ε,hε,N₁,hA7⟩:=R532.osProduct_original_A7 hs hs1 (show 0 < t-s by linarith)
  let η:=min (ε/220) (1/2)
  have hη:0 < η:=lt_min (by positivity) (by norm_num)
  have hη1:η ≤ 1:=(min_le_right _ _).trans (by norm_num)
  have hεη:110*η ≤ ε:=by have h:=min_le_left (ε/220) (1/2); linarith
  refine ⟨η,hη,hη1,?_⟩
  intro C hC
  obtain ⟨N₂,hN₂⟩:=actual_A1_nat_reduction hs hs1 hst ht2 hC hη hη1 hεη
  refine ⟨max N₁ N₂,?_⟩
  intro n hn
  refine ⟨fun D=>?_⟩
  obtain ⟨P,hP⟩:=hN₂ n ((le_max_right _ _).trans hn) D
  have hh:=hA7 n ((le_max_left _ _).trans hn) (natProduct_to_OS P)
  rw [natProduct_to_OS_tubes,←delta_eq_spPowDelta] at hh
  exact (not_lt_of_ge hP) hh


theorem actual_regular_ratio_with_A1_loss {s t C η:ℝ}(hs:0 < s)(hs1:s < 1)(hst:s < t)(ht2:t ≤ 2)
    (hC:1 ≤ C)(hη:0 < η)(hη1:η ≤ 1)(N:ℕ)(hN:∀n ≥ N,IsEmpty (A1Input n s t ((delta n)^(-η)) C)):
    let a:=η*((t-s)/4)/100
    0 < a∧a ≤ 1∧∃N:ℕ,∀n ≥ N,∀M:ℕ,0 < M→
      ∀D:NiceConfig (n+n) s ((delta n)^(-a)) C M,
      pointNC (delta (n+n)) t ((delta n)^(-a)) D.P→
      ((D.P.image (coarseLabel n)).card:ℝ) ≤ (delta n)^(-a)*(delta n)^(-t)→
      (delta n)^(-a)*(delta (n+n))^(-s) < (D.U.card:ℝ)/M:=by
  let γ:=(t-s)/4
  have hγ:0 < γ:=by dsimp [γ]; linarith
  have hγ1:γ ≤ 1:=by dsimp [γ]; linarith
  let a:=η*γ/100
  have ha:0 < a:=by dsimp [a]; positivity
  have ha1:a ≤ 1:=by dsimp [a]; nlinarith
  let B:=64+12+8*(C+4)+3*(2*(C+4)+1)+(2*(C+4)+1)*(16*(C+4)+1)
  have hB:0 ≤ B:=by dsimp [B]; positivity
  obtain ⟨N',hN'⟩:=dyadic_poly_eventual ha B hB 1
  refine ⟨ha,ha1,max N N',?_⟩
  intro n hn M hM D hP hCover
  by_contra h
  let K:=(delta n)^(-a)
  have hd:=delta_pos n
  have hK1:1 ≤ K:=Real.one_le_rpow_of_pos_of_le_one_of_nonpos hd (delta_le_one n) (by linarith)
  have hBound:=hN' n ((le_max_right _ _).trans hn)
  change B*((n:ℝ)+3)^1 ≤ K at hBound
  rw [pow_one] at hBound
  have hn0:0 ≤ (n:ℝ):=by positivity
  have hB64:64 ≤ B:=by dsimp [B]; nlinarith [sq_nonneg C]
  have hBK:B ≤ K:=by nlinarith
  have hK64:64 ≤ K:=hB64.trans hBK
  have hKn:(12*n+1:ℝ) ≤ K:=by
    have h: (12:ℝ)*((n:ℝ)+3) ≤ B*((n:ℝ)+3):=mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith
  have hKC:8*(C+4) ≤ K:=by dsimp [B] at hBK; nlinarith [sq_nonneg C]
  have hKabs:3*(2*(C+4)+1) ≤ K:=by dsimp [B] at hBK; nlinarith [sq_nonneg C]
  have hKabs2:(2*(C+4)+1)*(16*(C+4)+1) ≤ K^2:=by
    have hh:(2*(C+4)+1)*(16*(C+4)+1) ≤ K:=by dsimp [B] at hBK; linarith
    exact hh.trans (by nlinarith)
  have hKbase:K ≤ (2:ℝ)^n:=delta_inv_pow_le_base n ha1
  have hl:K^(100/γ) ≤ (delta n)^(-η):=by
    dsimp [K,a]
    rw [←Real.rpow_mul hd.le]
    have he:-(η*γ/100)*(100/γ) = -η:=by field_simp [hγ.ne']
    rw [he]
  obtain ⟨E⟩:=actual_regular_ratio_failure hs hs1 hst ht2 hK64 hKn hKbase hC hKC hKabs hKabs2 hl hM D hP hCover (le_of_not_gt h)
  exact (hN n ((le_max_left _ _).trans hn)).false E

theorem actual_regular_ratio_uniform_C {s t:ℝ}(hs:0 < s)(hs1:s < 1)(hst:s < t)(ht2:t ≤ 2):
    ∃a:ℝ,0 < a∧a ≤ 1∧∀C:ℝ,1 ≤ C→∃N:ℕ,∀n ≥ N,∀M:ℕ,0 < M→
      ∀D:NiceConfig (n+n) s ((delta n)^(-a)) C M,
      pointNC (delta (n+n)) t ((delta n)^(-a)) D.P→
      ((D.P.image (coarseLabel n)).card:ℝ) ≤ (delta n)^(-a)*(delta n)^(-t)→
      (delta n)^(-a)*(delta (n+n))^(-s) < (D.U.card:ℝ)/M:=by
  obtain ⟨η,hη,hη1,hηC⟩:=actual_OS29_A1_failure_uniform_C hs hs1 hst ht2
  let a:=η*((t-s)/4)/100
  obtain ⟨N,hN⟩:=hηC 1 le_rfl
  have hh:=actual_regular_ratio_with_A1_loss hs hs1 hst ht2 (by norm_num : (1:ℝ) ≤ 1) hη hη1 N hN
  refine ⟨a,hh.1,hh.2.1,?_⟩
  intro C hC
  obtain ⟨N,hN⟩:=hηC C hC
  exact (actual_regular_ratio_with_A1_loss hs hs1 hst ht2 hC hη hη1 N hN).2.2

end
end R532.OS29
