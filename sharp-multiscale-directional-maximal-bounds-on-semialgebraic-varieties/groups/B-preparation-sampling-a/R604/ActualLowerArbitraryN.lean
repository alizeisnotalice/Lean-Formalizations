module
public import R604.ActualLowerRates

@[expose] public section
namespace R604
open Set MeasureTheory
open scoped ENNReal
noncomputable section

theorem exists_grid_below_card {N k:ℕ} (hN:0<N) (hk:0<k):
    ∃m:ℕ,0<m ∧ m^k≤N ∧ N≤2^k*m^k := by
  have hq:∃q:ℕ,N<q^k:=by
    refine ⟨N+1,?_⟩
    have hh:N+1≤(N+1)^k:=by
      calc N+1=(N+1)^1 := by simp
      _≤(N+1)^k:=Nat.pow_le_pow_right (by omega) hk
    omega
  let q:=Nat.find hq
  have hqN:N<q^k:=Nat.find_spec hq
  have hq2:2≤q:=by
    by_contra! H
    interval_cases q <;> simp [Nat.ne_of_gt hk] at hqN <;> omega
  refine ⟨q-1,by omega,?_,?_⟩
  · by_contra! HH
    have h:=Nat.find_min hq (show q-1<q by omega)
    exact h HH
  · have H:q≤2*(q-1):=by omega
    have H':q^k≤(2*(q-1))^k:=Nat.pow_le_pow_left H k
    rw [mul_pow] at H'
    omega

theorem worstSubsetNorm_mono {n:ℕ} {α:Type*} (Z:Set α) {N M:ℕ}
    (h:N≤M) (build:Finset α→MaxOperator n) (p:ℝ≥0∞):
    worstSubsetNorm Z N build p≤worstSubsetNorm Z M build p:=by
  unfold worstSubsetNorm
  exact iSup_le (fun E=>iSup_le (fun hE=>iSup_le (fun hc=>
    le_iSup_of_le E (le_iSup_of_le hE (le_iSup_of_le (hc.trans h) le_rfl)))))

theorem worstSubsetWeakOne_mono {n:ℕ} {α:Type*} (Z:Set α) {N M:ℕ}
    (h:N≤M) (build:Finset α→MaxOperator n):
    worstSubsetWeakOne Z N build≤worstSubsetWeakOne Z M build:=by
  unfold worstSubsetWeakOne
  exact iSup_le (fun E=>iSup_le (fun hE=>iSup_le (fun hc=>
    le_iSup_of_le E (le_iSup_of_le hE (le_iSup_of_le (hc.trans h) le_rfl)))))

theorem actual_projective_card_rates (n k N:ℕ) (hN:0<N) (hk:0<k) (Z:Set (Ambient (n+1)))
    (hRep:∀v∈Z,IsProjectiveRep v) (hDim:hasCoordinateInterior Z k)
    {p:ℝ} (hp:0<p) (hpK:p≤(k:ℝ)+1):
    let e:=((k:ℝ)+1)/p-1
    let c:=lowerDimensionConstant (n+1) k p / (2:ℝ)^e
    let cw:=lowerDimensionConstant (n+1) k 1 / (2:ℝ)^k
    ENNReal.ofReal (c*(N:ℝ)^(e/k))≤worstSubsetNorm Z N lineMaximal (ENNReal.ofReal p) ∧
    ENNReal.ofReal (c*(N:ℝ)^(e/k))≤worstSubsetNorm Z N lineHilbertMaximal (ENNReal.ofReal p) ∧
    ENNReal.ofReal (cw*(N:ℝ))≤worstSubsetWeakOne Z N lineMaximal ∧
    ENNReal.ofReal (cw*(N:ℝ))≤worstSubsetWeakOne Z N lineHilbertMaximal :=by
  intro e c cw
  obtain ⟨m,hm,hmN,hNm⟩:=exists_grid_below_card hN hk
  have hkR:0<(k:ℝ):=by exact_mod_cast hk
  have hmR:0<(m:ℝ):=by exact_mod_cast hm
  have he:0≤e:=by
    dsimp [e]
    have H:1≤((k:ℝ)+1)/p:=(le_div_iff₀ hp).mpr (by simpa using hpK)
    linarith
  have hE:0≤e/(k:ℝ):=div_nonneg he hkR.le
  have hNN:(N:ℝ)≤(2:ℝ)^k*(m:ℝ)^k:=by exact_mod_cast hNm
  have hPow:(N:ℝ)^(e/(k:ℝ))≤(2:ℝ)^e*(m:ℝ)^e:=by
    have H:=Real.rpow_le_rpow (by positivity:(0:ℝ)≤N) hNN hE
    rw [Real.mul_rpow (by positivity) (by positivity),←Real.rpow_natCast_mul (by norm_num:(0:ℝ)≤2),
      ←Real.rpow_natCast_mul hmR.le] at H
    rw [show (k:ℝ)*(e/(k:ℝ))=e by field_simp] at H
    exact H
  have hc:0≤c:=by
    dsimp [c]
    exact div_nonneg (lowerDimensionConstant_pos (Nat.succ_pos n) hp).le (by positivity)
  have hcw:0≤cw:=by
    dsimp [cw]
    exact div_nonneg (lowerDimensionConstant_pos (Nat.succ_pos n) zero_lt_one).le (by positivity)
  have h1: c*(N:ℝ)^(e/k)≤lowerDimensionConstant (n+1) k p*(m:ℝ)^e:=by
    refine (mul_le_mul_of_nonneg_left hPow hc).trans_eq ?_
    dsimp [c]
    field_simp
  have h2:cw*(N:ℝ)≤lowerDimensionConstant (n+1) k 1*(m:ℝ)^k:=by
    refine (mul_le_mul_of_nonneg_left hNN hcw).trans_eq ?_
    dsimp [cw]
    field_simp
  have H:=actual_projective_grid_rate n k m hm Z hRep hDim hp
  exact ⟨(ENNReal.ofReal_le_ofReal h1).trans (H.1.trans (worstSubsetNorm_mono Z hmN _ _)),
    (ENNReal.ofReal_le_ofReal h1).trans (H.2.1.trans (worstSubsetNorm_mono Z hmN _ _)),
    (ENNReal.ofReal_le_ofReal h2).trans (H.2.2.1.trans (worstSubsetWeakOne_mono Z hmN _)),
    (ENNReal.ofReal_le_ofReal h2).trans (H.2.2.2.trans (worstSubsetWeakOne_mono Z hmN _))⟩

end
end R604
