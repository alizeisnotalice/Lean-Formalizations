module

public import Gap.Geometry.HeatTraceSummation
public import Mathlib.Analysis.SpecificLimits.Basic

/-! # The exact exponent in the dyadic charge potential summation -/

@[expose] public noncomputable section

namespace YauGap.Recovery

open Filter
open scoped Topology

private theorem rising_geometric_steps {V : Type*} [NormedAddCommGroup V] {z : ℕ → V}
    {A q : ℝ} (hA : 0 ≤ A) (hq : 1 < q) (N : ℕ)
    (h : ∀ k < N, ‖z (k+1)-z k‖ ≤ A*q^k) :
    ‖z N-z 0‖ ≤ A*q^N/(q-1) := by
  have hpos : 0 < q-1 := sub_pos.mpr hq
  have hb : ∀ k ≤ N, ‖z k-z 0‖ ≤ A*(q^k-1)/(q-1) := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      calc
        _ ≤ ‖z (k+1)-z k‖+‖z k-z 0‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ A*q^k+A*(q^k-1)/(q-1) :=
          add_le_add (h _ hk) (ih (Nat.le_trans (Nat.le_succ _) hk))
        _ = _ := by rw [pow_succ]; field_simp; ring
  refine (hb N le_rfl).trans (div_le_div_of_nonneg_right ?_ hpos.le)
  exact mul_le_mul_of_nonneg_left (sub_le_self _ (by norm_num)) hA

/-- Dyadic summation toward a strong limit with the two competing heat
scales in Proposition 9.1. The exact power is alpha minus beta. -/
theorem charge_dyadic_norm_sum {V : Type*} [NormedAddCommGroup V]
    {z : ℕ → V} {z₀ : V} (hz : Tendsto z atTop (𝓝 z₀))
    {A r α β : ℝ} (hA : 0 ≤ A) (hr : 0 < r) (hr₁ : r ≤ 1)
    (hα : 0 < α) (hβ : α < β)
    (h : ∀ k, ‖z (k+1)-z k‖ ≤
      A*(((1/2 : ℝ)^k)^α)*(r+(1/2 : ℝ)^k)^(-β)) :
    ‖z₀-z 0‖ ≤
      A*((1/2 : ℝ)^(α-β)/((1/2 : ℝ)^(α-β)-1)+(1-(1/2 : ℝ)^α)⁻¹)*r^(α-β) := by
  let u := fun k : ℕ => (1/2 : ℝ)^k
  let g := (1/2 : ℝ)^α
  let q := (1/2 : ℝ)^(α-β)
  have hβ₀ : 0 < β := hα.trans hβ
  have hg : 0 ≤ g := Real.rpow_nonneg (by norm_num) _
  have hg₁ : g < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hα
  have hq : 1 < q := by
    have hh := Real.rpow_lt_rpow_of_neg (show (0 : ℝ) < 1/2 by norm_num)
      (show (1/2 : ℝ) < 1 by norm_num) (sub_neg.mpr hβ)
    simpa only [Real.one_rpow] using hh
  have he : ∃ k, u k ≤ r :=
    (exists_pow_lt_of_lt_one hr (show (1/2 : ℝ) < 1 by norm_num)).imp fun _ hk => hk.le
  let N := Nat.find he
  have hN : u N ≤ r := Nat.find_spec he
  have hN' : r/2 ≤ u N := by
    by_cases hN0 : N = 0
    · rw [hN0]
      change r/2 ≤ (1/2 : ℝ)^0
      rw [pow_zero]
      linarith only [hr₁]
    · obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero hN0
      have hkN : k < N := by rw [hk]; exact Nat.lt_succ_self _
      have hkR : r < u k := lt_of_not_ge (Nat.find_min he hkN)
      rw [hk]
      change r/2 ≤ (1/2 : ℝ)^(k+1)
      rw [pow_succ]
      linarith only [hkR]
  have hu (k : ℕ) : 0 < u k := pow_pos (by norm_num : (0 : ℝ) < 1/2) _
  have hPow (k : ℕ) (a : ℝ) : u k ^ a = ((1/2 : ℝ)^a)^k := by
    rw [← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 1/2),mul_comm,Real.rpow_mul_natCast (by norm_num)]
  have hPrefix (k : ℕ) (hk : k < N) : ‖z (k+1)-z k‖ ≤ A*q^k := by
    refine (h k).trans ?_
    change A*(u k)^α*(r+u k)^(-β) ≤ A*q^k
    calc
      _ ≤ A*(u k)^α*(u k)^(-β) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (hu k) (by linarith only [hr]) (neg_nonpos.mpr hβ₀.le))
          (mul_nonneg hA (Real.rpow_nonneg (hu k).le _))
      _ = _ := by rw [mul_assoc,← Real.rpow_add (hu k),show α+ -β = α-β by ring,hPow k (α-β)]
  have hPrefix' := rising_geometric_steps hA hq N hPrefix
  have hTail (k : ℕ) : ‖z (N+k+1)-z (N+k)‖ ≤ (A*r^(-β)*r^α)*g^k := by
    refine (h (N+k)).trans ?_
    change A*(u (N+k))^α*(r+u (N+k))^(-β) ≤ _
    have h₁ := Real.rpow_le_rpow_of_nonpos hr (show r ≤ r+u (N+k) by linarith only [hu (N+k)])
      (neg_nonpos.mpr hβ₀.le)
    have h₂ : (u (N+k))^α ≤ r^α*g^k := by
      have heq : u (N+k) = u N*u k := by simp only [u,pow_add]
      rw [heq,Real.mul_rpow (hu N).le (hu k).le,hPow k α]
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (hu N).le hN hα.le) (pow_nonneg hg _)
    exact (mul_le_mul (mul_le_mul_of_nonneg_left h₂ hA) h₁
      (Real.rpow_nonneg (by positivity) _) (mul_nonneg hA (by positivity))).trans_eq (by ring)
  have hzN : Tendsto (fun k : ℕ => z (N+k)) atTop (𝓝 z₀) :=
    hz.comp (tendsto_atTop_mono (fun k => Nat.le_add_left k N) tendsto_id)
  have hTail' := Geometry.norm_sub_limit_of_geometric_steps hzN
    (show 0 ≤ A*r^(-β)*r^α by positivity) hg hg₁ hTail
  simp only [Nat.add_zero] at hTail'
  have hNPow : q^N ≤ q*r^(α-β) := by
    rw [← hPow]
    have h := Real.rpow_le_rpow_of_nonpos (show 0 < r/2 by positivity) hN' (sub_nonpos.mpr hβ.le)
    have heq : (r/2)^(α-β) = q*r^(α-β) := by
      rw [show r/2 = (1/2)*r by ring,Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 1/2) hr.le]
    exact h.trans_eq heq
  calc
    ‖z₀-z 0‖ ≤ ‖z N-z 0‖+‖z₀-z N‖ := by
      rw [add_comm]
      exact norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ A*q^N/(q-1)+(A*r^(-β)*r^α)/(1-g) := add_le_add hPrefix' hTail'
    _ ≤ A*(q*r^(α-β))/(q-1)+(A*r^(-β)*r^α)/(1-g) :=
      add_le_add (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hNPow hA)
        (sub_nonneg.mpr hq.le)) le_rfl
    _ = _ := by
      rw [mul_assoc A (r^(-β)),← Real.rpow_add hr,show -β+α=α-β by ring]
      unfold q g
      ring

end YauGap.Recovery
