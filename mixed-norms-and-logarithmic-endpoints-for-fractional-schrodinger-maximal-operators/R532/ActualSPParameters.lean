module
public import R532.ActualSPRankOne
@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset Metric
open scoped Classical ENNReal NNReal Topology BigOperators Pointwise
noncomputable section
set_option maxHeartbeats 5000000

structure SPParameters (σ κ:ℝ) where
  T : ℕ
  K : ℕ
  B : ℕ
  J : ℕ
  L : ℕ
  P : ℕ
  Q : ℕ
  C : ℕ
  hT : 2  ≤  T
  hK : K < T
  hP : 0 < P
  hB : 100  ≤  B
  hJ : 0 < J
  hL : 0 < L
  hBigK : 1000*J*B+6*J+3  ≤  K
  hBigT : 200*J*B  ≤  T
  hBigB : 1000*P*(L+10)  ≤  B
  hQ : 100*P  ≤  Q
  hC : Q*L+B  ≤  C
  hLoss : spBranchLoss T  ≤  2^L
  hSlope : (J:ℝ)⁻¹  ≤  κ/4
  hNC : (C:ℝ)  ≤  κ*T/4
  hDensity : (P:ℝ)*(σ*T+L+2) < ((P-1:ℕ):ℝ)*((T-K:ℕ):ℝ)

theorem spBranchLoss_poly_le_pow (P J:ℕ):
    ∀ᶠ m:ℕ in atTop, spBranchLoss (4*P*J*m^4)  ≤  2^m:=by
  have hLim : Tendsto (fun m:ℕ => ((m:ℝ)^8)/(2:ℝ)^m) atTop (𝓝 0):=
    tendsto_pow_const_div_const_pow_of_one_lt 8 (by norm_num)
  let A:ℝ:=128*(4*(P:ℝ)*J+1)^2
  have hA:0 < A:=by dsimp[A]; positivity
  have hLimit : Tendsto (fun m:ℕ=>A*((m:ℝ)^8/(2:ℝ)^m)) atTop (𝓝 0):=by simpa only [mul_zero] using hLim.const_mul A
  have hE := hLimit.eventually (gt_mem_nhds (show (0:ℝ)<1 by norm_num))
  filter_upwards [hE,eventually_ge_atTop (1:ℕ)] with m hm hm1
  have hmR:(1:ℝ)  ≤  m:=by exact_mod_cast hm1
  have hM: (1:ℝ)  ≤  (m:ℝ)^4 := one_le_pow₀ hmR
  have h0: 4*(P:ℝ)*J*(m:ℝ)^4+1  ≤  (4*(P:ℝ)*J+1)*(m:ℝ)^4:=by nlinarith only [hM]
  have hU : (spBranchLoss (4*P*J*m^4):ℝ)  ≤  A*(m:ℝ)^8 := by
    unfold spBranchLoss A
    push_cast
    calc
      _  ≤  128*((4*(P:ℝ)*J+1)*(m:ℝ)^4)^2 := by gcongr
      _ = _ := by ring
  have h1 : A*(m:ℝ)^8 < (2:ℝ)^m := by
    have H : A*((m:ℝ)^8/(2:ℝ)^m) < 1 := hm
    rw [←mul_div_assoc] at H
    exact (div_lt_iff₀ (by positivity)).1 H |>.trans_eq (one_mul _)
  exact_mod_cast hU.trans h1.le

theorem spParameters_actual {σ κ:ℝ}(hσ:σ < 1)(hκ:0 < κ):
    Nonempty (SPParameters σ κ):=by
  obtain ⟨P,hP⟩:=exists_nat_gt (8/(1-σ)+2)
  obtain ⟨J,hJ⟩:=exists_nat_gt (4/κ+1)
  have hPg:(0:ℝ) < P:=by
    have H:0 < 8/(1-σ):=by positivity
    linarith
  have hJg:(0:ℝ) < J:=by
    have H:0 < 4/κ:=by positivity
    linarith
  have hPp:0 < P:=by exact_mod_cast hPg
  have hJp:0 < J:=by exact_mod_cast hJg
  have hGap:8 < (P:ℝ)*(1-σ):=by
    have H:8/(1-σ ) < P:=by linarith
    have H':= (div_lt_iff₀ (sub_pos.mpr hσ)).1 H
    simpa [mul_comm] using H'
  have hJinv:(J:ℝ)⁻¹ ≤  κ/4:=by
    rw [←one_div]
    apply (div_le_iff₀ hJg).2
    have H:4/κ < J:=by linarith
    have H':= (div_lt_iff₀ hκ).1 H
    linarith
  let m₀ := 10000*(P+J+1)
  obtain ⟨m,hmLoss,hm0⟩:∃ m:ℕ, spBranchLoss (4*P*J*m^4 )  ≤  2^m ∧ m₀ ≤ m:=(
    (spBranchLoss_poly_le_pow P J).and (eventually_ge_atTop m₀)).exists
  have hm : 10000*(P+J+1)  ≤  m := hm0
  have hm1 : 1  ≤  m := by omega
  have hm2 : 10000  ≤  m := by omega
  have hmP : 10000*P  ≤  m := by omega
  have hmJ : 10000*J  ≤  m := by omega
  have hM2 : m  ≤  m^2 := by nlinarith only [Nat.mul_le_mul_left m hm1]
  have hM4 : m^2  ≤  m^4 := by nlinarith only [Nat.mul_le_mul_left (m^2) hM2]
  have hBig1 : 1000*J*m^2+6*J+3  ≤  J*m^4 := by
    have H1 : 1009*m^2  ≤  m^4 := by nlinarith only [Nat.mul_le_mul_left (m^2) (show 1009 ≤  m^2 by omega)]
    have H2:=Nat.mul_le_mul_left J H1
    have H3: 6*J+3  ≤  9*J*m^2 := by nlinarith only [Nat.mul_le_mul_left (9*J) (show 1 ≤  m^2 by omega),hJp]
    nlinarith only [H2,H3]
  have hBig2 : 200*J*m^2  ≤  4*P*J*m^4:=by
    have H : 200*m^2  ≤  m^4:=by nlinarith only [Nat.mul_le_mul_left (m^2) (show 200 ≤  m^2 by omega)]
    calc
      _ ≤ J*m^4 := by nlinarith only [Nat.mul_le_mul_left J H]
      _ ≤ 4*P*J*m^4 := by nlinarith only [Nat.mul_le_mul_right (J*m^4) (show 1 ≤ 4*P by omega)]
  have hBig3 : 1000*P*(m+10)  ≤  m^2:=by
    have H := Nat.mul_le_mul_right m hmP
    have H' := Nat.mul_le_mul_right (m+10) hmP
    nlinarith only [H,H',hm2]
  have hBig4 : 100*P*m+m^2  ≤  P*m^4:=by
    have H1 : 100*m  ≤  m^2:=by nlinarith only [Nat.mul_le_mul_right m (show 100 ≤ m by omega)]
    have H2 : 2*m^2  ≤  m^4:=by nlinarith only [Nat.mul_le_mul_left (m^2) (show 2 ≤ m^2 by omega)]
    have H3:=Nat.mul_le_mul_left P H1
    have H4:=Nat.mul_le_mul_left P H2
    have H5:=Nat.mul_le_mul_right (m^2) (show 1 ≤ P by omega)
    nlinarith only [H3,H4,H5]
  refine ⟨{
    T := 4*P*J*m^4
    K := J*m^4
    B := m^2
    J := J
    L := m
    P := P
    Q := 100*P
    C := P*m^4
    hT := ?_
    hK := ?_
    hP := hPp
    hB := by omega
    hJ := hJp
    hL := by omega
    hBigK := hBig1
    hBigT := hBig2
    hBigB := hBig3
    hQ := le_rfl
    hC := hBig4
    hLoss := hmLoss
    hSlope := hJinv
    hNC := ?_
    hDensity := ?_ }⟩
  · have H:1 ≤ P*J:=Nat.succ_le_of_lt (Nat.mul_pos hPp hJp)
    have H':1 ≤ m^4:=Nat.succ_le_of_lt (pow_pos (by omega:0 < m) _)
    nlinarith only [Nat.mul_le_mul_right (m^4) H,H']
  · have H:0 < J*m^4:=by positivity
    nlinarith only [Nat.mul_lt_mul_of_pos_right (show 1 < 4*P by omega) H]
  · push_cast
    have H : 1  ≤  κ*J := by
      have H' := (div_lt_iff₀ hκ).1 (show 4/κ < J by linarith)
      linarith
    have H2 := mul_le_mul_of_nonneg_right H (show 0  ≤  (P:ℝ)*(m:ℝ)^4 by positivity)
    nlinarith only [H2]
  · have hKle:J*m^4  ≤  4*P*J*m^4:=by
      have H:=Nat.mul_le_mul_right (J*m^4) (show 1 ≤ 4*P by omega)
      simpa only [one_mul,Nat.mul_assoc] using H
    push_cast [Nat.cast_sub hKle,Nat.cast_sub (show 1 ≤ P by omega)]
    have hTreal : (0:ℝ) < 4*(P:ℝ)*J*(m:ℝ)^4 := by positivity
    have hGain := mul_lt_mul_of_pos_right hGap (show (0:ℝ ) < 4*(P:ℝ)*(J:ℝ)*(m:ℝ)^4 by positivity)
    have hmR : (10000:ℝ)  ≤  m := by exact_mod_cast hm2
    have hM : (m:ℝ)+2  ≤  (m:ℝ)^4 := by
      exact_mod_cast (show m+2 ≤ m^4 by nlinarith only [Nat.mul_le_mul_left (m^2) (show 2 ≤ m^2 by omega),hm2,hM2])
    have H1 := mul_le_mul_of_nonneg_left hM hPg.le
    have HJ1:(1:ℝ) ≤ J:=by exact_mod_cast hJp
    have HPJ := mul_le_mul_of_nonneg_left HJ1 hPg.le
    have H2 := mul_le_mul_of_nonneg_right HPJ (show 0 ≤ (m:ℝ)^4 by positivity)
    have H3 : (0:ℝ) ≤ (J:ℝ)*(m:ℝ)^4 := by positivity
    nlinarith only [hGain,H1,H2,H3,hTreal]

end
end R532
