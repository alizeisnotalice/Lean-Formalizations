module
public import R532.ActualOSProductRankOneBridge
@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset Metric
open scoped Classical ENNReal NNReal Topology BigOperators Pointwise
noncomputable section
set_option maxHeartbeats 7000000

theorem osProduct_scale_scalar {Y L M T R:ℝ}
    (hY:1000 ≤ Y)(hL:Y^25 ≤ L)(hM:0 < M)(hTL:M^2/(5*Y^2) ≤ T)(hTU:T ≤ M^2*Y)
    (hR:R ≤ M*Y):
    let d:ℝ:=(Y^4)⁻¹
    0 < d∧d ≤ 1∧d*T ≤ M^2/(5*Y^2)∧
      M^2 ≤ L*(d^5/64*T)∧1 ≤ L^2*(d^6/64)∧
      49*Y*R ≤ L*M∧7*R ≤ L*M∧Y*(Y^30)⁻¹ ≤ d^6/256:=by
  let d:ℝ:=(Y^4)⁻¹
  have hY0:0 < Y:=by linarith
  have hY1:1 ≤ Y:=by linarith
  have hL0:0 < L:=(pow_pos hY0 _).trans_le hL
  have hP(k:ℕ)(hk:k ≤ 25):Y^k ≤ L:=(pow_le_pow_right₀ hY1 hk).trans hL
  have hd:0 < d:=by dsimp[d];positivity
  have hd1:d ≤ 1:=by dsimp[d];rw [←one_div];exact (div_le_iff₀ (by positivity)).2 (by simpa using one_le_pow₀ hY1 (n:=4))
  have hLd : d*(M^2*Y) ≤ M^2/(5*Y^2):=by
    dsimp[d]
    rw [inv_mul_eq_div]
    apply (div_le_div_iff₀ (pow_pos hY0 _) (by positivity)).2
    have H:5*Y^3 ≤ Y^4:=by
      have H':=mul_le_mul_of_nonneg_right (show (5:ℝ) ≤ Y by linarith) (show 0 ≤ Y^3 by positivity)
      nlinarith only [H']
    have H2:=mul_le_mul_of_nonneg_left H (sq_nonneg M)
    nlinarith only [H2]
  have hMass:M^2 ≤ L*(d^5/64*T):=by
    have HL:320*Y^22 ≤ L:=by
      calc
        _ ≤ Y*Y^22:=mul_le_mul_of_nonneg_right (by linarith only [hY]) (by positivity)
        _=Y^23:=by ring
        _ ≤ L:=hP 23 (by norm_num)
    have H:M^2 ≤ L*(d^5/64*(M^2/(5*Y^2))):=by
      dsimp[d]
      rw [inv_pow,←pow_mul,show 4*5=20 by norm_num]
      field_simp [show Y≠0 from hY0.ne']
      nlinarith only [HL]
    exact H.trans (by gcongr)
  have hDir:1 ≤ L^2*(d^6/64):=by
    have H64:64*Y^24 ≤ L:=by
      calc
        _ ≤ Y*Y^24:=mul_le_mul_of_nonneg_right (by linarith only [hY]) (by positivity)
        _=Y^25:=by ring
        _ ≤ L:=hL
    have HL1:1 ≤ L:=(one_le_pow₀ hY1).trans hL
    have H:L ≤ L^2:=by nlinarith only [mul_le_mul_of_nonneg_left HL1 hL0.le]
    dsimp[d]
    rw [inv_pow,←pow_mul,show 4*6=24 by norm_num]
    field_simp [show Y≠0 from hY0.ne']
    nlinarith only [H64,H]
  have hRu:49*Y*R ≤ L*M:=by
    calc
      _ ≤ 49*Y*(M*Y):=mul_le_mul_of_nonneg_left hR (by positivity)
      _=(49*Y^2)*M:=by ring
      _ ≤ Y^3*M:=by
        apply mul_le_mul_of_nonneg_right _ hM.le
        have H:=mul_le_mul_of_nonneg_right (show (49:ℝ) ≤ Y by linarith) (sq_nonneg Y)
        nlinarith only [H]
      _ ≤ _:=mul_le_mul_of_nonneg_right (hP 3 (by norm_num)) hM.le
  have hRu':7*R ≤ L*M:=by
    calc
      _ ≤ 7*(M*Y):=mul_le_mul_of_nonneg_left hR (by norm_num)
      _=(7*Y)*M:=by ring
      _ ≤ Y^2*M:=by
        apply mul_le_mul_of_nonneg_right _ hM.le
        have H:=mul_le_mul_of_nonneg_right (show (7:ℝ) ≤ Y by linarith) hY0.le
        linarith
      _ ≤ _:=mul_le_mul_of_nonneg_right (hP 2 (by norm_num)) hM.le
  have hBad:Y*(Y^30)⁻¹ ≤ d^6/256:=by
    dsimp[d]
    rw [inv_pow,←pow_mul,show 4*6=24 by norm_num]
    field_simp [show Y≠0 from hY0.ne']
    have H:256 ≤ Y^5:=by
      have H0:Y ≤ Y^5:=(pow_one Y).symm.le.trans (pow_le_pow_right₀ hY1 (show (1:ℕ)≤5 by norm_num))
      linarith
    have H':=mul_le_mul_of_nonneg_right H (show 0 ≤ Y^25 by positivity)
    nlinarith only [H]
  exact ⟨hd,hd1,(mul_le_mul_of_nonneg_left hTU hd.le).trans hLd,hMass,hDir,hRu,hRu',hBad⟩

end
end R532
