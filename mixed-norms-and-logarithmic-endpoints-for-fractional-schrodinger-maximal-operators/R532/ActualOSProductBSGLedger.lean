module
public import R532.ActualOSProductMixedSum
@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset Metric
open scoped Classical ENNReal NNReal Topology BigOperators Pointwise
noncomputable section
set_option maxHeartbeats 5000000

theorem osBSG_masses {L M X B G:ℝ}(hL:1 ≤ L)(hM:0 < M)
    (hX:0 ≤ X)(hB:0 ≤ B)(hXu:X ≤ L*M)(hBu:B ≤ L^3*M)
    (hG:M^2 ≤ L^6*G)(hGraph:G ≤ X*B):
    M ≤ L^9*X ∧ M ≤ L^7*B ∧ (L^10)⁻¹*X*B ≤ G:=by
  have hL0:0 < L:=lt_of_lt_of_le (by norm_num) hL
  have hG0:0 ≤ G:=by
    by_contra! hn
    have H:=mul_neg_of_pos_of_neg (pow_pos hL0 6) hn
    nlinarith only [H,hG,sq_nonneg M]
  have hGB:M^2 ≤ L^6*(X*B):=hG.trans (mul_le_mul_of_nonneg_left hGraph (by positivity))
  have hXl:M ≤ L^9*X:=by
    apply le_of_mul_le_mul_right _ hM
    calc
      M*M=M^2:=by ring
      _ ≤ L^6*(X*B):=hGB
      _ ≤ L^6*(X*(L^3*M)):=by gcongr
      _=L^9*X*M:=by ring
  have hBl:M ≤ L^7*B:=by
    apply le_of_mul_le_mul_right _ hM
    calc
      M*M=M^2:=by ring
      _ ≤ L^6*(X*B):=hGB
      _ ≤ L^6*((L*M)*B):=by gcongr
      _=L^7*B*M:=by ring
  refine ⟨hXl,hBl,?_⟩
  rw [show (L^10)⁻¹*X*B=(X*B)/(L^10) by ring]
  apply (div_le_iff₀ (pow_pos hL0 _)).2
  calc
    X*B ≤ (L*M)*(L^3*M):=mul_le_mul hXu hBu hB (by positivity)
    _=L^4*M^2:=by ring
    _ ≤ L^4*(L^6*G):=mul_le_mul_of_nonneg_left hG (by positivity)
    _=G*L^10:=by ring

theorem osBSG_losses {L M X B G R x b y Z:ℝ}
    (hL:1000 ≤ L)(hM:0 < M)(hX:0 ≤ X)(hB:0 ≤ B)(hx:0 ≤ x)(hb:0 ≤ b)(hy:0 ≤ y)(hZ:0 ≤ Z)
    (hXu:X ≤ L*M)(hBu:B ≤ L^3*M)(hG:M^2 ≤ L^6*G)(hGraph:G ≤ X*B)
    (hR:0 ≤ R)(hRu:R ≤ L^5*M)
    (hxLow:((L^10)⁻¹)^2*X/4 ≤ x)(hbLow:((L^10)⁻¹)^4*B/256 ≤ b)
    (hyLow:b ≤ L^2*y)
    (hSum:Z*(((L^10)⁻¹)^10*X*B/131072) ≤ R^3):
    M ≤ L^150*x ∧ M ≤ L^150*y ∧ Z ≤ L^150*M:=by
  have hL0:0 < L:=by linarith
  have hL1:1 ≤ L:=by linarith
  obtain ⟨hXl,hBl,_⟩:=osBSG_masses hL1 hM hX hB hXu hBu hG hGraph
  have h4:4 ≤ L:=by linarith
  have h256:256 ≤ L:=by linarith
  have h131072:131072 ≤ L^2:=by nlinarith only [sq_nonneg (L-1000),hL]
  have hx':X ≤ L^21*x:=by
    rw [inv_pow,←pow_mul,show 10*2=20 by norm_num] at hxLow
    have H : X ≤ 4*L^20*x:=by
      field_simp [show L≠0 from hL0.ne'] at hxLow
      nlinarith only [hxLow]
    calc
      _ ≤ 4*L^20*x:=H
      _ ≤ L*L^20*x:=by gcongr
      _=_:=by ring
  have hb':B ≤ L^41*b:=by
    rw [inv_pow,←pow_mul,show 10*4=40 by norm_num] at hbLow
    have H:B ≤ 256*L^40*b:=by
      field_simp [show L≠0 from hL0.ne'] at hbLow
      nlinarith only [hbLow]
    calc
      _ ≤ 256*L^40*b:=H
      _ ≤ L*L^40*b:=by gcongr
      _=_:=by ring
  have hxl:M ≤ L^30*x:=by
    calc
      _ ≤ L^9*X:=hXl
      _ ≤ L^9*(L^21*x):=by gcongr
      _=_:=by ring
  have hyl:M ≤ L^50*y:=by
    calc
      _ ≤ L^7*B:=hBl
      _ ≤ L^7*(L^41*b):=by gcongr
      _ ≤ L^7*(L^41*(L^2*y)):=by gcongr
      _=_:=by ring
  have hXB:M^2 ≤ L^16*(X*B):=by
    calc
      _=M*M:=by ring
      _ ≤ (L^9*X)*(L^7*B):=mul_le_mul hXl hBl hM.le (by positivity)
      _=_:=by ring
  have hSum' : Z*X*B ≤ 131072*L^100*R^3:=by
    rw [inv_pow,←pow_mul,show 10*10=100 by norm_num] at hSum
    field_simp [show L≠0 from hL0.ne'] at hSum
    nlinarith only [hSum]
  have hZl:Z ≤ L^133*M:=by
    apply le_of_mul_le_mul_right _ (sq_pos_of_pos hM)
    calc
      Z*M^2 ≤ Z*(L^16*(X*B)):=mul_le_mul_of_nonneg_left hXB hZ
      _=L^16*(Z*X*B):=by ring
      _ ≤ L^16*(131072*L^100*R^3):=by gcongr
      _ ≤ L^16*(L^2*L^100*(L^5*M)^3):=by gcongr
      _=L^133*M*M^2:=by ring
  exact ⟨hxl.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hL1 (by norm_num)) hx),
    hyl.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hL1 (by norm_num)) hy),
    hZl.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hL1 (by norm_num)) hM.le)⟩

end
end R532
