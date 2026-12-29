module
public import R532.ActualOSProductCommonBSG
@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset Metric
open scoped Classical ENNReal NNReal Topology BigOperators Pointwise
noncomputable section
set_option maxHeartbeats 5000000

/-- Generic explicit loss bookkeeper for actual metric triangle
estimates; all operands are nonnegative and the middle mass is
strictly positive by its lower bound. -/
theorem osProduct_ratio_budget {K M X A B C:ℝ}(hK:2 ≤ K)(hM:0 < M)
    (hX:0 ≤ X)(hA:0 ≤ A)(hB:0 ≤ B)(hC:0 ≤ C)
    (a b c:ℕ)(hAl:M ≤ K^a*A)(hBu:B ≤ K^b*M)(hCu:C ≤ K^c*M)
    (hTri:X*A ≤ 8*B*C):X ≤ K^(a+b+c+3)*M:=by
  have hK0:0 < K:=by linarith
  have h8:8 ≤ K^3:=by have H:=pow_le_pow_left₀ (by norm_num:0 ≤ (2:ℝ)) hK 3;norm_num at H;exact H
  apply le_of_mul_le_mul_right _ hM
  calc
    X*M ≤ X*(K^a*A):=mul_le_mul_of_nonneg_left hAl hX
    _=K^a*(X*A):=by ring
    _ ≤ K^a*(8*B*C):=mul_le_mul_of_nonneg_left hTri (by positivity)
    _ ≤ K^a*(K^3*(K^b*M)*(K^c*M)):=by gcongr
    _=K^(a+b+c+3)*M*M:=by simp only [pow_add];ring

theorem osProduct_dil_factor {K a:ℝ}(hK:2 ≤ K)(ha:|a| ≤ K):2*|a|+3 ≤ K^3:=by
  have H4:4 ≤ K^2:=by have H:=pow_le_pow_left₀ (by norm_num:0 ≤ (2:ℝ)) hK 2;norm_num at H;exact H
  have H:=mul_le_mul_of_nonneg_right H4 (by linarith:0 ≤ K)
  nlinarith only [H,ha,hK]

theorem osProduct_dil_factor2 {K a:ℝ}(hK:2 ≤ K)(ha:|a| ≤ K^2):2*|a|+3 ≤ K^5:=by
  have H8:8 ≤ K^3:=by have H:=pow_le_pow_left₀ (by norm_num:0 ≤ (2:ℝ)) hK 3;norm_num at H;exact H
  have H:=mul_le_mul_of_nonneg_right H8 (sq_nonneg K)
  have H4:4 ≤ K^2:=by nlinarith only [mul_le_mul_of_nonneg_left hK (by linarith:0 ≤ K),hK]
  nlinarith only [H,ha,H4]

theorem spDil_neg (a:ℝ)(X:Finset ℝ):spDil (-a) X= -(spDil a X):=by
  ext z
  constructor
  · intro hz
    obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hz
    exact Finset.mem_neg.mpr ⟨a*x,Finset.mem_image_of_mem _ hx,by ring⟩
  · intro hz
    obtain ⟨x,hx,rfl⟩:=Finset.mem_neg.mp hz
    obtain ⟨y,hy,rfl⟩:=Finset.mem_image.mp hx
    exact Finset.mem_image.mpr ⟨y,hy,by ring⟩

theorem spN_negative_lower (δ:ℝ)(X:Finset ℝ):
    spN δ X ≤ 2*spN δ (-X):=by simpa only [neg_neg] using spN_neg_upper δ (-X)

theorem osProduct_dil_budget {δ K M a:ℝ}(hδ:0 < δ)(hK:2 ≤ K)(hM:0 < M)
    (X:Finset ℝ)(p:ℕ)(ha:|a| ≤ K)(hX:spN δ X ≤ K^p*M):
    spN δ (spDil a X) ≤ K^(p+3)*M:=by
  calc
    _ ≤ (2*|a|+3)*spN δ X:=spN_dil_upper hδ a X
    _ ≤ K^3*(K^p*M):=mul_le_mul (osProduct_dil_factor hK ha) hX (spN_nonneg _ _) (pow_nonneg (by linarith:0≤K) _)
    _=_:=by rw [pow_add];ring

theorem osProduct_dil_lower_budget {δ K M a:ℝ}(hδ:0 < δ)(hK:2 ≤ K)(hM:0 < M)
    (X:Finset ℝ)(p:ℕ)(ha:a≠0)(haInv:|a⁻¹| ≤ K)(hX:M ≤ K^p*spN δ X):
    M ≤ K^(p+3)*spN δ (spDil a X):=by
  have hK0:0 < K:=by linarith
  calc
    _ ≤ K^p*spN δ X:=hX
    _ ≤ K^p*((2*|a⁻¹|+3)*spN δ (spDil a X)):=mul_le_mul_of_nonneg_left (spN_dil_lower hδ ha X) (by positivity)
    _ ≤ K^p*(K^3*spN δ (spDil a X)):=by gcongr <;> first | apply osProduct_dil_factor hK haInv | apply spN_nonneg
    _=_:=by rw [pow_add];ring

theorem osProduct_difference_control {δ K M a:ℝ}(hδ:0 < δ)(hK:2 ≤ K)(hM:0 < M)
    (X Y:Finset ℝ)(ha:a≠0)(haInv:|a⁻¹| ≤ K)
    (hX:M ≤ K*spN δ X)(hY:M ≤ K*spN δ Y)(hSum:spN δ (X+ spDil a Y) ≤ K*M):
    spN δ (X-X) ≤ K^9*M∧spN δ (Y-Y) ≤ K^10*M∧spN δ (X+X) ≤ K^22*M:=by
  have hK0:0 < K:=by linarith
  let B:=spDil a Y
  have hNB:M ≤ K^4*spN δ (-B):=by
    have H:=osProduct_dil_lower_budget (a:=-a) hδ hK hM Y 1 (neg_ne_zero.mpr ha) (by simpa using haInv) (by simpa using hY)
    rw [spDil_neg] at H
    exact H
  have hNX:M ≤ K^2*spN δ (-X):=by
    calc
      _ ≤ K*spN δ X:=hX
      _ ≤ K*(2*spN δ (-X)):=mul_le_mul_of_nonneg_left (spN_negative_lower δ X) hK0.le
      _ ≤ K*(K*spN δ (-X)):=by gcongr <;> apply spN_nonneg
      _=_:=by ring
  have hXX:spN δ (X-X) ≤ K^9*M:=by
    have H:=spN_triangle_sub δ X (-B) X
    rw [sub_neg_eq_add] at H
    exact osProduct_ratio_budget hK hM (spN_nonneg _ _) (spN_nonneg _ _) (spN_nonneg _ _) (spN_nonneg _ _)
      4 1 1 hNB (by simpa using hSum) (by simpa using hSum) H
  have hBB:spN δ (B-B) ≤ K^7*M:=by
    have H:=spN_triangle_sub δ B (-X) B
    rw [sub_neg_eq_add,add_comm B X] at H
    exact osProduct_ratio_budget hK hM (spN_nonneg _ _) (spN_nonneg _ _) (spN_nonneg _ _) (spN_nonneg _ _)
      2 1 1 hNX (by simpa using hSum) (by simpa using hSum) H
  have hYY:spN δ (Y-Y) ≤ K^10*M:=by
    have H:=osProduct_dil_budget hδ hK hM (B-B) 7 haInv hBB
    change spN δ (spDil a⁻¹ (spDil a Y-spDil a Y)) ≤ _ at H
    rw [←spDil_sub,spDil_inv ha] at H
    exact H
  have hXd:spN δ (X+X) ≤ K^22*M:=by
    exact osProduct_ratio_budget hK hM (spN_nonneg _ _) (spN_nonneg _ _) (spN_nonneg _ _) (spN_nonneg _ _)
      1 9 9 (by simpa using hX) hXX hXX (spN_triangle_add_sub δ X X X)
  exact ⟨hXX,hYY,hXd⟩

end
end R532
