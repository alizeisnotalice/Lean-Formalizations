module
public import R532.ActualSPIntegerLift
@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset Metric
open scoped Classical ENNReal NNReal Topology BigOperators Pointwise
noncomputable section
set_option maxHeartbeats 5000000

theorem spRankOnePow_lt {N D:ℕ}(hN:5 ≤ N)(hD:4*D ≤ N){v:ℝ}(hv:((2:ℝ)^N)⁻¹ ≤ v)
    (hvp:0 < v):
    (5130/v)*(2*(2:ℝ)^D)^12 < (2:ℝ)^(10*N):=by
  have hInv : v⁻¹ ≤ (2:ℝ)^N := by
    rw [←one_div]
    apply (div_le_iff₀ hvp).2
    have H:=mul_le_mul_of_nonneg_right hv (show 0 ≤ (2:ℝ)^N by positivity)
    rw [inv_mul_cancel₀ (by positivity)] at H
    simpa [mul_comm] using H
  calc
    _ ≤ (2:ℝ)^13*(2:ℝ)^N*(2*(2:ℝ)^D)^12 := by
      rw [div_eq_mul_inv]
      gcongr
      norm_num
    _ = (2:ℝ)^(13+N+12*(D+1)):=by
      rw [show (2:ℝ)*2^D=2^(D+1) by rw [pow_succ,mul_comm],←pow_mul,←pow_add,←pow_add]
      congr 1
      omega
    _ < _:=pow_lt_pow_right₀ (by norm_num) (by omega)

/-- All-slope small addition is impossible at the actual integer
scale, with the admissible parameter inequalities fully explicit.
The slope gain is derived from the genuine same-slope product tree. -/
theorem spRankOne_actual {T N K B J C₀ E L P₀ Q₀ H D:ℕ}
    {A:Finset ℕ}{C:Finset ℝ}{δ b κ:ℝ}
    (hT:0 < T)(hN:5 ≤ N)(hK:K < T)(hP:0 < P₀)(hB:100 ≤ B)(hJ:0 < J)(hL:0 < L)
    (hBigK:1000*J*B+6*J+3 ≤ K)(hBigT:200*J*B ≤ T)
    (hBigB:1000*P₀*(L+10) ≤ B)(hQ:100*P₀ ≤ Q₀)(hC₀:Q₀*L+B ≤ C₀)(hE:Q₀*E ≤ N)
    (hA:A.Nonempty)(hBox:A⊆Finset.range ((2^T)^N))(hD:(A+A).card ≤ 2^D*A.card)
    (hSize:A.card ≤ 2^H)(hLoss:spBranchLoss T ≤ 2^L)
    (hDensity:P₀*(H+D*2^T+L*N) ≤ (P₀-1)*(T-K)*N)
    (hNC:spAncestorNC T N C₀ E A)
    (hC:C.Nonempty)(hCBox:∀x∈C,x∈Icc (0:ℝ) 1)
    (hδ:0 < δ)(hδb:δ ≤ b)(hb1:b < 1)(hκ:0 < κ)(hτ:(J:ℝ)⁻¹ ≤ κ/2)
    (hScale:δ ≤ b/(2:ℝ)^(T*N/2))
    (hb:((2:ℝ)^N)⁻¹ ≤ b)(hDsmall:4*D ≤ N)
    (hLocal:∀r∈Icc δ b,∀x∈C,((C.filter (fun y=>|x-y| ≤ r)).card:ℝ) ≤ r^κ*(C.card:ℝ)):
    ∃c∈C,(2:ℝ)^D*(A.card:ℝ) <
      spN δ (spPhysicalGrid δ A + spDil c (spPhysicalGrid δ A)):=by
  by_contra! hBad
  let X:=spPhysicalGrid δ A
  have hX:X.Nonempty:=spPhysicalGrid_nonempty δ hA
  have hCount:spN δ X=A.card:=spPhysicalGrid_count hδ A
  have hDub:spN δ (X+X) ≤ (2:ℝ)^D*spN δ X:=by
    change spN δ (spPhysicalGrid δ A+spPhysicalGrid δ A) ≤ _
    rw [spPhysicalGrid_add,spPhysicalGrid_count hδ,hCount]
    exact_mod_cast hD
  have hGood(c:ℝ)(hc:c∈C):spGood δ ((2:ℝ)^D) X c:=by
    unfold spGood
    rw [hCount]
    exact hBad c hc
  obtain ⟨v,hvb,hv1,⟨c₀,hc₀,c₁,hc₁,hv⟩,hPairs,hNorm,hSlope⟩:=
    spSlopeSelection_actual hC hCBox hδ hδb hb1 hκ hLocal
  have hvp:0 < v:=(hδ.trans_le hδb).trans hvb
  have hScale' : δ ≤ v/(2:ℝ)^(T*N/2):=
    hScale.trans (div_le_div_of_nonneg_right hvb.le (by positivity))
  obtain ⟨u,hu,hGain⟩:=spBourgain_integer_core hT (by omega) hK hP hB hJ hL hBigK hBigT
    hBigB hQ hC₀ hE hA hBox hD hSize hLoss hDensity hNC hPairs hvp hτ hScale' hSlope
  have huC:=Finset.mem_product.mp (Finset.mem_filter.mp hu).1
  have hUpper:=spNormalizedFourSlope hδ (by positivity:(0:ℝ) ≤ 2^D) hvp hv1 X hX hDub
    c₀ c₁ u.1 u.2 hv (hGood c₀ hc₀) (hGood c₁ hc₁) (hGood _ huC.1) (hGood _ huC.2)
  have hEq:spN δ (X+ spDil (spNormSlope v u) X)=(spProjectedCells (spNormSlope v u) A A).card:=
    spPhysicalGrid_projected_count hδ _ _ _
  rw [←hEq] at hGain
  change spN δ (X+ spDil (spNormSlope v u) X) ≤ _ at hUpper
  rw [hCount] at hUpper
  have hPos:(0:ℝ) < A.card:=by exact_mod_cast hA.card_pos
  exact (not_lt_of_ge (hGain.trans hUpper)) (mul_lt_mul_of_pos_right (spRankOnePow_lt hN hDsmall (hb.trans hvb.le) hvp) hPos)

end
end R532
