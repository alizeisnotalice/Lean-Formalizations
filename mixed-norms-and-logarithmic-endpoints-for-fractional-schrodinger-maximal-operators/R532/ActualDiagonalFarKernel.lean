module
public import R532.ActualDiagonalAdjointIntegral
@[expose] public section
namespace R532
open MeasureTheory Set Filter Function
open scoped Classical ENNReal NNReal Topology ContDiff
noncomputable section

theorem diagonalAdjointKernel_far {α:ℝ}(hα:0<α)(hα1:α<1)
    (χ:ℝ→ℂ)(hχ:ContDiff ℝ ∞ χ)(hs:tsupport χ⊆{ξ:ℝ|1/2≤|ξ|∧|ξ|≤2}):
    ∃L≥1,∃M≥0,∀N>0,∀l>0,1≤N^(1-α)*l→
      ∀T:ℝ→ℝ,∀x y,|T x|≤1→L*l≤|y-x|→
        ‖diagonalAdjointKernel α N T χ x y‖≤(M/N)*|y-x|^(-2:ℝ):=by
  obtain ⟨c,C,M,hc,hC,hM,hKer⟩:=diagonalLinearPhaseKernel_envelope hα hα1 χ hχ hs
  let L:=max 1 (2/c)
  have hL:1≤L:=le_max_left _ _
  refine ⟨L,hL,M,hM,?_⟩
  intro N hN l hl hScale T x y hTx hDist
  have hD:0 < |y-x| :=(mul_pos (zero_lt_one.trans_le hL) hl).trans_le hDist
  have hxy:x≠y:=fun he=>by simp[he] at hD
  let V:ℝ→ℝ:=fun z=>if z=x then T x else 0
  have hV:|V y-V x|≤1:=by simpa[V,hxy.symm] using hTx
  have hOff:y∉actualStationarySet V (N^(1-α)) c C x:=by
    intro H
    have h1:c*N^(1-α)*|y-x|≤1:=H.1.trans hV
    have h2:c*L≥2:=by
      have H:2/c≤L:=le_max_right _ _
      linarith only[(div_le_iff₀ hc).mp H]
    have h3:c*N^(1-α)*|y-x|≥2:=by
      have HA:=mul_le_mul_of_nonneg_left hDist (show 0≤c*N^(1-α) by positivity)
      have HB:=mul_le_mul_of_nonneg_left hScale (show 0≤c*L by positivity)
      nlinarith only[HA,HB,h2]
    linarith
  have H:=hKer N hN V x y hxy
  unfold actualQuadraticEnvelope at H
  rw[indicator_of_notMem hOff,zero_add] at H
  rw[diagonalAdjointKernel_norm hN T χ hxy]
  change Real.sqrt N*‖diagonalLinearPhaseKernel α N χ V x y‖≤_
  refine (mul_le_mul_of_nonneg_left H (Real.sqrt_nonneg _)).trans ?_
  unfold actualRemainderRow
  have hP:0<N*|y-x|:=mul_pos hN hD
  have HP:(1+N*|y-x|)^(-2:ℝ)≤(N*|y-x|)^(-2:ℝ):=
    Real.rpow_le_rpow_of_nonpos hP (by linarith) (by norm_num)
  calc
    _=M*N*(1+N*|y-x|)^(-2:ℝ):=by
      rw[show (-(1+1):ℝ)=(-2:ℝ) by norm_num]
      calc
        _=M*(Real.sqrt N*Real.sqrt N)*(1+N*|y-x|)^(-2:ℝ):=by ring
        _=_:=by rw[Real.mul_self_sqrt hN.le]
    _≤M*N*(N*|y-x|)^(-2:ℝ):=mul_le_mul_of_nonneg_left HP (by positivity)
    _=_:=by rw[Real.mul_rpow hN.le hD.le,Real.rpow_neg hN.le,Real.rpow_two];field_simp
end
end R532
