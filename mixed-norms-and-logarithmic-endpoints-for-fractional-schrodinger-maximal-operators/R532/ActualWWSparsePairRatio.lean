module
public import R532.ActualWWPairGeneral

@[expose] public section
namespace R532
open Set Finset Filter MeasureTheory
open scoped Classical Topology BigOperators ENNReal
noncomputable section
set_option maxHeartbeats 5000000

/-- Sparse-row two-ends bound with arbitrary true Katz–Tao constant
K, and separated pair radius delta^kappa/2. All exponents explicit,
allowing the terminal small-s branch to be handled without a false
uniform-in-s Furstenberg input. -/
theorem ww_actual_sparse_pair_ratio {A:Type*}[DecidableEq A]
    {δ d F V κ α ε K u:ℝ}
    (hδ:0 < δ)(hδ1:δ ≤ 1)(hd:0 < d)(hd2:d < 2)(hF:1 ≤ F)(hV:0 ≤ V)
    (hκ:0 < κ)(hα:κ ≤ α)(hε:2*α ≤ ε)(hK:0 < K)(hu:0 < u)
    (hSmall:u ≤ δ^(-2*α))
    (P:Finset (ℝ×ℝ))(hBox:(↑P:Set (ℝ×ℝ))⊆Set.Icc (0:ℝ) 1 ×ˢ Set.Icc 0 1)
    (hCount:∀q:ℝ×ℝ,∀r:ℝ,δ ≤ r → r ≤ 1 → ((P.filter (fun z=> z∈cfjlzEuclideanBall q r)).card:ℝ) ≤ K*(r/δ)^d)
    (L:ℝ×ℝ → Finset A)(v b:A → ℝ)
    (hU:∀z∈P,u ≤ (L z).card)(hVb:∀z∈P,∀a∈L z,|v a| ≤ V)
    (hInc:∀z∈P,∀a∈L z,|z.1-z.2*v a-b a| ≤ F*δ)
    (hPair:∀z∈P,∀a∈L z,(((L z).filter (fun b=> |v a-v b| ≤ δ^κ/2)).card:ℝ) ≤ ((L z).card:ℝ)/2):
    (35/(K*Real.sqrt (2450*(20+8*V)^d)))*δ^(ε+d/2)*u^(3/2:ℝ)*(P.card:ℝ) ≤ F*((P.biUnion L).card:ℝ):=by
  let ρ:=δ^κ/2
  let X:=20+8*V
  let U:ℝ:=(P.biUnion L).card
  have hX:0 < X:=by dsimp[X];positivity
  have hρ:0 < ρ:=by dsimp[ρ];positivity
  have hρ1:ρ ≤ 1:=by dsimp[ρ];linarith [Real.rpow_le_one hδ.le hδ1 hκ.le]
  obtain ⟨hPcard,hBall⟩:=ww_pair_count_large hδ hδ1 hd hK.le P hBox hCount
  have H:=ww_actual_pair_count hδ hd hK.le hF hV hρ hρ1 hu P L v b hBall hU hVb hInc hPair
  have he:(10+4*V)*F/ρ=X*F*δ^(-κ):=by dsimp[ρ,X];rw [Real.rpow_neg hδ.le];ring
  rw [he,Real.mul_rpow (by positivity) (Real.rpow_nonneg hδ.le _),
    Real.mul_rpow hX.le (by positivity),←Real.rpow_mul hδ.le] at H
  let P':ℝ:=35/K*P.card
  have hP':0 ≤ P':=by dsimp[P'];positivity
  have hU0:0 ≤ U:=Nat.cast_nonneg _
  have hPair':P'*u^2 ≤ 70*X^d*F^d*δ^(-d*α)*U^2:=by
    have hPow:δ^(-κ*d) ≤ δ^(-d*α):=Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by nlinarith [mul_le_mul_of_nonneg_right hα hd.le])
    have H1:=mul_le_mul_of_nonneg_left H (by positivity : 0 ≤ 70/K)
    calc
      _=(70/K)*((P.card:ℝ)*u^2/2):=by dsimp[P'];ring
      _ ≤ (70/K)*(K*(X^d*F^d*δ^(-κ*d))*U^2):=H1
      _=70*X^d*F^d*δ^(-κ*d)*U^2:=by field_simp [hK.ne'] <;> ring
      _ ≤ _:=by gcongr
  have hCount':P' ≤ 35*δ^(-d):=by
    have H:=mul_le_mul_of_nonneg_left hPcard (by positivity : 0 ≤ 35/K)
    change P' ≤ _ at H
    have he:35/K*(K*(1/δ)^d)=35*δ^(-d):=by
      rw [Real.div_rpow zero_le_one hδ.le,Real.one_rpow,one_div,←Real.rpow_neg hδ.le]
      field_simp [hK.ne'] <;> ring
    simpa only [he] using H
  have H0:=cfjlz_small_row_algebra hδ hδ1 hd hd2 (hκ.trans_le hα) hF (by norm_num : 0 < (1:ℝ)) hu hP' hU0 hX
    (by simpa only [one_mul] using hSmall) hCount' hPair'
  rw [Real.one_rpow,mul_one] at H0
  have hPow:δ^(ε+d/2) ≤ δ^(2*α+d/2):=Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by linarith)
  calc
    _ ≤ (35/(K*Real.sqrt (2450*X^d)))*δ^(2*α+d/2)*u^(3/2:ℝ)*(P.card:ℝ):=by dsimp[X];gcongr
    _=(1/Real.sqrt (2450*X^d))*δ^(2*α+d/2)*u^(3/2:ℝ)*P':=by dsimp[P'];ring
    _ ≤ _:=H0

end
end R532
