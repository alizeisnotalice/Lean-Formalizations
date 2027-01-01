module
public import R587.ActualCornerCodingDistribution
public import R587.ActualCircleFactorSeries
@[expose] public section
noncomputable section
namespace R587
open Set
open scoped CStarAlgebra ComplexOrder
variable {A:Type*}[CStarAlgebra A][PartialOrder A][StarOrderedRing A]

def cornerFactorTimeTerm (a:A)(σ δ α β:ℝ)(m:ℕ):C(Circle,A):=
  ⟨fun z=>circleMode (m:ℤ) z • cornerWaveOperatorCoeff a σ δ α β m,
    (circleMode (m:ℤ)).continuous.smul continuous_const⟩

theorem cornerFactorTimeTerm_norm (a:A)(σ δ α β:ℝ)(m:ℕ):
    ‖cornerFactorTimeTerm a σ δ α β m‖≤‖cornerWaveOperatorCoeff a σ δ α β m‖:=by
  apply (ContinuousMap.norm_le _ (norm_nonneg _)).mpr
  intro z
  change ‖circleMode (m:ℤ) z • cornerWaveOperatorCoeff a σ δ α β m‖≤_
  rw [norm_smul,circleMode_apply,norm_zpow,Circle.norm_coe,one_zpow,one_mul]

def cornerFactorTime (a:A)(σ δ α β:ℝ):C(Circle,A):=∑'m,cornerFactorTimeTerm a σ δ α β m

theorem cornerFactorTime_hasSum {a:A}(ha:IsSelfAdjoint a)(hs:spectrum ℝ a⊆Icc (-1) 1)
    {σ δ:ℝ}(hσ:0≤σ)(hσ1:σ≤1)(hδ:0<δ)(hδ1:δ≤1)(α β:ℝ):
    HasSum (cornerFactorTimeTerm a σ δ α β) (cornerFactorTime a σ δ α β):=by
  exact ((cornerWaveOperatorCoeff_summable ha hs hσ hσ1 hδ hδ1 α β).of_norm_bounded
    (cornerFactorTimeTerm_norm a σ δ α β)).hasSum

theorem cornerFactorTime_angle {a:A}(ha:IsSelfAdjoint a)(hs:spectrum ℝ a⊆Icc (-1) 1)
    {σ δ:ℝ}(hσ:0≤σ)(hσ1:σ≤1)(hδ:0<δ)(hδ1:δ≤1)(α β t:ℝ):
    cornerFactorTime a σ δ α β (Circle.exp t)=cornerWaveOperator a σ δ α β t:=by
  have H:=(cornerFactorTime_hasSum ha hs hσ hσ1 hδ hδ1 α β).mapL (ContinuousMap.evalCLM ℂ (Circle.exp t))
  change HasSum (fun m:ℕ=>circleMode (m:ℤ) (Circle.exp t) • cornerWaveOperatorCoeff a σ δ α β m)
    (cornerFactorTime a σ δ α β (Circle.exp t)) at H
  simp only [circleMode_exp_nat] at H
  exact H.unique (cornerWaveOperator_hasSum ha hs hσ hσ1 hδ hδ1 α β t)

end R587
