module
public import Gap.Paper.FixedRankIntrinsicReadout

@[expose] public noncomputable section
namespace YauGap.Selection
open Filter MeasureTheory Set InnerProductSpace
open scoped ContDiff Topology InnerProductSpace
open YauGap.Geometry
variable {n rank : ℕ}
set_option maxHeartbeats 3000000

/-- A projected smooth section that was already tangent has exactly its
original rough derivative in every tangent direction, not merely a
comparable norm. -/
theorem fixedRankCovD_project_of_tangent (hn : 0 < n) {V : Amb n → FixedRank n rank}
    (hV : ContDiff ℝ ∞ V) (hTan : TangentFixedRank V)
    {x : Amb n} (hx : ‖x‖ = Real.sqrt n) (u : Amb n) :
    covDFixedRank (fixedRankTangentProject V) x u = covDFixedRank V x u := by
  let b := (n : ℝ)⁻¹ • proj x u
  let K := planeKilling x b
  have hn₀ : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hxN : ⟪x,x⟫_ℝ = (n : ℝ) := by rw [real_inner_self_eq_norm_sq,hx,Real.sq_sqrt (by positivity)]
  have hb : ⟪b,x⟫_ℝ = 0 := by
    unfold b
    rw [real_inner_smul_left,proj_tangent hn hx, mul_zero]
  have hK : K x = proj x u := by
    unfold K
    rw [planeKilling_apply,hxN,hb,zero_smul,sub_zero]
    unfold b
    rw [smul_smul,mul_inv_cancel₀ hn₀,one_smul]
  have hHor (z : Amb n) : proj x (planeKilling x b (proj x z)) = 0 := by
    have hZ : ⟪x,proj x z⟫_ℝ = 0 := (real_inner_comm _ _).trans (proj_tangent hn hx z)
    rw [planeKilling_apply,hZ,
      zero_smul,zero_sub,map_neg,map_smul,proj_apply_radial_zero hn hx,smul_zero,neg_zero]
  have h₁ := fixedRankLieDerivative_of_horizontal_planar hn x b hV hTan hx hHor
  have h₂ := fixedRankLieDerivative_of_horizontal_planar hn x b
    (fixedRankTangentProject_smooth hV) (fixedRankTangentProject_tangent hn V) hx hHor
  have hLie := fixedRankTangentProject_lie hV x b x
  rw [fixedRankLieDerivative_tangent_planar x b hV hTan x hx] at hLie
  change fixedRankLieDerivative K (fixedRankTangentProject V) x = _ at hLie
  change fixedRankLieDerivative K V x = covDFixedRank V x (K x) at h₁
  change fixedRankLieDerivative K (fixedRankTangentProject V) x =
    covDFixedRank (fixedRankTangentProject V) x (K x) at h₂
  rw [h₂,h₁,hK] at hLie
  unfold covDFixedRank at hLie ⊢
  simpa only [proj_idempotent hn hx] using hLie

theorem fixedRankCovJetLp_tangent_project_eq (hn : 0 < n) (t : ℝ)
    (V : SmoothTangentFixedRank n rank) :
    fixedRankCovJetLp t (tangentFixedRankForget n rank
      (smoothFixedRankTangentProject hn (tangentFixedRankForget n rank V))) =
      fixedRankCovJetLp t (tangentFixedRankForget n rank V) := by
  apply Lp.ext
  filter_upwards [fixedRankCovJetLp_ae t (tangentFixedRankForget n rank
    (smoothFixedRankTangentProject hn (tangentFixedRankForget n rank V))),
    fixedRankCovJetLp_ae t (tangentFixedRankForget n rank V),round_support n] with x hP hV hx
  rw [hP,hV]
  change fixedRankCovJetField t (fixedRankTangentProject V.val) x = fixedRankCovJetField t V.val x
  unfold fixedRankCovJetField
  apply (WithLp.equiv 2 _).injective
  apply Prod.ext
  · rw [fixedRankTangentProject_eq_on (smoothTangentFixedRank V).2 hx]
    rfl
  · apply (WithLp.equiv 2 _).injective
    funext i
    exact fixedRankCovD_project_of_tangent hn (smoothTangentFixedRank V).1 (smoothTangentFixedRank V).2 hx _

/-- Every true smooth tangent covariant jet is represented literally
in the target weak graph. -/
theorem fixedRankCovJetLp_tangent_mem (hn : 0 < n) (t : ℝ) (V : SmoothTangentFixedRank n rank) :
    fixedRankCovJetLp t (tangentFixedRankForget n rank V) ∈ fixedRankIntrinsicSpace n rank hn t := by
  rw [← fixedRankCovJetLp_tangent_project_eq hn t V]
  exact (fixedRankIntrinsicJetLinear n rank hn t (tangentFixedRankForget n rank V)).property

end YauGap.Selection
