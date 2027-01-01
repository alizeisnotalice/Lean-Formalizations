module

public import Gap.Recovery.PerturbationWeakPadded
public import Gap.Angular.WeakFirstJetLinear

@[expose] public noncomputable section

namespace YauGap.Recovery

open MeasureTheory Set Filter Geometry Moving Selection Heat Endpoint InnerProductSpace
open scoped ContDiff Topology InnerProductSpace

variable {n : ℕ}

theorem weakAnnulusNormalCurl_smul (hn : 0 < n) {ρ : Amb n → ℝ} {A : Amb n → End n}
    (h : SmoothPair ρ A) (u : Lp ℝ 2 (round n)) (du : Lp (Amb n) 2 (round n)) (c : ℝ) :
    weakAnnulusNormalCurl hn h (c • u) (c • du) = c • weakAnnulusNormalCurl hn h u du := by
  unfold weakAnnulusNormalCurl roundProductCurlLp
  rw [map_smul,map_smul,smul_add]

theorem weakNormalCharge_smul_toLp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : Amb n → E} (hu : MemLp u 2 (round n)) (c : ℝ) {hu' : MemLp (c • u) 2 (round n)} :
    hu'.toLp (c • u) = c • hu.toLp u := by
  apply Lp.ext
  filter_upwards [hu'.coeFn_toLp,hu.coeFn_toLp,Lp.coeFn_smul c (hu.toLp u)] with x hx hy hz
  rw [hx,hz,Pi.smul_apply,Pi.smul_apply,hy]

theorem roundRankThreePair_smul_left (c : ℝ) (U Y : Amb n → RankThree n) :
    roundRankThreePair n (c • U) Y = c*roundRankThreePair n U Y := by
  unfold roundRankThreePair
  rw [← integral_const_mul]
  apply integral_congr_ae
  exact ae_of_all _ fun x => by
    change ⟪c • U x,Y x⟫_ℝ = c*⟪U x,Y x⟫_ℝ
    exact real_inner_smul_left _ _ _

theorem roundRankThreePair_lp_smul_left (c : ℝ) (U : Lp (RankThree n) 2 (round n))
    (Y : Amb n → RankThree n) :
    roundRankThreePair n (c • U : Lp (RankThree n) 2 (round n)) Y = c*roundRankThreePair n U Y := by
  rw [← roundRankThreePair_smul_left]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_smul c U] with x hx
  exact congrArg (fun a => ⟪a,Y x⟫_ℝ) hx

theorem normalDefect_smul (ρ : Amb n → ℝ) (A : Amb n → End n) (v : Amb n → ℝ) (c : ℝ) :
    normalDefect ρ A (c • v) = c^2*normalDefect ρ A v := by
  unfold normalDefect
  rw [← integral_const_mul]
  apply integral_congr_ae
  exact ae_of_all _ fun x => by
    change (ρ x*(c*v x))^2*(1-hsSq (complement A x)) =
      c^2*((ρ x*v x)^2*(1-hsSq (complement A x)))
    ring

theorem normalAngular_smul (hn : 0 < n) (ρ : Amb n → ℝ) (A : Amb n → End n)
    (v : Amb n → ℝ) (t c : ℝ) :
    RoundNormal.angularI n hn ρ A t ((c • v) ∘ radial n) ((c • v) ∘ radial n) =
      c^2*RoundNormal.angularI n hn ρ A t (v ∘ radial n) (v ∘ radial n) := by
  unfold RoundNormal.angularI
  rw [← integral_const_mul]
  apply integral_congr_ae
  exact ae_of_all _ fun x => by
    simp only [Function.comp_apply,Pi.smul_apply,smul_eq_mul]
    ring

end YauGap.Recovery
