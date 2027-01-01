module

public import Gap.Selection.RankThreeTangentProjection
public import Gap.Selection.RankThreeSupportedDistribution
public import Gap.Geometry.RankThreeTimeDual

@[expose] public noncomputable section

open Filter MeasureTheory Set Metric Function InnerProductSpace
open scoped Topology ContDiff InnerProductSpace

namespace YauGap.Selection

open YauGap.Geometry YauGap.Recovery

variable {n : ℕ}

def SmoothTangentRankThree (n : ℕ) : Submodule ℝ (Amb n → RankThree n) where
  carrier := {V | ContDiff ℝ ∞ V ∧ TangentRankThree V}
  add_mem' := by
    intro U V hU hV
    rcases hU with ⟨hU,hTU⟩
    rcases hV with ⟨hV,hTV⟩
    refine ⟨hU.add hV,?_⟩
    intro x hx
    obtain ⟨hU₁,hU₂,hU₃⟩ := hTU x hx
    obtain ⟨hV₁,hV₂,hV₃⟩ := hTV x hx
    exact ⟨fun a b => by simp only [Pi.add_apply,rankThreePair_add,hU₁,hV₁,zero_add],
      fun a b => by simp only [Pi.add_apply,rankThreePair_add,hU₂,hV₂,zero_add],
      fun a b => by simp only [Pi.add_apply,rankThreePair_add,hU₃,hV₃,zero_add]⟩
  zero_mem' := by
    refine ⟨contDiff_const,?_⟩
    intro x hx
    have h0 (a b c : Amb n) : rankThreePair 0 a b c = 0 := by
      obtain ⟨L,hL⟩ := rankThreePair_linear_const a b c
      rw [← hL,map_zero]
    exact ⟨h0 x,fun a b => h0 a x b,fun a b => h0 a b x⟩
  smul_mem' := by
    intro r V hV
    rcases hV with ⟨hV,hTV⟩
    refine ⟨hV.const_smul r,?_⟩
    intro x hx
    obtain ⟨h₁,h₂,h₃⟩ := hTV x hx
    exact ⟨fun a b => by simp only [Pi.smul_apply,rankThreePair_smul,h₁,smul_zero],
      fun a b => by simp only [Pi.smul_apply,rankThreePair_smul,h₂,smul_zero],
      fun a b => by simp only [Pi.smul_apply,rankThreePair_smul,h₃,smul_zero]⟩

theorem smoothTangentRankThree (V : SmoothTangentRankThree n) :
    ContDiff ℝ ∞ V.val ∧ TangentRankThree V.val := V.property

def tangentRankThreeForget (n : ℕ) : SmoothTangentRankThree n →ₗ[ℝ] SmoothRankThreeFields n where
  toFun V := ⟨V.val,(smoothTangentRankThree V).1⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def smoothRankThreeTangentProject (hn : 0 < n) : SmoothRankThreeFields n →ₗ[ℝ] SmoothTangentRankThree n where
  toFun W := ⟨rankThreeTangentProject W.val,rankThreeTangentProject_smooth (smoothRankThree W),
    rankThreeTangentProject_tangent hn W.val⟩
  map_add' U V := Subtype.ext (funext fun x => by
    change rankThreePullback (proj x) (U.val x+V.val x) =
      rankThreePullback (proj x) (U.val x)+rankThreePullback (proj x) (V.val x)
    exact map_add _ _ _)
  map_smul' a V := Subtype.ext (funext fun x => by
    change rankThreePullback (proj x) (a • V.val x) = a • rankThreePullback (proj x) (V.val x)
    exact map_smul _ _ _)

theorem rankThreeTangentProject_eq_on {V : Amb n → RankThree n} (hV : TangentRankThree V)
    {x : Amb n} (hx : ‖x‖ = Real.sqrt n) :
    rankThreeTangentProject V x = V x := by
  obtain ⟨h₁,h₂,h₃⟩ := hV x hx
  have hA (a b c : Amb n) :
      rankThreePair (V x) (proj x a) b c = rankThreePair (V x) a b c := by
    simp only [← rankThreeForm_apply,proj_apply,map_sub,LinearMap.sub_apply,LinearMap.sub_apply,
      map_smul,LinearMap.smul_apply,LinearMap.smul_apply]
    change rankThreePair (V x) a b c - (n : ℝ)⁻¹ • (⟪x,a⟫_ℝ • rankThreePair (V x) x b c) = _
    rw [h₁,smul_zero,smul_zero,sub_zero]
    exact (rankThreeForm_apply (V x) a b c).symm
  have hB (a b c : Amb n) :
      rankThreePair (V x) a (proj x b) c = rankThreePair (V x) a b c := by
    simp only [← rankThreeForm_apply,proj_apply,map_sub,LinearMap.sub_apply,map_smul,LinearMap.smul_apply]
    change rankThreePair (V x) a b c - (n : ℝ)⁻¹ • (⟪x,b⟫_ℝ • rankThreePair (V x) a x c) = _
    rw [h₂,smul_zero,smul_zero,sub_zero]
    exact (rankThreeForm_apply (V x) a b c).symm
  have hC (a b c : Amb n) :
      rankThreePair (V x) a b (proj x c) = rankThreePair (V x) a b c := by
    simp only [← rankThreeForm_apply,proj_apply,map_sub,map_smul]
    change rankThreePair (V x) a b c - (n : ℝ)⁻¹ • (⟪x,c⟫_ℝ • rankThreePair (V x) a b x) = _
    rw [h₃,smul_zero,smul_zero,sub_zero]
    exact (rankThreeForm_apply (V x) a b c).symm
  apply rankThree_ext
  intro a b c
  rw [rankThreeTangentProject,rankThreePair_pullback,hA,hB,hC]

theorem rankThreeScaledFullJet_eq_on_sphere (t : ℝ)
    {V W : Amb n → RankThree n} (hV : ContDiff ℝ ∞ V) (hW : ContDiff ℝ ∞ W)
    (hVW : ∀ x, ‖x‖ = Real.sqrt n → V x = W x) {x : Amb n} (hx : ‖x‖ = Real.sqrt n) :
    rankThreeScaledFullJet t V x = rankThreeScaledFullJet t W x := by
  have hJ : rankThreeJet V x = rankThreeJet W x := by
    apply (WithLp.equiv 2 _).injective
    funext p
    let e := EuclideanSpace.basisFun (Fin (n+2)) ℝ
    let a := e p.1
    let b := e p.2
    have hEq : (fun s => rotateRankThree (coordinateRotation a b s) V x) =
        (fun s => rotateRankThree (coordinateRotation a b s) W x) := by
      funext s
      unfold rotateRankThree
      congr 1
      apply hVW
      exact ((Unitary.linearIsometryEquiv (coordinateRotation a b s)).norm_map x).trans hx
    have h₁ := coordinateRotation_rankThree_derivative_zero a b x hV
    have h₂ := coordinateRotation_rankThree_derivative_zero a b x hW
    rw [hEq] at h₁
    show Real.sqrt (1/(2*(n : ℝ))) • rankThreeLieDerivative (planeKilling a b) V x =
      Real.sqrt (1/(2*(n : ℝ))) • rankThreeLieDerivative (planeKilling a b) W x
    rw [h₁.unique h₂]
  unfold rankThreeScaledFullJet rankThreeScaledCutJet
  rw [hJ,hVW x hx]

theorem rankThreeSobolevJet_eq_on_sphere (t : ℝ)
    {V W : SmoothRankThreeFields n} (hVW : ∀ x, ‖x‖ = Real.sqrt n → V.val x = W.val x) :
    rankThreeSobolevJet n t V = rankThreeSobolevJet n t W := by
  apply Subtype.ext
  change rankThreeScaledFullJetLp t V = rankThreeScaledFullJetLp t W
  apply Lp.ext
  filter_upwards [rankThreeScaledFullJetLp_ae t V,rankThreeScaledFullJetLp_ae t W,round_support n] with x hV hW hx
  rw [hV,hW]
  exact rankThreeScaledFullJet_eq_on_sphere t (smoothRankThree V) (smoothRankThree W) hVW hx

/-- The sphere covariant derivative plus the actual scaled value term. -/
def rankThreeCovariantHOne (t : ℝ) (V : Amb n → RankThree n) : ℝ :=
  Real.sqrt (∫ x, rankThreeGradientSq V x+t⁻¹*‖V x‖^2 ∂round n)

theorem rankThreeSobolevJet_normSq_integral (t : ℝ) (V : SmoothRankThreeFields n) :
    ‖rankThreeSobolevJet n t V‖^2 = ∫ x, ‖rankThreeScaledFullJet t V.val x‖^2 ∂round n := by
  change ‖rankThreeScaledFullJetLp t V‖^2 = _
  rw [hilbert_Lp_normSq]
  apply integral_congr_ae
  filter_upwards [rankThreeScaledFullJetLp_ae t V] with x hx
  rw [hx]

theorem rankThreeScaledFullJet_normSq_integrable (t : ℝ) (V : SmoothRankThreeFields n) :
    Integrable (fun x => ‖rankThreeScaledFullJet t V.val x‖^2) (round n) :=
  (Smoothing.round_param n).integrable
    ((rankThreeScaledCutJet_continuous t continuous_const (smoothRankThree V)).norm.pow 2)

theorem rankThreeCovariantHOne_le (hn : 0 < n) {t : ℝ} (ht : 0 < t) (ht₁ : t ≤ 1)
    (V : SmoothTangentRankThree n) :
    rankThreeCovariantHOne t V.val ≤ ‖rankThreeSobolevJet n t (tangentRankThreeForget n V)‖ := by
  rw [rankThreeCovariantHOne,← Real.sqrt_sq (norm_nonneg (rankThreeSobolevJet n t (tangentRankThreeForget n V))),
    rankThreeSobolevJet_normSq_integral]
  apply Real.sqrt_le_sqrt
  have hV := (smoothTangentRankThree V).1
  have hI : Integrable (fun x => rankThreeGradientSq V.val x+t⁻¹*‖V.val x‖^2) (round n) :=
    (Smoothing.round_param n).integrable
      ((rankThreeGradientSq_continuous hV).add ((hV.continuous.norm.pow 2).const_mul _))
  apply integral_mono_ae hI (rankThreeScaledFullJet_normSq_integrable t (tangentRankThreeForget n V))
  filter_upwards [round_support n] with x hx
  have h := (rankThreeScaledCutJet_covariant hn (smoothTangentRankThree V).1 (smoothTangentRankThree V).2
    ht ht₁ (fun _ => 1) hx).1
  simp only [one_pow,one_mul] at h
  exact h

theorem rankThreeCovariantHOne_project_le (hn : 0 < n) {t : ℝ} (ht : 0 < t) (ht₁ : t ≤ 1)
    (V : SmoothRankThreeFields n) :
    rankThreeCovariantHOne t (rankThreeTangentProject V.val) ≤ ‖rankThreeSobolevJet n t V‖ := by
  let P := smoothRankThreeTangentProject hn V
  refine (rankThreeCovariantHOne_le hn ht ht₁ P).trans ?_
  rw [← Real.sqrt_sq (norm_nonneg (rankThreeSobolevJet n t (tangentRankThreeForget n P))),
    ← Real.sqrt_sq (norm_nonneg (rankThreeSobolevJet n t V)),
    rankThreeSobolevJet_normSq_integral,rankThreeSobolevJet_normSq_integral]
  apply Real.sqrt_le_sqrt
  apply integral_mono_ae (rankThreeScaledFullJet_normSq_integrable t (tangentRankThreeForget n P))
    (rankThreeScaledFullJet_normSq_integrable t V)
  filter_upwards [round_support n] with x hx
  exact rankThreeTangentProject_scaledJet_contract hn (smoothRankThree V) ht.le hx (fun _ => 1)

/-- An intrinsically bounded tangent distribution is represented in the
closed actual rank-three rotation jets. The representation preserves its
norm bound, tangent test action, and spatial support. -/
theorem exists_rankThreeTangentDistribution_supported (hn : 0 < n)
    {t : ℝ} (ht : 0 < t) (ht₁ : t ≤ 1)
    (F : SmoothTangentRankThree n →ₗ[ℝ] ℝ) {N : ℝ} (hN : 0 ≤ N)
    (hF : ∀ V, |F V| ≤ N*rankThreeCovariantHOne t V.val) {S : Set (Amb n)}
    (hS : ∀ V : SmoothTangentRankThree n,
      (∀ x ∈ S, V.val =ᶠ[𝓝[sphere (0 : Amb n) (Real.sqrt n)] x] 0) → F V = 0) :
    ∃ Y : rankThreeSobolevSpace n t, ‖Y‖ ≤ N ∧ RankThreeDistributionSupported Y S ∧
      (∀ V : SmoothTangentRankThree n, ⟪Y,rankThreeSobolevJet n t (tangentRankThreeForget n V)⟫_ℝ = F V) ∧
      ∀ W : SmoothRankThreeFields n,
        ⟪Y,rankThreeSobolevJet n t W⟫_ℝ = F (smoothRankThreeTangentProject hn W) := by
  let j := rankThreeSobolevJet n t
  let f := F.comp (smoothRankThreeTangentProject hn)
  have hBound (W : SmoothRankThreeFields n) : |f W| ≤ N*‖j W‖ :=
    (hF _).trans (mul_le_mul_of_nonneg_left (rankThreeCovariantHOne_project_le hn ht ht₁ W) hN)
  obtain ⟨Y,hY,hPair⟩ := exists_denseHilbert_dual j (rankThreeSobolevJet_dense n t) f hN hBound
  refine ⟨Y,hY,?_,?_,hPair⟩
  · intro W hW
    rw [hPair]
    apply hS (smoothRankThreeTangentProject hn W)
    intro x hx
    filter_upwards [hW x hx] with z hz
    change rankThreePullback (proj z) (W.val z) = 0
    rw [show W.val z = 0 from hz,map_zero]
  · intro V
    have hEq : j (tangentRankThreeForget n (smoothRankThreeTangentProject hn (tangentRankThreeForget n V))) =
        j (tangentRankThreeForget n V) :=
      rankThreeSobolevJet_eq_on_sphere t (fun _ hx => rankThreeTangentProject_eq_on (smoothTangentRankThree V).2 hx)
    have hNorm (W : SmoothTangentRankThree n) :
        rankThreeCovariantHOne t W.val ≤ ‖j (tangentRankThreeForget n W)‖ :=
      rankThreeCovariantHOne_le hn ht ht₁ W
    rw [hPair]
    change F (smoothRankThreeTangentProject hn (tangentRankThreeForget n V)) = F V
    rw [← sub_eq_zero,← map_sub,← abs_eq_zero]
    apply le_antisymm _ (abs_nonneg _)
    refine (hF _).trans ((mul_le_mul_of_nonneg_left (hNorm _) hN).trans_eq ?_)
    rw [map_sub,map_sub,hEq,sub_self,norm_zero,mul_zero]

end YauGap.Selection
