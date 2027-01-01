module
public import Gap.Paper.FixedRankTangentProjection
public import Gap.Paper.FixedRankSupportedDistribution
public import Gap.Selection.RankThreeTangentDual

@[expose] public noncomputable section
namespace YauGap.Selection
open Filter MeasureTheory Set Metric Function InnerProductSpace
open scoped ContDiff Topology InnerProductSpace
open YauGap.Geometry YauGap.Recovery
set_option maxHeartbeats 2200000
variable {n rank:ℕ}

def SmoothTangentFixedRank (n rank:ℕ):Submodule ℝ (Amb n→FixedRank n rank) where
  carrier:={V|ContDiff ℝ ∞ V∧TangentFixedRank V}
  add_mem':=by
    intro U V hU hV
    refine ⟨hU.1.add hV.1,?_⟩
    intro x hx
    change fixedRankPullback (proj x) (U x+V x)=U x+V x
    rw [map_add,hU.2 x hx,hV.2 x hx]
  zero_mem':=by
    refine ⟨contDiff_const,?_⟩
    intro x hx
    exact map_zero _
  smul_mem':=by
    intro r V hV
    refine ⟨hV.1.const_smul r,?_⟩
    intro x hx
    change fixedRankPullback (proj x) (r•V x)=r•V x
    rw [map_smul,hV.2 x hx]

theorem smoothTangentFixedRank(V:SmoothTangentFixedRank n rank):ContDiff ℝ ∞ V.val∧TangentFixedRank V.val:=V.property

def tangentFixedRankForget (n rank:ℕ):SmoothTangentFixedRank n rank→ₗ[ℝ]SmoothFixedRankFields n rank where
  toFun V:=⟨V.val,(smoothTangentFixedRank V).1⟩
  map_add' _ _:=rfl
  map_smul' _ _:=rfl

def smoothFixedRankTangentProject (hn:0<n):SmoothFixedRankFields n rank→ₗ[ℝ]SmoothTangentFixedRank n rank where
  toFun W:=⟨fixedRankTangentProject W.val,fixedRankTangentProject_smooth (smoothFixedRank W),
    fixedRankTangentProject_tangent hn W.val⟩
  map_add' U V:=Subtype.ext (funext fun x=>by
    change fixedRankPullback (proj x) (U.val x+V.val x)=_
    exact map_add _ _ _)
  map_smul' a V:=Subtype.ext (funext fun x=>by
    change fixedRankPullback (proj x) (a•V.val x)=_
    exact map_smul _ _ _)

theorem fixedRankTangentProject_eq_on {V:Amb n→FixedRank n rank}(hV:TangentFixedRank V)
    {x:Amb n}(hx:‖x‖=Real.sqrt n):fixedRankTangentProject V x=V x:=hV x hx

theorem fixedRankGradientSq_continuous {V:Amb n→FixedRank n rank}(hV:ContDiff ℝ ∞ V):
    Continuous (fixedRankGradientSq V):=by
  let e:=EuclideanSpace.basisFun (Fin (n+2)) ℝ
  unfold fixedRankGradientSq
  apply continuous_finsetSum
  intro i _
  have hD:ContDiff ℝ ∞ (fun x=>fderiv ℝ V x (proj x (e i))):=
    (hV.fderiv_right (by simp)).clm_apply (contDiff_proj.clm_apply contDiff_const)
  exact (fixedRankPullback_smooth contDiff_proj hD).continuous.norm.pow 2

theorem fixedRankScaledFullJet_eq_on_sphere (t : ℝ)
    {V W : Amb n → FixedRank n rank} (hV : ContDiff ℝ ∞ V) (hW : ContDiff ℝ ∞ W)
    (hVW : ∀ x, ‖x‖ = Real.sqrt n → V x = W x) {x : Amb n} (hx : ‖x‖ = Real.sqrt n) :
    fixedRankScaledFullJet t V x = fixedRankScaledFullJet t W x := by
  have hJ : fixedRankJet V x = fixedRankJet W x := by
    apply (WithLp.equiv 2 _).injective
    funext p
    let e := EuclideanSpace.basisFun (Fin (n+2)) ℝ
    let a := e p.1
    let b := e p.2
    have hEq : (fun s => rotateFixedRank (coordinateRotation a b s) V x) =
        (fun s => rotateFixedRank (coordinateRotation a b s) W x) := by
      funext s
      unfold rotateFixedRank
      congr 1
      apply hVW
      exact ((Unitary.linearIsometryEquiv (coordinateRotation a b s)).norm_map x).trans hx
    have h₁ := coordinateRotation_fixedRank_derivative_zero a b x hV
    have h₂ := coordinateRotation_fixedRank_derivative_zero a b x hW
    rw [hEq] at h₁
    show Real.sqrt (1/(2*(n : ℝ))) • fixedRankLieDerivative (planeKilling a b) V x =
      Real.sqrt (1/(2*(n : ℝ))) • fixedRankLieDerivative (planeKilling a b) W x
    rw [h₁.unique h₂]
  unfold fixedRankScaledFullJet fixedRankScaledCutJet
  rw [hJ,hVW x hx]

theorem fixedRankSobolevJet_eq_on_sphere (t : ℝ)
    {V W : SmoothFixedRankFields n rank} (hVW : ∀ x, ‖x‖ = Real.sqrt n → V.val x = W.val x) :
    fixedRankSobolevJet n rank t V = fixedRankSobolevJet n rank t W := by
  apply Subtype.ext
  change fixedRankScaledFullJetLp t V = fixedRankScaledFullJetLp t W
  apply Lp.ext
  filter_upwards [fixedRankScaledFullJetLp_ae t V,fixedRankScaledFullJetLp_ae t W,round_support n] with x hV hW hx
  rw [hV,hW]
  exact fixedRankScaledFullJet_eq_on_sphere t (smoothFixedRank V) (smoothFixedRank W) hVW hx

/-- The sphere covariant derivative plus the actual scaled value term. -/
def fixedRankCovariantHOne (t : ℝ) (V : Amb n → FixedRank n rank) : ℝ :=
  Real.sqrt (∫ x, fixedRankGradientSq V x+t⁻¹*‖V x‖^2 ∂round n)

theorem fixedRankSobolevJet_normSq_integral (t : ℝ) (V : SmoothFixedRankFields n rank) :
    ‖fixedRankSobolevJet n rank t V‖^2 = ∫ x, ‖fixedRankScaledFullJet t V.val x‖^2 ∂round n := by
  change ‖fixedRankScaledFullJetLp t V‖^2 = _
  rw [hilbert_Lp_normSq]
  apply integral_congr_ae
  filter_upwards [fixedRankScaledFullJetLp_ae t V] with x hx
  rw [hx]

theorem fixedRankScaledFullJet_normSq_integrable (t : ℝ) (V : SmoothFixedRankFields n rank) :
    Integrable (fun x => ‖fixedRankScaledFullJet t V.val x‖^2) (round n) :=
  (Smoothing.round_param n).integrable
    ((fixedRankScaledCutJet_continuous t continuous_const (smoothFixedRank V)).norm.pow 2)

theorem fixedRankCovariantHOne_le (hn : 0 < n) {t : ℝ} (ht : 0 < t) (ht₁ : t ≤ 1)
    (V : SmoothTangentFixedRank n rank) :
    fixedRankCovariantHOne t V.val ≤ ‖fixedRankSobolevJet n rank t (tangentFixedRankForget n rank V)‖ := by
  rw [fixedRankCovariantHOne,← Real.sqrt_sq (norm_nonneg (fixedRankSobolevJet n rank t (tangentFixedRankForget n rank V))),
    fixedRankSobolevJet_normSq_integral]
  apply Real.sqrt_le_sqrt
  have hV := (smoothTangentFixedRank V).1
  have hI : Integrable (fun x => fixedRankGradientSq V.val x+t⁻¹*‖V.val x‖^2) (round n) :=
    (Smoothing.round_param n).integrable
      ((fixedRankGradientSq_continuous hV).add ((hV.continuous.norm.pow 2).const_mul _))
  apply integral_mono_ae hI (fixedRankScaledFullJet_normSq_integrable t (tangentFixedRankForget n rank V))
  filter_upwards [round_support n] with x hx
  have h:=fixedRankGradientSq_le_lieEnergy hn (smoothTangentFixedRank V).1 (smoothTangentFixedRank V).2 hx
  change fixedRankGradientSq V.val x+t⁻¹*‖V.val x‖^2≤‖fixedRankScaledFullJet t V.val x‖^2
  rw [fixedRankScaledFullJet,fixedRankScaledCutJet_normSq ht.le,fixedRankJet_normSq,one_pow,one_mul]
  exact add_le_add h le_rfl

theorem fixedRankCovariantHOne_project_le (hn : 0 < n) {t : ℝ} (ht : 0 < t) (ht₁ : t ≤ 1)
    (V : SmoothFixedRankFields n rank) :
    fixedRankCovariantHOne t (fixedRankTangentProject V.val) ≤ ‖fixedRankSobolevJet n rank t V‖ := by
  let P := smoothFixedRankTangentProject hn V
  refine (fixedRankCovariantHOne_le hn ht ht₁ P).trans ?_
  rw [← Real.sqrt_sq (norm_nonneg (fixedRankSobolevJet n rank t (tangentFixedRankForget n rank P))),
    ← Real.sqrt_sq (norm_nonneg (fixedRankSobolevJet n rank t V)),
    fixedRankSobolevJet_normSq_integral,fixedRankSobolevJet_normSq_integral]
  apply Real.sqrt_le_sqrt
  apply integral_mono_ae (fixedRankScaledFullJet_normSq_integrable t (tangentFixedRankForget n rank P))
    (fixedRankScaledFullJet_normSq_integrable t V)
  filter_upwards [round_support n] with x hx
  exact fixedRankTangentProject_scaledJet_contract hn (smoothFixedRank V) ht.le hx (fun _ => 1)

/-- An intrinsically bounded tangent distribution is represented in the
closed actual rank-three rotation jets. The representation preserves its
norm bound, tangent test action, and spatial support. -/
theorem exists_fixedRankTangentDistribution_supported (hn : 0 < n)
    {t : ℝ} (ht : 0 < t) (ht₁ : t ≤ 1)
    (F : SmoothTangentFixedRank n rank →ₗ[ℝ] ℝ) {N : ℝ} (hN : 0 ≤ N)
    (hF : ∀ V, |F V| ≤ N*fixedRankCovariantHOne t V.val) {S : Set (Amb n)}
    (hS : ∀ V : SmoothTangentFixedRank n rank,
      (∀ x ∈ S, V.val =ᶠ[𝓝[sphere (0 : Amb n) (Real.sqrt n)] x] 0) → F V = 0) :
    ∃ Y : fixedRankSobolevSpace n rank t, ‖Y‖ ≤ N ∧ FixedRankDistributionSupported Y S ∧
      (∀ V : SmoothTangentFixedRank n rank, ⟪Y,fixedRankSobolevJet n rank t (tangentFixedRankForget n rank V)⟫_ℝ = F V) ∧
      ∀ W : SmoothFixedRankFields n rank,
        ⟪Y,fixedRankSobolevJet n rank t W⟫_ℝ = F (smoothFixedRankTangentProject hn W) := by
  let j := fixedRankSobolevJet n rank t
  let f := F.comp (smoothFixedRankTangentProject hn)
  have hBound (W : SmoothFixedRankFields n rank) : |f W| ≤ N*‖j W‖ :=
    (hF _).trans (mul_le_mul_of_nonneg_left (fixedRankCovariantHOne_project_le hn ht ht₁ W) hN)
  obtain ⟨Y,hY,hPair⟩ := exists_denseHilbert_dual j (fixedRankSobolevJet_dense n rank t) f hN hBound
  refine ⟨Y,hY,?_,?_,hPair⟩
  · intro W hW
    rw [hPair]
    apply hS (smoothFixedRankTangentProject hn W)
    intro x hx
    filter_upwards [hW x hx] with z hz
    change fixedRankPullback (proj z) (W.val z) = 0
    rw [show W.val z = 0 from hz,map_zero]
  · intro V
    have hEq : j (tangentFixedRankForget n rank (smoothFixedRankTangentProject hn (tangentFixedRankForget n rank V))) =
        j (tangentFixedRankForget n rank V) :=
      fixedRankSobolevJet_eq_on_sphere t (fun _ hx => fixedRankTangentProject_eq_on (smoothTangentFixedRank V).2 hx)
    have hNorm (W : SmoothTangentFixedRank n rank) :
        fixedRankCovariantHOne t W.val ≤ ‖j (tangentFixedRankForget n rank W)‖ :=
      fixedRankCovariantHOne_le hn ht ht₁ W
    rw [hPair]
    change F (smoothFixedRankTangentProject hn (tangentFixedRankForget n rank V)) = F V
    rw [← sub_eq_zero,← map_sub,← abs_eq_zero]
    apply le_antisymm _ (abs_nonneg _)
    refine (hF _).trans ((mul_le_mul_of_nonneg_left (hNorm _) hN).trans_eq ?_)
    rw [map_sub,map_sub,hEq,sub_self,norm_zero,mul_zero]

end YauGap.Selection
