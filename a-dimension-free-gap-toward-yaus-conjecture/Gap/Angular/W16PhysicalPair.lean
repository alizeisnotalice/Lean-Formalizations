module

public import Gap.Geometry.WeakAngularTimeIdentity
public import Gap.Geometry.CommonCurlProductM10
public import Gap.Geometry.RankThreePhysicalPrimitive
public import Gap.Geometry.RankOnePhysicalPrimitive

open MeasureTheory Filter Set InnerProductSpace
open scoped ContDiff InnerProductSpace Topology

@[expose] public noncomputable section

namespace YauGap.Geometry

open YauGap.Moving YauGap.Endpoint YauGap.Selection YauGap.Recovery

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}

/-- The physical pair of a weak normal curl and the round first-order
expression used to represent it coincide on every real test. -/
theorem angularCurlSource_test (h : SmoothPair ρ A) {g : Amb n → ℝ} {d : Amb n → Amb n}
    (hg : VolumeHOne g d) (F : SmoothRankThreeFields n) :
    ⟪angularCurlSource h (volumeHOneAngularJet hg),smoothVolumeL2 F⟫_ℝ =
      ∫ x,normalTensorSobolevPair ρ g A d F.val x ∂round n := by
  have he := (volumeHOneAngularJet_representatives h hg).2.2.2.2
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [he,smoothVolumeL2_ae F] with x hx hy
  rw [hx,hy,normalTensorSobolevPair_coeffs]
  unfold angularWeakCurl angularWeakGradient normalCurlValueCoeff normalCurlGradCoeff
  change ⟪(ρ x*g x) • roundCurlRankThree (complement A) x+
    wedgeTensorFirstLinear (complement A x) (ρ x • d x+g x • gradS ρ x),F.val x⟫_ℝ = _
  rw [map_add,map_smul,map_smul,inner_add_left,inner_add_left,real_inner_smul_left,real_inner_smul_left,real_inner_smul_left,
    real_inner_smul_right,wedgeTestVector_pair,wedgeTestVector_pair]
  rw [show wedgeTensorFirstLinear (complement A x) (d x) = wedgeRankThree (d x) (complement A x) from rfl,
    show wedgeTensorFirstLinear (complement A x) (gradS ρ x) = wedgeRankThree (gradS ρ x) (complement A x) from rfl]
  rw [real_inner_comm (F.val x) (roundCurlRankThree (complement A) x),
    real_inner_comm (F.val x) (wedgeRankThree (d x) (complement A x)),
    real_inner_comm (F.val x) (wedgeRankThree (gradS ρ x) (complement A x))]
  ring

theorem angularCurrentSource_test (h : SmoothPair ρ A) {g : Amb n → ℝ} {d : Amb n → Amb n}
    (hg : VolumeHOne g d) (F : RankOne.SmoothTangent n) :
    (∫ x,⟪angularCurrentSource h (volumeHOneAngularJet hg) x,F.val x⟫_ℝ ∂round n) =
      ∫ x,⟪ρ x • A x (d x),F.val x⟫_ℝ ∂round n := by
  exact integral_congr_ae ((volumeHOneAngularJet_representatives h hg).2.2.2.1.mono fun x hx ↦ by dsimp only; rw [hx])

theorem angularCurrentSource_tangent (h : SmoothPair ρ A) {g : Amb n → ℝ} {d : Amb n → Amb n}
    (hg : VolumeHOne g d) : ∀ᵐ x ∂round n, ⟪angularCurrentSource h (volumeHOneAngularJet hg) x,x⟫_ℝ = 0 := by
  filter_upwards [round_support n,(volumeHOneAngularJet_representatives h hg).2.2.2.1] with x hx hAx
  have hh := (h.2.2.2 x hx).2.1
  rw [hAx,real_inner_smul_left,hh.2.1,hh.1,inner_zero_right,mul_zero]

/-- Identification of the two physical terms of (W16) with their actual
weak-source pairings in (W20). The two tensor ranks use the same time
mixture and the same physical spatial probability. -/
theorem weak_angular_W16_pair (hn : 0 < n) (h : SmoothPair ρ A)
    {G V : Amb n → ℝ} {dG dV : Amb n → Amb n} (hG : VolumeHOne G dG) (hV : VolumeHOne V dV)
    {t l : ℝ} (ht : 0 < t) (hl : 0 ≤ l)
    (X₃ X₁ Y₃ Y₁ : rankThreeSobolevSpace n t)
    (hX₁ : RankOne.IsWeakVector hn X₁) (hY₁ : RankOne.IsWeakVector hn Y₁)
    (hX₃ : ∀ F : SmoothRankThreeFields n, ⟪rankThreeSobolevJet n t F,X₃⟫_ℝ =
      ∫ x,normalTensorSobolevPair ρ G A dG F.val x ∂round n)
    (hY₃ : ∀ F : SmoothRankThreeFields n, ⟪rankThreeSobolevJet n t F,Y₃⟫_ℝ =
      ∫ x,normalTensorSobolevPair ρ V A dV F.val x ∂round n)
    (hX : ∀ F : RankOne.SmoothTangent n, ⟪X₁,rankThreeSobolevJet n t (RankOne.smoothEmbed n F)⟫_ℝ =
      ∫ x,⟪ρ x • A x (dG x),F.val x⟫_ℝ ∂round n)
    (hY : ∀ F : RankOne.SmoothTangent n, ⟪Y₁,rankThreeSobolevJet n t (RankOne.smoothEmbed n F)⟫_ℝ =
      ∫ x,⟪ρ x • A x (dV x),F.val x⟫_ℝ ∂round n) :
    angularRankThreePair (rotationTimeMixture hn 0 l) (angularCurlSource h (volumeHOneAngularJet hG))
      (angularCurlSource h (volumeHOneAngularJet hV)) = ⟪Y₃,rankThreeDistributionPrimitive hn ht hl X₃⟫_ℝ ∧
    angularVectorPair (rotationTimeMixture hn 0 l) (angularCurrentSource h (volumeHOneAngularJet hG))
      (angularCurrentSource h (volumeHOneAngularJet hV)) = ⟪Y₁,rankThreeDistributionPrimitive hn ht hl X₁⟫_ℝ := by
  exact ⟨angularRankThreePair_dual_primitive hn ht hl _ _ X₃ Y₃
    (fun F ↦ (real_inner_comm (rankThreeSobolevJet n t F) X₃).trans ((hX₃ F).trans (angularCurlSource_test h hG F).symm))
    (fun F ↦ (real_inner_comm (rankThreeSobolevJet n t F) Y₃).trans ((hY₃ F).trans (angularCurlSource_test h hV F).symm)),
    angularVectorPair_dual_primitive hn ht hl _ _ X₁ Y₁ (angularCurrentSource_tangent h hG) (angularCurrentSource_tangent h hV) hX₁ hY₁
      (fun F ↦ (hX F).trans (angularCurrentSource_test h hG F).symm)
      (fun F ↦ (hY F).trans (angularCurrentSource_test h hV F).symm)⟩

end YauGap.Geometry
