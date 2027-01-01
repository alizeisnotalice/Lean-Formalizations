module
public import Gap.Selection.RankOneNativeJet

@[expose] public noncomputable section
open Filter MeasureTheory Set Function InnerProductSpace
open scoped Topology ContDiff InnerProductSpace ENNReal
namespace YauGap.RankOne

open YauGap.Geometry YauGap.Selection YauGap.Moving
variable {n : ℕ}

theorem nativeJetLp_congr_on_sphere (hn : 0 < n) (t : ℝ) {U V : SmoothTangent n}
    (hUV : ∀ x, ‖x‖ = Real.sqrt n → U.val x = V.val x) :
    nativeJetLp t U = nativeJetLp t V := by
  apply Lp.ext
  filter_upwards [nativeJetLp_ae t U,nativeJetLp_ae t V,round_support n] with x hu hv hx
  rw [hu,hv,nativeJet,nativeJet,hUV x hx]
  have hd := covD_eqOn_round hn (smoothTangent U).1 (smoothTangent V).1 hUV hx
  unfold derivative
  rw [hd]

theorem rankOneNativePrimitive_load (hn : 0 < n) {t L : ℝ} (ht : 0 < t) (hL : 0 ≤ L)
    {Y : rankThreeSobolevSpace n t} {R : Amb n → Amb n}
    (hR : ContDiff ℝ ∞ R) (hTR : Tangent R) (hLoad : RankThreeDistributionLoad Y (embed n ∘ R)) :
    rankOneNativeJet hn ht (rankThreeDistributionPrimitive hn ht hL Y) =
      nativeJetLp t ⟨primitive hn L R,primitive_smooth hn hL hR,primitive_tangent hn L hR.continuous hTR⟩ := by
  have hE : ContDiff ℝ ∞ (embed n ∘ R) := (embed n).toContinuousLinearMap.contDiff.comp hR
  rw [rankThreeDistributionPrimitive_load hn ht hL hE hLoad,rankOneNativeJet_eq]
  apply nativeJetLp_congr_on_sphere hn
  intro x hx
  change proj x (reduce n (rankThreeHeatPrimitiveSingle hn L (embed n ∘ R) x)) = primitive hn L R x
  rw [primitive_embed hn L R,Function.comp_apply,reduce_embed]
  exact tangent_eq (primitive_tangent hn L hR.continuous hTR x hx)

end YauGap.RankOne
