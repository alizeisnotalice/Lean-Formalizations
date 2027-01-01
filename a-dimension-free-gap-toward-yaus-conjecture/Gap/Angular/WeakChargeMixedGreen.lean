module

public import Gap.Angular.Lemma63Weak
public import Gap.Geometry.WeakAngularTimeIdentity
public import Gap.Angular.LocalChargeHeatSources

open MeasureTheory Filter Set InnerProductSpace
open scoped ContDiff InnerProductSpace Topology

@[expose] public noncomputable section

namespace YauGap.Geometry

open YauGap.Moving YauGap.Selection YauGap.Endpoint

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}

theorem weakChargeMixed_green_smooth_source (hn : 0 < n) (h : SmoothPair ρ A)
    {g : Amb n → ℝ} (hg : ContDiff ℝ ∞ g) (V : RoundDomain n) :
    let j := smoothAngularVolumeJet g hg
    weakChargeMixed h j.1 V = ⟪angularCurrentSource h j,roundH2Gradient V⟫_ℝ := by
  let j := smoothAngularVolumeJet g hg
  let S : Set (RoundDomain n) := {v | weakChargeMixed h j.1 v = ⟪angularCurrentSource h j,roundH2Gradient v⟫_ℝ}
  have hS : IsClosed S := isClosed_eq
    (continuous_const.inner (roundH2L A h.2.1.continuous).continuous)
    (continuous_const.inner roundH2Gradient.continuous)
  change V ∈ S
  apply closure_minimal _ hS (smoothRoundH2_denseRange (round_support n) V)
  rintro _ ⟨q,rfl⟩
  have hq : ContDiff ℝ ∞ q.val := q.property
  let v := smoothRoundH2 (round n) (round_support n) q.val hq
  have hG : j.1 =ᵐ[round n] g := (memLp_roundSupport (round_support n) hg.continuous).coeFn_toLp
  have hD : j.2 =ᵐ[round n] gradS g :=
    (memLp_roundSupport (round_support n) (contDiff_gradS hg).continuous).coeFn_toLp
  have hA := (angularVolumeJet_representatives h hG hD).2.2.2.1
  have hV : roundH2Gradient v =ᵐ[round n] gradS q.val :=
    (memLp_roundSupport (round_support n) (contDiff_roundGrad hq).continuous).coeFn_toLp
  change weakChargeMixed h j.1 v = ⟪angularCurrentSource h j,roundH2Gradient v⟫_ℝ
  rw [weakChargeMixed_smooth hn h hG hg hq,mixedEnergy_vectorPair h,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hA,hV] with x hx hy
  change ⟪chargeGradientSource ρ A g x,gradS q.val x⟫_ℝ =
    ⟪angularCurrentSource h j x,roundH2Gradient v x⟫_ℝ
  rw [hx,hy]
  rfl

/-- On a physical first-order charge, the weak mixed term in (A:12)
equals the actual weighted gradient-energy pairing. -/
theorem weakChargeMixed_green_HOne (hn : 0 < n) (h : SmoothPair ρ A)
    {g : Amb n → ℝ} {d : Amb n → Amb n} (hg : VolumeHOne g d) (V : RoundDomain n) :
    weakChargeMixed h (hg.1.toLp g) V =
      ∫ x, ⟪A x (d x),roundH2Gradient V x⟫_ℝ ∂weighted ρ := by
  let j := volumeHOneAngularJet hg
  let L (u : AngularVolumeJet n) := weakChargeMixed h u.1 V
  let R (u : AngularVolumeJet n) := ⟪angularCurrentSource h u,roundH2Gradient V⟫_ℝ
  have hL : Continuous L :=
    ((weakChargeLoad_continuous h).comp continuous_fst).inner continuous_const
  have hR : Continuous R := (angularCurrentSource_continuous h).inner continuous_const
  obtain ⟨G,hG,hJ⟩ := volumeHOneAngularJet_approximate hg
  have he : L j = R j := tendsto_nhds_unique
    ((hL.continuousAt.tendsto.comp hJ).congr (fun k ↦ weakChargeMixed_green_smooth_source hn h (hG k) V))
    (hR.continuousAt.tendsto.comp hJ)
  change L j = _
  rw [he]
  dsimp only [R]
  rw [weighted_integral_eq_mul h,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(volumeHOneAngularJet_representatives h hg).2.2.2.1] with x hx
  change ⟪angularCurrentSource h j x,roundH2Gradient V x⟫_ℝ =
    ρ x * ⟪A x (d x),roundH2Gradient V x⟫_ℝ
  rw [hx,real_inner_smul_left]

end YauGap.Geometry
