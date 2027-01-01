module
public import Gap.Recovery.ActualPhaseP31FixedJointProjectionRow
public import Gap.Core.Comparison.CommonAngle
public import Gap.Recovery.Section10.ActualM13UniformShape
@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Filter Set Geometry Endpoint Moving Selection Heat InnerProductSpace Transport Comparison Transfer
open scoped ENNReal ContDiff Topology InnerProductSpace NNReal
variable {n:ℕ}{ρ G:Amb n→ℝ}{A:Amb n→End n}{dG:Amb n→Amb n}
  {s c C T:ℝ}{hn:0<n}{p:RoundDensityBounds ρ}{pair:SmoothPair ρ A}
  {X:CommonPhysicalSources hn p pair s (ℕ×(ℕ×Bool))}{B:Transport.Range X c C T}
  {f:ℝ→ℝ}

def actualM22Target (u:RoundDomain n)(M:ℝ):Amb n→ℝ:=fun x=>min (M^2) ((roundH2Value u x)^2)

theorem actualM22Target_charge (u:RoundDomain n)(M:ℝ):Charge (actualM22Target u M):=by
  refine ⟨measurable_const.min ((Lp.stronglyMeasurable (roundH2Value u)).measurable.pow_const 2),⟨M^2,?_⟩,?_⟩
  · intro x hx
    rw [show actualM22Target u M x=min (M^2) ((roundH2Value u x)^2) from rfl,abs_of_nonneg (le_min (sq_nonneg _) (sq_nonneg _))]
    exact min_le_left _ _
  · intro x hx
    exact le_min (sq_nonneg _) (sq_nonneg _)

theorem actualM22Target_mass (Wg:Lp ℝ 2 (weighted ρ))(hWg:Wg=ᵐ[weighted ρ]G)
    (hG:VolumeHOne G dG){δ M:ℝ}(hδ:0<δ)(hs:0<s)(hM:0≤M)
    (hWG:∀ᵐx∂round n,(G x)^2≤M*X.weight x):
    let u:=(weightedGraphShift hn p pair.1.continuous (mul_pos hδ hs)).symm Wg
    raw (ρ*actualM22Target u M) univ≤ENNReal.ofReal (M*((X.law univ).toReal)):=by
  intro u
  let τ:=weighted ρ
  let q:=actualM22Target u M
  let _ : IsProbabilityMeasure τ:=pair.2.2.1.1
  have hq:=actualM22Target_charge u M
  have hMass:‖weightedH2Value p u‖^2≤‖Wg‖^2:=(weak_activation_resolvent_energy hn p pair hs hδ Wg hWg hG).2.1
  have hV:weightedH2Value p u=ᵐ[τ](roundH2Value u):=p.volumeToWeighted_ae (roundH2Value u)
  have hL:(∫x,(roundH2Value u x)^2∂τ)=‖weightedH2Value p u‖^2:=by
    have he := hilbert_Lp_normSq (weightedH2Value p u)
    rw [he]
    apply integral_congr_ae
    filter_upwards [hV] with x hx
    rw [hx]
    exact (sq_abs _).symm
  have hR:‖Wg‖^2=(∫x,(G x)^2∂τ):=by
    rw [hilbert_Lp_normSq]
    apply integral_congr_ae
    filter_upwards [hWg] with x hx
    rw [hx]
    exact sq_abs _
  have hR' := hMass.trans_eq hR
  rw [←hL] at hR'
  have hNorm:Integrable (fun x=>(roundH2Value u x)^2) τ:=
    ((Lp.memLp (roundH2Value u)).of_measure_le_smul ENNReal.ofReal_ne_top p.weighted_le).integrable_sq
  have hGint:Integrable (fun x=>(G x)^2) τ:=(hG.1.of_measure_le_smul ENNReal.ofReal_ne_top p.weighted_le).integrable_sq
  have hI:Integrable q τ:=Integrable.of_bound hq.meas.aestronglyMeasurable (M^2)
    (pair.2.2.1.2.1.mono fun x _=>by change ‖min (M^2) ((roundH2Value u x)^2)‖≤M^2
                                     rw [Real.norm_of_nonneg (le_min (sq_nonneg _) (sq_nonneg _))]
                                     exact min_le_left _ _)
  have hLe:(∫x,q x∂τ)≤M*((X.law univ).toReal):=by
    refine (integral_mono hI hNorm (fun x=>min_le_right _ _)).trans (hR'.trans ?_)
    rw [common_law_univ_eq_mass X hs,ENNReal.toReal_ofReal (integral_nonneg (X.weight_bounded hs.le).1),←integral_const_mul]
    exact integral_mono_ae hGint ((commonWeight_integrable X hs.le).const_mul M)
      ((Measure.absolutelyContinuous_of_le_smul p.weighted_le).ae_le hWG)
  rw [raw_mul (rho_charge p pair) hq.meas]
  change (τ.withDensity (fun x=>ENNReal.ofReal (q x))) univ≤_
  rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,←ofReal_integral_eq_lintegral_ofReal hI
    (pair.2.2.1.2.1.mono hq.pos)]
  exact ENNReal.ofReal_le_ofReal hLe

theorem actual_common_M22_square_mask (B:Transport.Range X c C T) (hf:ContDiff ℝ ∞ f)(hF:∀x,|f x|≤1)
    (hSupp:∀x∉Icc c C,f x=0):CommonMask X c C T 1 (commonScaleFactor X (f^2)):=by
  refine ⟨B.hs,B.hc,B.hcc,B.hT,B.hU,B.small,(commonScaleFactor_borel X B.hs (hf.pow 2)).1,?_⟩
  intro t ht
  apply common_scale_mask_at X B ht (hf.pow 2)
  · intro z
    exact ⟨sq_nonneg _,by simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg _) (hF z) 2⟩
  · intro z hz
    change f z^2=0
    rw [hSupp z hz,zero_pow (by norm_num)]
end YauGap.Recovery
