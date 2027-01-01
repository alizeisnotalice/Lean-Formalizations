module
public import Gap.Recovery.ActualM22TargetExact
public import Gap.Core.Comparison.CommonAngle
public import Gap.Recovery.ActualPhaseP31CommonAngleTarget

@[expose] public noncomputable section
namespace YauGap.Recovery
open Filter MeasureTheory Set Geometry Selection Endpoint Moving Heat Comparison Transfer InnerProductSpace
open scoped ENNReal ContDiff Topology InnerProductSpace

variable {n:ℕ}{ρ:Amb n→ℝ}{A:Amb n→End n}{s c C T D:ℝ}{hn:0<n}
  {p:RoundDensityBounds ρ}{h:SmoothPair ρ A}{ι:Type*}
  {X:CommonPhysicalSources hn p h s ι}{f:ℝ→Amb n→ℝ}

/-- The moving unrestricted target is paid by its actual mass at this
time, not by a fixed target residence estimate. -/
theorem actual_M22_angle_moving_at (m:CommonMask X c C T D f)
    {r t:ℝ}(hr:r∈Ioc 0 1)(ht:t∈Ioc 0 T)
    {W F:Amb n→ℝ}(hW:Charge W)(hLaw:raw (ρ*W)=X.law)(hF:Charge F):
    ENNReal.ofReal (RoundNormal.angularIHat n hn ρ A (r*t) (F∘radial n) ((W*f t)∘radial n))≤
      2*ENNReal.ofReal (RoundNormal.angularI n hn ρ A (r*t) (F∘radial n) ((W*f t)∘radial n))+
      ENNReal.ofReal (mixedFactor 1 (restrictedCoeff D C)*s)*raw (ρ*F) univ:=by
  let w:=ρ*W
  let g:=ρ*F
  have hw:Charge w:=(rho_charge p h).mul hW
  have hg:Charge g:=(rho_charge p h).mul hF
  have hq:Charge (w*f t):=hw.mul (m.mask t ht).charge
  have hq':Charge (W*f t):=hW.mul (m.mask t ht).charge
  obtain ⟨h₁,h₂⟩:=actual_pair hn p h (r*t) hF hq'
  rw [←h₁,←h₂,←mul_assoc ρ W (f t),
    pair_comm hn _ hg hq (exterior_obs hn h),pair_comm hn _ hg hq (tangent_obs hn h)]
  have hMain:=pair_replace_raw hn h (by norm_num:(0:ℝ)<1) (r*t) hq hg rfl
  rw [show (1+1:ℝ)=2 by norm_num,ENNReal.ofReal_ofNat] at hMain
  refine hMain.trans (add_le_add le_rfl ?_)
  rw [←lintegral_const]
  apply lintegral_mono_ae
  filter_upwards [raw_support g] with x hx
  have htu:2*t≤X.U:=(mul_le_mul_of_nonneg_left ht.2 (by norm_num)).trans m.hTU
  have hC:0<C:=m.hc.trans_le m.hcc
  have hsmall:C*Real.exp 1920000*(2^52:ℝ)*t^48≤1:=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.1.le ht.2 48) (by positivity)).trans m.small
  have hErr:=common_mask_fraction X m.hs m.hc m.hcc ht.1 htu hsmall (by norm_num:(0:ℝ)<1) hr hw hLaw (m.mask t ht) hx
  have hR:0≤mixedFactor 1 (restrictedCoeff D C)*s:=by
    have :=(m.mask t ht).hd
    have :=m.hs
    unfold mixedFactor restrictedCoeff
    positivity
  have hp:r^gainExponent≤1:=Real.rpow_le_one hr.1.le hr.2 (by unfold gainExponent;norm_num)
  have hExp:Real.exp (-(Comparison.rate*(distBand c C s X.scale t x)^2))≤1:=Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by unfold Comparison.rate;exact mul_nonneg (by unfold bandHeatExponent;norm_num) (sq_nonneg _)))
  refine hErr.trans (ENNReal.ofReal_le_ofReal ?_)
  exact (mul_le_of_le_one_right (mul_nonneg hR (Real.rpow_nonneg hr.1.le _)) hExp).trans (mul_le_of_le_one_right hR hp)

theorem actual_M22_target_mass_input {G:Amb n→ℝ}{dG:Amb n→Amb n}
    (Wg:Lp ℝ 2 (weighted ρ))(hWg:Wg=ᵐ[weighted ρ]G)
    (hG:VolumeHOne G dG){δ M:ℝ}(hδ:0<δ)(hs:0<s):
    let u:=(weightedGraphShift hn p h.1.continuous (mul_pos hδ hs)).symm Wg
    raw (ρ*actualM22Target u M) univ≤ENNReal.ofReal (‖Wg‖^2):=by
  intro u
  let τ:=weighted ρ
  let q:=actualM22Target u M
  let _ : IsProbabilityMeasure τ:=h.2.2.1.1
  have hq:=actualM22Target_charge u M
  have hMass:‖weightedH2Value p u‖^2≤‖Wg‖^2:=(weak_activation_resolvent_energy hn p h hs hδ Wg hWg hG).2.1
  have hV:weightedH2Value p u=ᵐ[τ](roundH2Value u):=p.volumeToWeighted_ae (roundH2Value u)
  have hL:(∫x,(roundH2Value u x)^2∂τ)=‖weightedH2Value p u‖^2:=by
    rw [hilbert_Lp_normSq]
    apply integral_congr_ae
    filter_upwards [hV] with x hx
    rw [hx]
    exact (sq_abs _).symm
  have hNorm:Integrable (fun x=>(roundH2Value u x)^2) τ:=
    ((Lp.memLp (roundH2Value u)).of_measure_le_smul ENNReal.ofReal_ne_top p.weighted_le).integrable_sq
  have hI:Integrable q τ:=Integrable.of_bound hq.meas.aestronglyMeasurable (M^2)
    (h.2.2.1.2.1.mono fun x _=>by
      change ‖min (M^2) ((roundH2Value u x)^2)‖≤M^2
      rw [Real.norm_of_nonneg (le_min (sq_nonneg _) (sq_nonneg _))]
      exact min_le_left _ _)
  have hLe:(∫x,q x∂τ)≤‖Wg‖^2:=(integral_mono hI hNorm (fun x=>min_le_right _ _)).trans (hL.trans_le hMass)
  rw [raw_mul (rho_charge p h) hq.meas]
  change (τ.withDensity (fun x=>ENNReal.ofReal (q x))) univ≤_
  rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,←ofReal_integral_eq_lintegral_ofReal hI
    (h.2.2.1.2.1.mono fun x _=>le_min (sq_nonneg _) (sq_nonneg _))]
  exact ENNReal.ofReal_le_ofReal hLe

end YauGap.Recovery
