module

public import R17.AffineNormalize
public import R17.PrefixGlobalReceiver
public import R136.BVStrongApproximation
public import R17.MovingBall
public import R17.PotentialKernelBounds
public import R17.GridPacketWitness
public import R17.MarkovGradient
public import R17.AverageDerivative
public import R17.BallBandGradient

/-! ## R17.ActualGridPotential -/

@[expose] public section

namespace R17
open MeasureTheory Set Metric Filter Real Finset
open scoped ENNReal NNReal Topology Classical BigOperators Gradient
noncomputable section
set_option maxHeartbeats 2500000
variable {d:ℕ} [Nonempty (Fin d)]

lemma potentialPacketConstant_finite (d:ℕ) [Nonempty (Fin d)] (hd:1≤ d) (B L R D:ℝ):
    potentialPacketConstant d B L R D<⊤:=by
  unfold potentialPacketConstant
  have hsize:potentialSizeMomentConstant d B R<⊤:=by
    unfold potentialSizeMomentConstant
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.mul_lt_top
      (ENNReal.mul_lt_top (by simp) measure_ball_lt_top) ENNReal.ofReal_lt_top)
  have hpow:0≤1/potentialExponent d:=by have H:=potentialExponent_gt_one hd;positivity
  exact max_lt_iff.mpr ⟨ENNReal.rpow_lt_top_of_nonneg hpow hsize.ne,
    ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg hpow (potentialMomentConstant_finite d B L R).ne)
      ENNReal.ofReal_lt_top⟩

def gridPotentialConstant (d:ℕ) (L:ℝ):ℝ≥0∞:=
  potentialPacketConstant d (bumpNormConstant d 1) (bumpNormConstant d 1)
      ((d:ℝ)*(L+2)+4) (d:ℝ)

/-- Source normalized local potential estimate on the actual affine
rescaling of a smooth input and all actual coordinate cancellation
packets. Exact finite support and boundedness, physical Jacobian,
and zero-mass support gain are verified in the real grid. -/
theorem actualGrid_normalizedPotential {g:X d→ℝ} (hg:ContDiff ℝ 1 g) (hgc:HasCompactSupport g)
    {s₀:ℝ} (hs:0< s₀) (M k:ℕ) (S:Finset (LatticeIndex d M))
    (hbox:∀y,gradient g y≠0→∀i,|y i|≤ s₀*(M:ℝ))
    (c:X d) {L:ℝ} (hL:0≤ L) (hd:1≤ d)
    (hS:∀q∈S,∀i,|gridCenter (physicalScale s₀ k) q.1 i-c i|≤ L*physicalScale s₀ k)
    (hpart:∀y∈closedBall c (3*physicalScale s₀ k),∑q∈S,tensorHat (physicalScale s₀ k) q.1 y=1):
    let s:=physicalScale s₀ k
    let G:=normalizedInput c s g
    let C:=∫z,normalizedBump 1 z*G z ∂volume
    realMomentNorm (volume.restrict (closedBall (0:X d) 3)) (potentialExponent d) (fun x=>G x-C)≤
      gridPotentialConstant d L * ENNReal.ofReal ((s*(s^d)⁻¹)*
        ∑i:Fin d,∑j:GridPacketIndex d M k,errorCost (localErrorWitness
          (((hg.continuous_fderiv (by norm_num)).clm_apply continuous_const).measurable :
            Measurable (fun y=>fderiv ℝ g y (EuclideanSpace.single i 1)))
          (scalar_directional_integrable hg hgc (EuclideanSpace.single i 1)) hs M k S (fun _=>false) j)):=by
  let s:=physicalScale s₀ k
  have hs':0< s:=physicalScale_pos hs k
  let G:=normalizedInput c s g
  let ψ:=normalizedBump (d:=d) 1
  let b:=bumpNormConstant d 1
  let K:ℝ≥0:=⟨b,inv_nonneg.mpr (rawBump_integral_pos (d:=d) (by norm_num:(0:ℝ)<1)).le⟩
  let R:ℝ:=(d:ℝ)*(L+2)+4
  let U:=closedBall (0:X d) 3
  let f:=fun i:Fin d=>fun y=>fderiv ℝ g y (EuclideanSpace.single i 1)
  let hf:∀i,Measurable (f i):=fun i=>((hg.continuous_fderiv (by norm_num)).clm_apply continuous_const).measurable
  let hI:∀i,Integrable (f i) volume:=fun i=>scalar_directional_integrable hg hgc _
  let good:LatticeIndex d M→Bool:=fun _=>false
  let β:=fun i (j:GridPacketIndex d M k)=>localErrorPacket (hf i) (hI i) hs M k S good j
  let E:=fun i j=>localErrorWitness (hf i) (hI i) hs M k S good j
  let β':=fun i j=>affineDensity c s (β i j)
  let E':∀i j,DensityError (β' i j) (d:ℝ):=fun i j=>affineDensityError hs' (E i j) c
  have hψ:=normalizedBump_properties (d:=d) (by norm_num:(0:ℝ)<1)
  have hLip:LipschitzWith K ψ:=normalizedBump_uniform_lipschitz (by norm_num)
  have hb:0≤ b:=K.coe_nonneg
  have hψB:∀z,|ψ z|≤ b:=fun z=>by simpa [ψ,b,Real.norm_eq_abs] using normalizedBump_uniform_bound (by norm_num:(0:ℝ)<1) z
  have hR:3≤ R:=by unfold R; nlinarith [show 0≤(d:ℝ) from Nat.cast_nonneg _,mul_nonneg (Nat.cast_nonneg d) hL]
  have hψU:Function.support ψ⊆U:=hψ.2.2.2.2.1.trans (ball_subset_closedBall.trans (closedBall_subset_closedBall (by norm_num)))
  have hψS:tsupport ψ⊆closedBall 0 R:=closure_minimal (hψU.trans (closedBall_subset_closedBall hR)) isClosed_closedBall
  have hm:∀i j,Measurable (β' i j):=fun i j=>affineDensity_measurable
    (localErrorPacket_measurable (hf i) (hI i) hs M k S good j) c s
  obtain ⟨T,hT,hTb⟩:=contDiff_derivative_bounded hg hgc
  have hβB:∀i j x,|β' i j x|≤ s*T:=by
    intro i j x
    change |s*β i j (c+s • x)|≤ s*T
    rw [abs_mul,abs_of_pos hs']
    apply mul_le_mul_of_nonneg_left _ hs'.le
    have H:=localErrorPacket_abs_bound (hf i) (hI i) hs M k S good
      (scalar_directional_box hbox (EuclideanSpace.single i 1)) j (c+s • x)
    refine H.trans ?_
    unfold f
    rw [←Real.norm_eq_abs]
    refine ((fderiv ℝ g (c+s • x)).le_opNorm (EuclideanSpace.single i 1)).trans ?_
    rw [PiLp.norm_single,norm_one,mul_one]
    exact hTb _
  have hβS:∀i j,Function.support (β' i j)⊆closedBall 0 R:=by
    intro i j x hx
    have hx':c+s • x∈Function.support (β i j):=by
      intro H
      exact hx (by change s*β i j (c+s • x)=0;rw [H,mul_zero])
    have H:=localErrorPacket_receiver_support (hf i) (hI i) hs M k S good c hL hS j _ hx'
    have Hx:∀l:Fin d,|x l|≤ L+2:=by
      intro l
      have H1:=H l
      change |c l+s*x l-c l|≤(L+2)*s at H1
      rw [show c l+s*x l-c l=s*x l by ring,abs_mul,abs_of_pos hs'] at H1
      apply (mul_le_mul_iff_of_pos_left hs').mp
      linarith only [H1]
    rw [mem_closedBall,dist_zero_right]
    refine (euclidean_norm_le_coord_sum x).trans ?_
    refine (sum_le_sum (fun i _=>Hx i)).trans ?_
    simp [R,nsmul_eq_mul]
    ring_nf
    norm_num
  have Hdec:∀x∈U,∀i,fderiv ℝ G x (EuclideanSpace.single i 1)=∑j,β' i j x:=by
    intro x hx i
    have hx':c+s • x∈closedBall c (3*s):=by
      rw [mem_closedBall,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg hs'.le,mul_comm s]
      exact mul_le_mul_of_nonneg_right (by simpa [U] using hx) hs'.le
    have H:=localGrid_packet_identity (hf i) (hI i) hs M k S good
      (scalar_directional_box hbox (EuclideanSpace.single i 1)) (c+s • x) (hpart _ hx')
    rw [localPositive_false] at H
    simp only [zero_add] at H
    change fderiv ℝ (normalizedInput c s g) x _=_
    rw [normalizedInput_fderiv hg c x hs',_root_.smul_apply,smul_eq_mul]
    change s*f i (c+s • x)=∑j,s*β i j (c+s • x)
    rw [H,mul_sum]
  have H:=potentialGrid_assembly (normalizedInput_contDiff hg c s) (normalizedInput_compact hgc c hs')
    hLip hψ.2.2.2.1 hψ.2.2.1 hb (by linarith : 0< R) (Nat.cast_nonneg d)
    hψS hψB (convex_closedBall (0:X d) 3) measurableSet_closedBall hψU (closedBall_subset_closedBall hR)
    β' hm hβS (fun _ _=>s*T) (fun _ _=>mul_nonneg hs'.le hT) hβB E' Hdec hd
  refine H.trans_eq ?_
  change (∑i:Fin d,∑j:GridPacketIndex d M k,gridPotentialConstant d L*
      ENNReal.ofReal (errorCost (affineDensityError hs' (E i j) c)))=_
  simp_rw [affineDensityError_cost]
  have he:∀i j,0≤ errorCost (E i j):=fun i j=>mul_nonneg (Real.sqrt_nonneg _) (integral_nonneg fun _=>abs_nonneg _)
  have hscale:0≤ s*(s^d)⁻¹:=mul_nonneg hs'.le (inv_nonneg.mpr (pow_nonneg hs'.le _))
  have HS:∀i:Fin d,(∑j:GridPacketIndex d M k,ENNReal.ofReal ((s*(s^d)⁻¹)*errorCost (E i j)))=
      ENNReal.ofReal ((s*(s^d)⁻¹)*∑j,errorCost (E i j)):=by
    intro i
    rw [←ENNReal.ofReal_sum_of_nonneg (fun j _=>mul_nonneg hscale (he i j)),←mul_sum]
  simp_rw [←mul_sum,HS]
  rw [←ENNReal.ofReal_sum_of_nonneg (fun i _=>mul_nonneg hscale (sum_nonneg fun j _=>he i j)),←mul_sum]

end
end R17

end

/-! ## R17.ActualMaxTail -/

@[expose] public section

namespace R17
open MeasureTheory Set Metric Real Filter
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1600000
variable {d:ℕ} [Nonempty (Fin d)]

def maxReal (α:ℝ) (f:X d→ℝ) (x:X d):ℝ :=
  (R136.posMax α (fun z=>ENNReal.ofReal (f z)) x).toReal

def highPart (f:X d→ℝ) (t:ℝ):X d→ℝ≥0∞ :=
  {x:X d|t/2< f x}.indicator (fun x=>ENNReal.ofReal (f x))

lemma posBallAvg_const (c:ℝ≥0∞) (x:X d) {r:ℝ} (hr:0< r):
    R136.posBallAvg (fun _=>c) x r=c := by
  unfold R136.posBallAvg
  rw [lintegral_const,Measure.restrict_apply_univ,ENNReal.mul_div_cancel_right]
  · exact (measure_ball_pos volume x hr).ne'
  · exact measure_ball_lt_top.ne

/-- A genuine actual maximal tail is controlled by the high part of
the input, with the low part's bounded average accounted for explicitly. -/
theorem actualMax_truncated_level_subset {f:X d→ℝ} {α t:ℝ}
    (hα:0≤α) (ht:0< t):
    {x:X d|t < maxReal α f x}⊆
      {x:X d|ENNReal.ofReal (t/2)< R136.posMax α (highPart f t) x} := by
  intro x hx
  have htop:R136.posMax α (fun z=>ENNReal.ofReal (f z)) x≠⊤:=by
    intro H
    dsimp [maxReal] at hx
    rw [H,ENNReal.toReal_top] at hx
    exact (not_lt_of_ge ht.le) hx
  have H : ENNReal.ofReal t< R136.posMax α (fun z=>ENNReal.ofReal (f z)) x :=
    (ENNReal.ofReal_lt_iff_lt_toReal ht.le htop).mpr hx
  obtain ⟨r,hr,y,hxy,havg⟩:=R136.posMax_witness H
  have hpoint (z:X d):ENNReal.ofReal (f z)≤ ENNReal.ofReal (t/2)+highPart f t z:=by
    unfold highPart
    by_cases hz:t/2< f z
    · rw [indicator_of_mem (show z∈{x:X d|t/2< f x} from hz)]
      exact le_add_left (le_refl _)
    · rw [indicator_of_notMem (show z∉{x:X d|t/2< f x} from hz),add_zero]
      exact ENNReal.ofReal_le_ofReal (le_of_not_gt hz)
  have havg2 := R136.posBallAvg_mono y r hpoint
  rw [R136.posBallAvg_add _ _ measurable_const,posBallAvg_const _ y hr] at havg2
  have hlt : ENNReal.ofReal (t/2)< R136.posBallAvg (highPart f t) y r := by
    apply lt_of_not_ge
    intro hn
    have H':ENNReal.ofReal t< ENNReal.ofReal (t/2)+ENNReal.ofReal (t/2):=
      (havg.trans_le havg2).trans_le (add_le_add_right hn _)
    rw [←ENNReal.ofReal_add (by positivity) (by positivity),show t/2+t/2=t by ring] at H'
    exact (lt_irrefl _ H')
  exact hlt.trans_le (R136.posAvg_le_max hr hxy)

theorem actualMax_tail_bound {f:X d→ℝ} (hf:Measurable f) (hfi:Integrable f volume)
    (hfn:∀x,0≤ f x) {α:ℝ} (hα:0≤α) {t:ℝ} (ht:0< t):
    volume {x:X d|t < maxReal α f x}≤
      ENNReal.ofReal ((2*((1+α)^d)*(3:ℝ)^d)/t)*
        (∫⁻x in {x|t/2< f x}, ENNReal.ofReal (f x) ∂volume) := by
  have hd:0< d:=by
    obtain ⟨i⟩:=‹Nonempty (Fin d)›
    exact Nat.zero_lt_of_lt i.is_lt
  have hGfin:(∫⁻ z,ENNReal.ofReal (f z) ∂volume)≠⊤:=by
    rw [←ofReal_integral_eq_lintegral_ofReal hfi (Eventually.of_forall hfn)]
    exact ENNReal.ofReal_ne_top
  have hHfin:(∫⁻ z,highPart f t z ∂volume)≠⊤:=ne_top_of_le_ne_top hGfin
    (lintegral_mono (fun z=>by
      unfold highPart
      by_cases hz:t/2< f z
      · rw [indicator_of_mem (show z∈{x:X d|t/2< f x} from hz)]
      · rw [indicator_of_notMem (show z∉{x:X d|t/2< f x} from hz)]
        exact zero_le))
  have Hweak := R136.aperture_weak_11 hd hα (highPart f t) hHfin
    (ENNReal.ofReal_pos.mpr (by positivity : 0< t/2)) ENNReal.ofReal_ne_top
  have H := (measure_mono (actualMax_truncated_level_subset (f:=f) hα ht)).trans Hweak
  have hEq : (∫⁻z,highPart f t z ∂volume) =
      ∫⁻x in {x|t/2< f x},ENNReal.ofReal (f x) ∂volume := by
    unfold highPart
    exact lintegral_indicator (show MeasurableSet {x:X d|t/2< f x} from measurableSet_lt measurable_const hf) _
  rw [hEq] at H
  refine H.trans_eq ?_
  have he : (2*((1+α)^d)*(3:ℝ)^d)/t=((1+α)^d*(3:ℝ)^d)/(t/2):=by ring
  rw [he,ENNReal.ofReal_div_of_pos (by positivity:t/2>0),
    ENNReal.ofReal_mul (pow_nonneg (by linarith :0≤1+α) _),
    ENNReal.ofReal_pow (by norm_num:0≤(3:ℝ))]
  simp only [ENNReal.ofReal_ofNat,div_eq_mul_inv]
  ac_rfl

end
end R17

end

/-! ## R17.ActualStrongMax -/

@[expose] public section

namespace R17
open MeasureTheory Set Metric Real
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1200000
variable {d:ℕ} [Nonempty (Fin d)]

/-- Actual strong L^p moment bound for the real representative of the
continuum aperture Hardy–Littlewood maximal operator on every
integrable measurable nonnegative real input, p>1. The proof uses the
genuine verified Vitali weak (1,1), actual high-part truncation and
the layer cake/Tonelli receiver. No abstract strong-type assumption. -/
theorem actual_maximal_strong_rpow {f:X d→ℝ} (hf:Measurable f)
    (hfi:Integrable f volume) (hfn:∀x,0≤ f x)
    {α p:ℝ} (hα:0≤α) (hp:1< p) :
    (∫⁻x,ENNReal.ofReal ((maxReal α f x)^p) ∂volume)≤
      ENNReal.ofReal ((2*((1+α)^d)*(3:ℝ)^d)*p*(2:ℝ)^(p-1)/(p-1))*
        ∫⁻x,ENNReal.ofReal (f x^p) ∂volume := by
  have hm : Measurable (maxReal α f) :=
    (R136.posMax_measurable hα (fun z=>ENNReal.ofReal (f z))).ennreal_toReal
  exact strong_from_truncated_tail hf hm hfn (fun _=>ENNReal.toReal_nonneg)
    hp (by positivity) (fun t ht=>actualMax_tail_bound hf hfi hfn hα ht)

end
end R17

end

/-! ## R17.MaximalOscillation -/

@[expose] public section

namespace R17
open MeasureTheory Set Real Filter Metric
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 1800000
variable {d:ℕ} [Nonempty (Fin d)]

/-- The actual maximal function of a bounded input is globally finite;
no exceptional points need to be introduced in the band comparison. -/
lemma posMax_bounded {f:X d→ℝ} {B:ℝ} (hB:0≤ B) (hf:∀z,f z≤ B)
    (α:ℝ) (x:X d):
    R136.posMax α (fun z=>ENNReal.ofReal (f z)) x≤ ENNReal.ofReal B := by
  unfold R136.posMax R136.posApertureAvg
  apply iSup_le
  intro r
  apply iSup_le
  intro y
  split_ifs with hr
  · exact (R136.posBallAvg_mono y r (fun z=>ENNReal.ofReal_le_ofReal (hf z))).trans_eq
      (posBallAvg_const _ _ hr.1)
  · exact zero_le

/-- Actual signed average after subtracting a constant, controlled by
the positive aperture maximal function of the local absolute deviation.
The ball is required to lie in the actual geometric receiver U. -/
theorem unitAvg_local_abs_le_max {g:X d→ℝ} (hg:Continuous g)
    {U:Set (X d)} (hUm:MeasurableSet U) (c₀:ℝ)
    {B:ℝ} (hB:0≤ B) (hb:∀z∈U,|g z-c₀|≤ B)
    {α r:ℝ} {x y:X d} (hr:0< r) (hxy:dist y x≤α*r)
    (hball:ball y r⊆U) :
    |unitAvg g y r-c₀|≤ maxReal α (U.indicator (fun z=>|g z-c₀|)) x := by
  let f:=U.indicator fun z=>|g z-c₀|
  have hf0:∀z,0≤ f z:=fun z=>indicator_nonneg (fun _ _=>abs_nonneg _) z
  have hfb:∀z,f z≤ B:=by
    intro z
    by_cases hz:z∈U
    · exact (indicator_of_mem hz _).trans_le (hb z hz)
    · exact (indicator_of_notMem hz _).trans_le hB
  have htop:(R136.posMax α (fun z=>ENNReal.ofReal (f z)) x)≠⊤:=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (posMax_bounded hB hfb α x)
  have hfi:IntegrableOn g (ball y r) volume :=
    hg.continuousOn.integrableOn_compact (isCompact_closedBall y r) |>.mono_set ball_subset_closedBall
  have hI:IntegrableOn (fun z=>g z-c₀) (ball y r) volume:=
    hfi.sub (integrableOn_const measure_ball_lt_top.ne)
  have hV:0<(volume (ball y r)).toReal:=ENNReal.toReal_pos (measure_ball_pos volume y hr).ne' measure_ball_lt_top.ne
  have he:unitAvg g y r-c₀=(∫z in ball y r,g z-c₀ ∂volume)/(volume (ball y r)).toReal:=by
    rw [unitAvg_eq_ballAvg g y hr]
    unfold R136.ballAvg
    rw [integral_sub hfi (integrableOn_const measure_ball_lt_top.ne),setIntegral_const,Measure.real_def,smul_eq_mul]
    field_simp [hV.ne']
  rw [he,abs_div,abs_of_pos hV]
  have H1:=div_le_div_of_nonneg_right (norm_integral_le_integral_norm (fun z=>g z-c₀)
      (μ:=volume.restrict (ball y r))) hV.le
  simp only [Real.norm_eq_abs] at H1
  refine H1.trans ?_
  have H2 : ∫⁻z in ball y r,ENNReal.ofReal (f z) ∂volume=
      ENNReal.ofReal (∫z in ball y r,|g z-c₀| ∂volume):=by
    rw [ofReal_integral_eq_lintegral_ofReal hI.abs (Eventually.of_forall fun _=>abs_nonneg _)]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
    rw [show f z=|g z-c₀| from indicator_of_mem (hball hz) _]
  have H3 : ENNReal.ofReal ((∫z in ball y r,|g z-c₀| ∂volume)/(volume (ball y r)).toReal)≤
      R136.posMax α (fun z=>ENNReal.ofReal (f z)) x:=by
    refine (le_of_eq ?_).trans (R136.posAvg_le_max hr hxy)
    unfold R136.posBallAvg
    rw [ENNReal.ofReal_div_of_pos hV,ENNReal.ofReal_toReal measure_ball_lt_top.ne,H2]
  exact (ENNReal.ofReal_le_iff_le_toReal htop).mp H3

/-- Actual maximizing radius and center lie in the finite band, so the
same local positive maximal function controls the whole signed band. -/
theorem signedBand_local_abs_le_max {g:X d→ℝ} (hg:Continuous g)
    {U:Set (X d)} (hUm:MeasurableSet U) (c₀:ℝ)
    {B:ℝ} (hB:0≤ B) (hb:∀z∈U,|g z-c₀|≤ B)
    {α:ℝ} (hα:0≤α) {J:Set ℝ} (hJ:IsCompact J) (hJn:J.Nonempty)
    (hJpos:∀r∈J,0< r) (x:X d)
    (hball:∀r∈J,∀y:X d,dist y x≤α*r→ball y r⊆U) :
    |signedBand J α g x-c₀|≤ maxReal α (U.indicator (fun z=>|g z-c₀|)) x := by
  obtain ⟨p,hp,he⟩:=band_exists_maximizer g hg hJ hJn hα x
  have hr:0< p.1:=hJpos p.1 hp.1
  have hxy:dist (x-p.1 • p.2) x≤α*p.1 := by
    have hv:‖p.2‖≤α:=by simpa using hp.2
    rw [dist_eq_norm,sub_sub_cancel_left,norm_neg,norm_smul,Real.norm_of_nonneg hr.le,mul_comm α]
    exact mul_le_mul_of_nonneg_left hv hr.le
  rw [he,bandValue]
  exact unitAvg_local_abs_le_max hg hUm c₀ hB hb hr hxy (hball p.1 hp.1 _ hxy)

end
end R17

end
/-! ## R17.OscillationMoment -/

@[expose] public section

namespace R17
open MeasureTheory Set Real Filter Metric
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 2000000
variable {d:ℕ} [Nonempty (Fin d)]

def maximalStrongConstant (d:ℕ) (α p:ℝ):ℝ≥0∞ :=
    ENNReal.ofReal ((2*((1+α)^d)*(3:ℝ)^d)*p*(2:ℝ)^(p-1)/(p-1))

theorem actual_maximal_LpNorm {f:X d→ℝ} (hf:Measurable f)
    (hfi:Integrable f volume) (hfn:∀x,0≤ f x) {α p:ℝ} (hα:0≤α) (hp:1< p):
    realMomentNorm volume p (maxReal α f)≤
      (maximalStrongConstant d α p)^(1/p)*realMomentNorm volume p f := by
  have hp0:0< p:=(by norm_num:(0:ℝ)<1).trans hp
  unfold realMomentNorm maximalStrongConstant
  have hm0:∀x,0≤ maxReal α f x:=fun _=>ENNReal.toReal_nonneg
  simp_rw [abs_of_nonneg (hfn _),abs_of_nonneg (hm0 _)]
  have h:=ENNReal.rpow_le_rpow (actual_maximal_strong_rpow hf hfi hfn hα hp) (show 0≤1/p by positivity)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (show 0≤1/p by positivity)] at h
  exact h

lemma localHolder_norm {Q:Set (X d)} {f:X d→ℝ} (hf:Measurable f) (hfn:∀x,0≤ f x)
    {p:ℝ} (hp:1< p):
    (∫⁻ x in Q,ENNReal.ofReal (f x) ∂volume)≤
      volume Q^((p-1)/p)*realMomentNorm (volume.restrict Q) p f := by
  have hp0:0< p:=(by norm_num:(0:ℝ)<1).trans hp
  have h:=finite_measure_moment_holder (volume.restrict Q) hf.ennreal_ofReal.aemeasurable hp
  rw [Measure.restrict_apply_univ] at h
  have H:=ENNReal.rpow_le_rpow h (show 0≤1/p by positivity)
  rw [←ENNReal.rpow_mul,show p*(1/p)=1 by field_simp,ENNReal.rpow_one,
    ENNReal.mul_rpow_of_nonneg _ _ (show 0≤1/p by positivity),←ENNReal.rpow_mul,
    show (p-1)*(1/p)=(p-1)/p by ring] at H
  unfold realMomentNorm
  simp_rw [abs_of_nonneg (hfn _),←ENNReal.ofReal_rpow_of_nonneg (hfn _) hp0.le]
  exact H

/-- Local oscillation budget from the actual positive aperture maximal
operator. v need only be a true pointwise oscillation envelope on Q;
the right side keeps the actual finite-volume Holder factor. -/
theorem maximal_local_oscillation_bound {Q:Set (X d)} (hQ:MeasurableSet Q)
    {f v:X d→ℝ} (hf:Measurable f) (hfi:Integrable f volume) (hfn:∀x,0≤ f x)
    {α p A:ℝ} (hα:0≤α) (hp:1< p) (hA:0≤ A)
    (hv:∀x∈Q,v x≤ A*maxReal α f x) :
    (∫⁻ x in Q,ENNReal.ofReal (v x) ∂volume)≤
      ENNReal.ofReal A*volume Q^((p-1)/p)*(maximalStrongConstant d α p)^(1/p)*realMomentNorm volume p f := by
  have hm:Measurable (maxReal α f):=(R136.posMax_measurable hα _).ennreal_toReal
  have H := lintegral_mono_ae (((ae_restrict_iff' hQ).mpr
    (Eventually.of_forall fun x hx=>(ENNReal.ofReal_le_ofReal (hv x hx)).trans_eq
      (ENNReal.ofReal_mul hA))):∀ᵐ x∂(volume:Measure (X d)).restrict Q,
        ENNReal.ofReal (v x)≤ ENNReal.ofReal A*ENNReal.ofReal (maxReal α f x))
  rw [lintegral_const_mul _ hm.ennreal_ofReal] at H
  have H1:=localHolder_norm hm (fun _=>ENNReal.toReal_nonneg) (Q:=Q) hp
  have H2:realMomentNorm (volume.restrict Q) p (maxReal α f)≤ realMomentNorm volume p (maxReal α f):=
    ENNReal.rpow_le_rpow (lintegral_mono' Measure.restrict_le_self (fun _=>le_rfl))
      (show 0≤1/p from div_nonneg zero_le_one (by linarith))
  have H3:=actual_maximal_LpNorm hf hfi hfn hα hp
  refine H.trans (mul_le_mul_right (H1.trans (mul_le_mul_right (H2.trans H3) _)) _ |>.trans_eq ?_)
  ac_rfl

lemma indicator_abs_norm_eq {U:Set (X d)} (hU:MeasurableSet U) (g:X d→ℝ) (c:ℝ)
    {p:ℝ} (hp:0< p):
    realMomentNorm volume p (U.indicator (fun y=>|g y-c|))=
      realMomentNorm (volume.restrict U) p (fun y=>g y-c) := by
  unfold realMomentNorm
  congr 1
  rw [←lintegral_indicator hU]
  apply lintegral_congr
  intro x
  by_cases hx:x∈U
  · rw [indicator_of_mem hx,indicator_of_mem hx,abs_abs]
  · rw [indicator_of_notMem hx,indicator_of_notMem hx,abs_zero,Real.zero_rpow hp.ne',ENNReal.ofReal_zero]

/-- Localized maximal oscillation sends the exact potential norm
estimate directly into the source's L1 oscillation budget. -/
theorem potential_to_maximal_oscillation {Q U:Set (X d)} (hQ:MeasurableSet Q) (hU:MeasurableSet U)
    {g v:X d→ℝ} (hg:Measurable g) (c:ℝ)
    (hI:Integrable (U.indicator (fun x=>|g x-c|)) volume)
    {α p A:ℝ} (hα:0≤α) (hp:1< p) (hA:0≤ A)
    (hv:∀x∈Q,v x≤ A*maxReal α (U.indicator (fun y=>|g y-c|)) x)
    (E:ℝ≥0∞) (hE:realMomentNorm (volume.restrict U) p (fun x=>g x-c)≤ E) :
    (∫⁻ x in Q,ENNReal.ofReal (v x) ∂volume)≤
      ENNReal.ofReal A*volume Q^((p-1)/p)*(maximalStrongConstant d α p)^(1/p)*E := by
  have H:=maximal_local_oscillation_bound hQ ((hg.sub measurable_const).abs.indicator hU) hI
    (fun x=>indicator_nonneg (fun _ _=>abs_nonneg _) x) hα hp hA hv
  have he : (fun x=>|(g - (fun _ : X d=>c)) x|) = (fun x=>|g x-c|) := by funext x; simp only [Pi.sub_apply]
  rw [he,indicator_abs_norm_eq hU g c (by linarith:0< p)] at H
  exact H.trans (mul_le_mul_right hE _)

end
end R17

end

/-! ## R17.OscillationSamples -/

@[expose] public section

namespace R17
open MeasureTheory Set Real Filter Metric
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 1500000
variable {d:ℕ} [Nonempty (Fin d)]

/-- Fixed probability bump average in an actual ball, with density
bounded by C times normalized Lebesgue. Its centered/subtracted value
is controlled by the same local maximal operator as the signed bands. -/
theorem weightedSample_local_abs_le_max {g q:X d→ℝ} (hg:Continuous g)
    (hq:Measurable q) (hqi:Integrable q volume)
    (hqn:∀z,0≤ q z) (hqm:∫z,q z ∂volume=1)
    {U:Set (X d)} (hUm:MeasurableSet U) (c₀:ℝ)
    {B C:ℝ} (hB:0≤ B) (hb:∀z∈U,|g z-c₀|≤ B)
    (hC:0≤ C) {α r:ℝ} {x y:X d} (hr:0< r) (hxy:dist y x≤α*r)
    (hball:ball y r⊆U) (hqS:Function.support q⊆ball y r)
    (hqb:∀z,q z≤ C/(volume (ball y r)).toReal):
    |(∫z,q z*g z ∂volume)-c₀|≤ C*maxReal α (U.indicator (fun z=>|g z-c₀|)) x := by
  let f:=U.indicator fun z=>|g z-c₀|
  have hf0:∀z,0≤ f z:=fun z=>indicator_nonneg (fun _ _=>abs_nonneg _) z
  have hfb:∀z,f z≤ B:=by
    intro z
    by_cases hz:z∈U
    · exact (indicator_of_mem hz _).trans_le (hb z hz)
    · exact (indicator_of_notMem hz _).trans_le hB
  have htop:(R136.posMax α (fun z=>ENNReal.ofReal (f z)) x)≠⊤:=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (posMax_bounded hB hfb α x)
  have hV:0<(volume (ball y r)).toReal:=ENNReal.toReal_pos (measure_ball_pos volume y hr).ne' measure_ball_lt_top.ne
  have hI:Integrable (fun z=>q z*(g z-c₀)) volume:=by
    apply (hqi.const_mul B).mono' (hq.mul (hg.measurable.sub measurable_const)).aestronglyMeasurable
    apply Eventually.of_forall
    intro z
    simp only [Pi.mul_apply,Pi.sub_apply]
    by_cases hz:q z=0
    · simp [hz]
    · rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (hqn z)]
      exact (mul_le_mul_of_nonneg_left (hb z (hball (hqS hz))) (hqn z)).trans_eq (mul_comm _ _)
  have hqg:Integrable (fun z=>q z*g z) volume:=by
    convert hI.add (hqi.mul_const c₀) using 1
    funext z
    change q z*g z=q z*(g z-c₀)+q z*c₀
    ring
  have he:(∫z,q z*(g z-c₀) ∂volume)=(∫z,q z*g z ∂volume)-c₀:=by
    simp_rw [mul_sub]
    rw [integral_sub hqg (hqi.mul_const _),integral_mul_const,hqm,one_mul]
  rw [←he]
  have hIball:IntegrableOn (fun z=>|g z-c₀|) (ball y r) volume :=
    (hg.sub continuous_const).abs.continuousOn.integrableOn_compact (isCompact_closedBall y r) |>.mono_set ball_subset_closedBall
  have hdom:∀z,‖q z*(g z-c₀)‖≤(ball y r).indicator (fun z=>C/(volume (ball y r)).toReal*|g z-c₀|) z:=by
    intro z
    by_cases hz:z∈ball y r
    · rw [indicator_of_mem hz,Real.norm_eq_abs,abs_mul,abs_of_nonneg (hqn z)]
      exact mul_le_mul_of_nonneg_right (hqb z) (abs_nonneg _)
    · have hq0:q z=0:=by
        exact not_not.mp (fun hne=>hz (hqS hne))
      simp [hq0,indicator_of_notMem hz]
  have hII:Integrable ((ball y r).indicator (fun z=>C/(volume (ball y r)).toReal*|g z-c₀|)) volume:=by
    rw [integrable_indicator_iff measurableSet_ball]
    exact hIball.const_mul _
  have H:|(∫z,q z*(g z-c₀) ∂volume)|≤
      C*((∫z in ball y r,|g z-c₀| ∂volume)/(volume (ball y r)).toReal):=by
    rw [←Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ((integral_mono hI.norm hII hdom).trans_eq ?_)
    rw [integral_indicator measurableSet_ball,integral_const_mul]
    ring
  refine H.trans (mul_le_mul_of_nonneg_left ?_ hC)
  have H2 : ∫⁻z in ball y r,ENNReal.ofReal (f z) ∂volume=
      ENNReal.ofReal (∫z in ball y r,|g z-c₀| ∂volume):=by
    rw [ofReal_integral_eq_lintegral_ofReal hIball (Eventually.of_forall fun _=>abs_nonneg _)]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
    rw [show f z=|g z-c₀| from indicator_of_mem (hball hz) _]
  have H3 : ENNReal.ofReal ((∫z in ball y r,|g z-c₀| ∂volume)/(volume (ball y r)).toReal)≤
      R136.posMax α (fun z=>ENNReal.ofReal (f z)) x:=by
    refine (le_of_eq ?_).trans (R136.posAvg_le_max hr hxy)
    unfold R136.posBallAvg
    rw [ENNReal.ofReal_div_of_pos hV,ENNReal.ofReal_toReal measure_ball_lt_top.ne,H2]
  exact (ENNReal.ofReal_le_iff_le_toReal htop).mp H3

variable {I:Type*} [Fintype I] [Nonempty I]

/-- Diameter of a literal finite sample family (all pairs of actual
values); this is the source v_k after taking all finer G,H,W values. -/
def finiteSampleDiameter (F:I→X d→ℝ) (x:X d):ℝ :=
    sSup (Set.range fun p:I×I=>|F p.1 x-F p.2 x|)

lemma finiteSampleDiameter_le {F:I→X d→ℝ} {x:X d} {c M:ℝ}
    (h:∀i,|F i x-c|≤ M):
    finiteSampleDiameter F x≤2*M := by
  unfold finiteSampleDiameter
  apply csSup_le (Set.range_nonempty _)
  rintro t ⟨p,rfl⟩
  have H := abs_sub (F p.1 x-c) (F p.2 x-c)
  rw [sub_sub_sub_cancel_right] at H
  linarith [h p.1,h p.2]

theorem finiteSampleDiameter_integral_bound {F:I→X d→ℝ} {Q U:Set (X d)}
    (hQ:MeasurableSet Q) (hU:MeasurableSet U)
    {g:X d→ℝ} (hg:Measurable g) (c:ℝ)
    (hI:Integrable (U.indicator (fun x=>|g x-c|)) volume)
    {α p A:ℝ} (hα:0≤α) (hp:1< p) (hA:0≤ A)
    (hv:∀x∈Q,∀i,|F i x-c|≤ A*maxReal α (U.indicator (fun y=>|g y-c|)) x)
    (E:ℝ≥0∞) (hE:realMomentNorm (volume.restrict U) p (fun x=>g x-c)≤ E) :
    (∫⁻ x in Q,ENNReal.ofReal (finiteSampleDiameter F x) ∂volume)≤
      ENNReal.ofReal (2*A)*volume Q^((p-1)/p)*(maximalStrongConstant d α p)^(1/p)*E := by
  apply potential_to_maximal_oscillation hQ hU hg c hI hα hp (by positivity:0≤2*A) _ E hE
  intro x hx
  exact (finiteSampleDiameter_le (hv x hx)).trans_eq (by ring)

end
end R17

end

/-! ## R17.ActualOscillationSamples -/

@[expose] public section

namespace R17
open MeasureTheory Set Metric Real Filter
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 6000000
variable {d:ℕ} [Nonempty (Fin d)]

lemma unitAvg_shiftedInput (c y:X d) (g:X d→ℝ) (r:ℝ) :
    unitAvg (shiftedInput c g) y r=unitAvg g (c+y) r:=by
  unfold unitAvg R136.ballAvg shiftedInput
  simp only [add_assoc]

lemma signedBand_shiftedInput (c x:X d) (g:X d→ℝ) (J:Set ℝ) (α:ℝ):
    signedBand J α (shiftedInput c g) x=signedBand J α g (c+x):=by
  unfold signedBand
  congr 1
  ext a
  have H:∀p:ℝ×X d,bandValue (shiftedInput c g) x p=bandValue g (c+x) p:=by
    intro p
    unfold bandValue
    rw [unitAvg_shiftedInput]
    congr 1
    abel
  constructor
  · rintro ⟨p,hp,rfl⟩
    exact ⟨p,hp,(H p).symm⟩
  · rintro ⟨p,hp,rfl⟩
    exact ⟨p,hp,H p⟩

lemma signedBand_normalizedInput (c x:X d) (g:X d→ℝ) (J:Set ℝ) (α:ℝ) {s:ℝ} (hs:0< s):
    signedBand ((fun r:ℝ=>s⁻¹*r) '' J) α (normalizedInput c s g) x=
      signedBand J α g (c+s • x):=by
  unfold normalizedInput
  rw [signedBand_dilate,signedBand_shiftedInput]
  have H:((fun r:ℝ=>s*r) '' ((fun r:ℝ=>s⁻¹*r) '' J))=J:=by
    rw [image_image]
    have he:(fun r:ℝ=>s*(s⁻¹*r))=id:=by funext r;simp [←mul_assoc,hs.ne']
    rw [he,image_id]
  rw [H]

lemma bumpAverage_normalizedInput (c x:X d) (g:X d→ℝ) (r:ℝ) {s:ℝ} (hs:0< s):
    bumpAverage (s⁻¹*r) (normalizedInput c s g) x=bumpAverage r g (c+s • x):=by
  unfold bumpAverage
  apply integral_congr_ae (Eventually.of_forall _)
  intro z
  change g (c+s • (x-(s⁻¹*r) • z))=g (c+s • x-r • z)
  rw [smul_sub,smul_smul,←mul_assoc,mul_inv_cancel₀ hs.ne',one_mul]
  congr 1
  abel

def bumpBallRatio (d:ℕ):ℝ:=bumpNormConstant d 1*(volume (ball (0:X d) 1)).toReal

lemma bumpBallRatio_nonneg (d:ℕ):0≤ bumpBallRatio d:=mul_nonneg
  (inv_nonneg.mpr (rawBump_integral_pos (d:=d) (by norm_num:(0:ℝ)<1)).le) ENNReal.toReal_nonneg

/-- Each actual convolution sample is bounded by the same actual
localized aperture maximal function, with radius-independent constant.
This uses the literal normalized kernel and the actual ball Haar volume. -/
theorem bumpAverage_local_abs_le_max {g:X d→ℝ} (hg:Continuous g)
    {U:Set (X d)} (hUm:MeasurableSet U) (c₀:ℝ)
    {B:ℝ} (hB:0≤ B) (hb:∀z∈U,|g z-c₀|≤ B)
    {α r:ℝ} (hα:0≤α) {x:X d} (hr:0< r) (hball:ball x r⊆U):
    |bumpAverage r g x-c₀|≤ bumpBallRatio d*maxReal α (U.indicator (fun z=>|g z-c₀|)) x:=by
  let ψ:=normalizedBump (d:=d) 1
  let q:=fun y:X d=>dilatedKernel ψ r x y
  have hp:=normalizedBump_properties (d:=d) (by norm_num:(0:ℝ)<1)
  have hψ:=normalizedBump_uniform_lipschitz (d:=d) (by norm_num:(0:ℝ)<1)
  have hq:Measurable q:=by
    unfold q dilatedKernel
    exact measurable_const.mul (hψ.continuous.measurable.comp ((measurable_id.const_sub x).const_smul r⁻¹))
  have hqi:Integrable q volume:=by
    let F:=fun z:X d=>ψ (-z)
    have H:=scaled_translate_integrable F (hp.2.1.comp_neg) hr x
    convert H using 1
    funext y
    unfold q dilatedKernel F
    rw [←smul_neg,neg_sub]
  have hqn:∀z,0≤ q z:=fun z=>mul_nonneg (inv_nonneg.mpr (pow_nonneg hr.le _)) (hp.1 _)
  have hqm:(∫z,q z ∂volume)=1:=by
    have H:=bumpAverage_density hr (fun _:X d=>(1:ℝ)) x
    letI:IsProbabilityMeasure (bumpLaw d 1):=bumpLaw_probability (by norm_num)
    simpa [bumpAverage,q,ψ] using H.symm
  have hqs:Function.support q⊆ball x r:=by
    intro y hy
    have hψnz:ψ (r⁻¹ • (x-y))≠0:=by intro H;exact hy (by simp [q,dilatedKernel,H])
    have hu:=hp.2.2.2.2.1 hψnz
    rw [mem_ball,dist_zero_right,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hr.le)] at hu
    rw [mem_ball,dist_eq_norm,norm_sub_rev]
    rw [←div_eq_inv_mul,div_lt_iff₀ hr,one_mul] at hu
    exact hu
  have hv:0<(volume (ball (0:X d) 1)).toReal:=ENNReal.toReal_pos
    (measure_ball_pos volume 0 one_pos).ne' measure_ball_lt_top.ne
  have hqb:∀z,q z≤ bumpBallRatio d/(volume (ball x r)).toReal:=by
    intro z
    have H:=Measure.addHaar_ball_of_pos (volume:Measure (X d)) x hr
    rw [finrank_euclideanSpace_fin] at H
    rw [H,ENNReal.toReal_mul,ENNReal.toReal_ofReal (pow_nonneg hr.le _)]
    have he:bumpBallRatio d/(r^d*(volume (ball (0:X d) 1)).toReal)=(r^d)⁻¹*bumpNormConstant d 1:=by
      unfold bumpBallRatio
      field_simp [pow_ne_zero _ hr.ne',hv.ne'] <;> ring
    rw [he]
    apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (pow_nonneg hr.le _))
    have hh:=normalizedBump_uniform_bound (d:=d) (by norm_num:(0:ℝ)<1) (r⁻¹ • (x-z))
    simpa [ψ,Real.norm_of_nonneg (hp.1 _)] using hh
  rw [bumpAverage_density hr]
  exact weightedSample_local_abs_le_max hg hq hqi hqn hqm hUm c₀ hB hb
    (bumpBallRatio_nonneg d) hr (by rw [dist_self];positivity) hball hqs hqb

/-- Compact bounded-radius sample geometry inside the fixed receiver:
all balls with normalized radius r≤2/L and aperture at most A lie
inside B(0,3) for each receiver point in closed B(0,1). -/
theorem normalized_sample_ball {A α L r:ℝ} (hα:0≤α) (ha:α≤ A) (hL:2*A+4≤ L)
    (hLp:0< L) (hr:0< r) (hru:r≤2/L) {x y:X d}
    (hx:x∈closedBall 0 1) (hy:dist y x≤α*r):
    ball y r⊆closedBall (0:X d) 3:=by
  intro z hz
  have H1:=dist_triangle z y x
  have H2:=dist_triangle z x (0:X d)
  rw [mem_ball] at hz
  rw [mem_closedBall] at hx ⊢
  have hR:(α+1)*r≤1:=by
    calc
      (α+1)*r≤(A+1)*(2/L):=mul_le_mul (by linarith) hru hr.le (by linarith)
      _≤1:=by rw [←mul_div_assoc];apply (div_le_iff₀ hLp).mpr;linarith
  linarith only [H1,H2,hz,hx,hy,hR]

lemma normalized_bump_ball {r:ℝ} (hr:r≤1) {x:X d} (hx:x∈closedBall 0 1):
    ball x r⊆closedBall (0:X d) 3:=by
  intro z hz
  have H:=dist_triangle z x (0:X d)
  rw [mem_ball] at hz
  rw [mem_closedBall] at hx ⊢
  linarith

end
end R17

end

/-! ## R17.AffineLIntegral -/

@[expose] public section

namespace R17
open MeasureTheory MeasureTheory.Measure Set Metric Real Filter
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 1400000
variable {d:ℕ} [Nonempty (Fin d)]

/-- Exact affine Jacobian for the actual Euclidean Haar measure. -/
lemma affineMap_volume (c:X d) {s:ℝ} (hs:0< s):
    Measure.map (fun x:X d=>c+s • x) volume=
      ENNReal.ofReal ((s^d)⁻¹) • volume:=by
  have hm:Measurable (fun x:X d=>s • x):=measurable_id.const_smul s
  have ha:Measurable (fun x:X d=>c+x):=measurable_const.add measurable_id
  change Measure.map ((fun x:X d=>c+x) ∘ fun x:X d=>s • x) volume=_
  rw [←Measure.map_map ha hm,Measure.map_addHaar_smul volume hs.ne',
    finrank_euclideanSpace_fin,abs_of_nonneg (inv_nonneg.mpr (pow_nonneg hs.le _)),
    Measure.map_smul _ ha.aemeasurable, (measurePreserving_add_left (volume:Measure (X d)) c).map_eq]

lemma affine_closedBall_preimage (c:X d) {s:ℝ} (hs:0< s) :
    (fun x:X d=>c+s • x) ⁻¹' closedBall c s=closedBall 0 1:=by
  ext x
  change c+s • x∈closedBall c s ↔ x∈closedBall 0 1
  rw [mem_closedBall,mem_closedBall,dist_eq_norm,dist_zero_right,
    add_sub_cancel_left,norm_smul,Real.norm_of_nonneg hs.le]
  constructor
  · intro H;exact (mul_le_mul_iff_of_pos_left hs).mp (by simpa only [mul_one] using H)
  · intro H;simpa only [mul_one] using mul_le_mul_of_nonneg_left H hs.le

/-- True restricted affine substitution, normalized exactly by s^d. -/
theorem affineLIntegral_closedBall (c:X d) {s:ℝ} (hs:0< s)
    {F:X d→ℝ≥0∞} (hm:Measurable F):
    (∫⁻x in closedBall c s,F x ∂volume)=ENNReal.ofReal (s^d)*
      ∫⁻x in closedBall (0:X d) 1,F (c+s • x) ∂volume:=by
  have H:=setLIntegral_map (μ:=(volume:Measure (X d))) (g:=fun x:X d=>c+s • x) (s:=closedBall c s)
    measurableSet_closedBall hm ((measurable_id.const_smul s).const_add c)
  rw [affineMap_volume c hs,Measure.restrict_smul,lintegral_smul_measure,
    affine_closedBall_preimage c hs] at H
  rw [←H,smul_eq_mul,←mul_assoc,←ENNReal.ofReal_mul (pow_nonneg hs.le _),
    mul_inv_cancel₀ (pow_ne_zero _ hs.ne'),ENNReal.ofReal_one,one_mul]

end
end R17

end

/-! ## R17.ActualGridOscillation -/

@[expose] public section

namespace R17
open MeasureTheory Set Metric Real Filter Finset
open scoped ENNReal NNReal Topology Classical BigOperators Gradient
noncomputable section
set_option maxHeartbeats 2500000
variable {d:ℕ} [Nonempty (Fin d)]

def coordinatePacketCost {g:X d→ℝ} (hg:ContDiff ℝ 1 g) (hgc:HasCompactSupport g)
    {s₀:ℝ} (hs:0 < s₀) (M k:ℕ) (S:Finset (LatticeIndex d M)):ℝ:=
  ∑i:Fin d,∑j:GridPacketIndex d M k,errorCost (localErrorWitness
    (((hg.continuous_fderiv (by norm_num)).clm_apply continuous_const).measurable :
      Measurable (fun y=>fderiv ℝ g y (EuclideanSpace.single i 1)))
    (scalar_directional_integrable hg hgc (EuclideanSpace.single i 1)) hs M k S (fun _=>false) j)

lemma coordinatePacketCost_nonneg {g:X d→ℝ} (hg:ContDiff ℝ 1 g) (hgc:HasCompactSupport g)
    {s₀:ℝ} (hs:0 < s₀) (M k:ℕ) (S:Finset (LatticeIndex d M)):
    0 ≤ coordinatePacketCost hg hgc hs M k S:=by
  unfold coordinatePacketCost
  exact sum_nonneg fun _ _=>sum_nonneg fun _ _=>mul_nonneg (Real.sqrt_nonneg _) (integral_nonneg fun _=>abs_nonneg _)

lemma maxReal_mono_aperture_bounded {f:X d→ℝ} {A α B:ℝ} (hA:α ≤ A)
    (hB:0 ≤ B) (hf:∀z,f z ≤ B) (x:X d):
    maxReal α f x ≤ maxReal A f x:=by
  unfold maxReal
  exact ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (posMax_bounded hB hf A x))
    (R136.posMax_mono_alpha hA _ x)

def gridOscillationConstant (d:ℕ) (A H:ℝ):ℝ≥0∞ :=
    ENNReal.ofReal (2*max 1 (bumpBallRatio d)) *
    volume (closedBall (0:X d) 1)^((potentialExponent d-1)/potentialExponent d) *
    (maximalStrongConstant d A (potentialExponent d))^(1/potentialExponent d) *
    gridPotentialConstant d H

lemma gridOscillationConstant_finite (d:ℕ) [Nonempty (Fin d)] (hd:1 ≤ d) (A H:ℝ):
    gridOscillationConstant d A H<⊤:=by
  have hp:=potentialExponent_gt_one hd
  unfold gridOscillationConstant
  exact ENNReal.mul_lt_top
    (ENNReal.mul_lt_top
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (ENNReal.rpow_lt_top_of_nonneg (div_nonneg (by linarith) (by linarith)) measure_closedBall_lt_top.ne))
      (ENNReal.rpow_lt_top_of_nonneg (div_nonneg zero_le_one (by linarith)) ENNReal.ofReal_ne_top))
    (potentialPacketConstant_finite d hd _ _ _ _)

variable {I:Type*} [Fintype I] [Nonempty I]

lemma sampleDiameter_measurable {F:I→X d→ℝ} (hF:∀i,Measurable (F i)):
    Measurable (finiteSampleDiameter F):=by
  unfold finiteSampleDiameter
  exact Measurable.iSup fun p:I×I=>(hF p.1).sub (hF p.2) |>.abs

lemma finiteSampleDiameter_nonneg (F:I→X d→ℝ) (x:X d):
    0 ≤ finiteSampleDiameter F x:=by
  let i:I:=Classical.choice (inferInstance:Nonempty I)
  have H:|F i x-F i x| ≤ finiteSampleDiameter F x:=
    le_csSup (Set.finite_range _).bddAbove ⟨(i,i),rfl⟩
  simpa only [sub_self,abs_zero] using H

lemma sampleDiameter_pair_le (F:I→X d→ℝ) (x:X d) (i j:I):
    |F i x-F j x| ≤ finiteSampleDiameter F x:=
  le_csSup (Set.finite_range _).bddAbove ⟨(i,j),rfl⟩

/-- True local oscillation estimate for any finite family of actual
finer band maxima and convolution samples. Every local radius bound,
partition and affine Jacobian appears as a literal geometric premise.
In particular no assumed oscillation or kernel comparison is used. -/
theorem actualGrid_localOscillation {g:X d→ℝ} (hg:ContDiff ℝ 1 g) (hgc:HasCompactSupport g)
    {s₀:ℝ} (hs:0 < s₀) (M k:ℕ) (S:Finset (LatticeIndex d M))
    (hbox:∀y,gradient g y ≠ 0→∀i,|y i| ≤ s₀*(M:ℝ))
    (c:X d) {H A α L:ℝ} (hH:0 ≤ H) (hd:1 ≤ d)
    (hα:0 ≤ α) (ha:α ≤ A) (hLp:0 < L) (hL:2*A+4 ≤ L)
    (hS:∀q∈S,∀i,|gridCenter (physicalScale s₀ k) q.1 i-c i| ≤ H*physicalScale s₀ k)
    (hpart:∀y∈closedBall c (3*physicalScale s₀ k),∑q∈S,tensorHat (physicalScale s₀ k) q.1 y=1)
    (F:I→X d→ℝ) (hF:∀i,Measurable (F i))
    (hFam:∀i,(∃ J:Set ℝ,IsCompact J ∧ J.Nonempty ∧
      (∀r∈J,0 < r ∧ r ≤ 2*physicalScale s₀ k/L) ∧ F i=signedBand J α g) ∨
      (∃r:ℝ,0 < r ∧ r ≤ physicalScale s₀ k ∧ F i=bumpAverage r g)):
    let s:=physicalScale s₀ k
    (∫⁻x in closedBall c s,ENNReal.ofReal (finiteSampleDiameter F x/s) ∂volume) ≤ gridOscillationConstant d A H*ENNReal.ofReal (coordinatePacketCost hg hgc hs M k S):=by
  let s:=physicalScale s₀ k
  have hs':0 < s:=physicalScale_pos hs k
  let G:=normalizedInput c s g
  let C:=∫z,normalizedBump 1 z*G z ∂volume
  let U:=closedBall (0:X d) 3
  let Q:=closedBall (0:X d) 1
  let F':I→X d→ℝ:=fun i x=>F i (c+s • x)
  let T:=max 1 (bumpBallRatio d)
  have hGc:=normalizedInput_compact hgc c hs'
  have hG:= (normalizedInput_contDiff hg c s).continuous
  obtain ⟨B,hB⟩:=hGc.exists_bound_of_continuous hG
  let B':ℝ:=max B 0+|C|
  have hB':0 ≤ B':=add_nonneg (le_max_right _ _) (abs_nonneg _)
  have hb:∀z∈U,|G z-C| ≤ B':=by
    intro z _
    exact (abs_sub (G z) C).trans (add_le_add_left ((by simpa [Real.norm_eq_abs] using hB z : |G z| ≤ B).trans (le_max_left _ _)) _)
  have hfb:∀z,U.indicator (fun z=>|G z-C|) z ≤ B':=by
    intro z
    by_cases hz:z∈U
    · exact (indicator_of_mem hz _).trans_le (hb z hz)
    · exact (indicator_of_notMem hz _).trans_le hB'
  have hfI:Integrable (U.indicator (fun z=>|G z-C|)) volume:=by
    rw [integrable_indicator_iff measurableSet_closedBall]
    exact (hG.sub continuous_const).abs.continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  have hT:0 ≤ T:=(by norm_num:(0:ℝ) ≤ 1).trans (le_max_left _ _)
  have hv:∀x∈Q,∀i,|F' i x-C| ≤ T*maxReal A (U.indicator (fun z=>|G z-C|)) x:=by
    intro x hx i
    have Hmono:=maxReal_mono_aperture_bounded ha hB' hfb x
    have hMA:0 ≤ maxReal A (U.indicator (fun z=>|G z-C|)) x:=ENNReal.toReal_nonneg
    rcases hFam i with ⟨J,hJ,hJn,hJr,he⟩|⟨r,hr,hru,he⟩
    · let J':Set ℝ:=(fun r:ℝ=>s⁻¹*r) '' J
      have hJ':IsCompact J':=hJ.image (by fun_prop)
      have hJn':J'.Nonempty:=hJn.image _
      have hJr':∀r∈J',0 < r∧r ≤ 2/L:=by
        rintro t ⟨r,hr,rfl⟩
        refine ⟨mul_pos (inv_pos.mpr hs') (hJr r hr).1,?_⟩
        have H:=(hJr r hr).2
        apply (le_div_iff₀ hLp).mpr
        apply (mul_le_mul_iff_of_pos_left hs').mp
        have heq:s*(s⁻¹*r*L)=r*L:=by rw [←mul_assoc s (s⁻¹*r),←mul_assoc s s⁻¹,mul_inv_cancel₀ hs'.ne',one_mul]
        rw [heq]
        exact (le_div_iff₀ hLp).mp (by simpa [s,mul_comm] using H)
      have he':F' i x=signedBand J' α G x:=by
        change F i (c+s • x)=_
        rw [he,←signedBand_normalizedInput c x g J α hs']
      rw [he']
      refine (signedBand_local_abs_le_max hG measurableSet_closedBall C hB' hb hα hJ' hJn'
        (fun r hr=>(hJr' r hr).1) x (fun r hr y hy=>
          normalized_sample_ball hα ha hL hLp (hJr' r hr).1 (hJr' r hr).2 hx hy)).trans ?_
      exact Hmono.trans (by simpa only [one_mul] using mul_le_mul_of_nonneg_right (le_max_left 1 (bumpBallRatio d)) hMA)
    · have he':F' i x=bumpAverage (s⁻¹*r) G x:=by
        change F i (c+s • x)=_
        rw [he,←bumpAverage_normalizedInput c x g r hs']
      rw [he']
      have hr':0 < s⁻¹*r:=mul_pos (inv_pos.mpr hs') hr
      have hru':s⁻¹*r ≤ 1:=by
        have H:=mul_le_mul_of_nonneg_left hru (inv_nonneg.mpr hs'.le)
        change s⁻¹*r ≤ s⁻¹*s at H
        simpa [hs'.ne'] using H
      refine (bumpAverage_local_abs_le_max hG measurableSet_closedBall C hB' hb hα hr' (normalized_bump_ball hru' hx)).trans ?_
      exact mul_le_mul (le_max_right _ _) Hmono ENNReal.toReal_nonneg (bumpBallRatio_nonneg d |>.trans (le_max_right _ _))
  have hPot:=actualGrid_normalizedPotential hg hgc hs M k S hbox c hH hd hS hpart
  let D:=coordinatePacketCost hg hgc hs M k S
  have hpot':realMomentNorm (volume.restrict U) (potentialExponent d) (fun x=>G x-C) ≤ gridPotentialConstant d H*ENNReal.ofReal ((s*(s^d)⁻¹)*D):=hPot
  have Hosc:=finiteSampleDiameter_integral_bound (F:=F') (Q:=Q) (U:=U)
    measurableSet_closedBall measurableSet_closedBall hG.measurable C hfI (hα.trans ha)
    (potentialExponent_gt_one hd) hT hv _ hpot'
  have hm:Measurable (fun x=>ENNReal.ofReal (finiteSampleDiameter F x/s)):=
    ((sampleDiameter_measurable hF).div_const s).ennreal_ofReal
  have hEq:∀x,finiteSampleDiameter F' x=finiteSampleDiameter F (c+s • x):=fun _=>rfl
  change (∫⁻x in closedBall c s,ENNReal.ofReal (finiteSampleDiameter F x/s) ∂volume) ≤ _
  rw [affineLIntegral_closedBall c hs' hm]
  have he:∀x,ENNReal.ofReal (finiteSampleDiameter F (c+s • x)/s)=
      ENNReal.ofReal s⁻¹*ENNReal.ofReal (finiteSampleDiameter F' x):=by
    intro x
    rw [hEq,←ENNReal.ofReal_mul (inv_nonneg.mpr hs'.le)]
    congr 1
    ring
  simp_rw [he]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (mul_le_mul_right (mul_le_mul_right Hosc _) _).trans_eq ?_
  have hD:0 ≤ D:=coordinatePacketCost_nonneg hg hgc hs M k S
  rw [ENNReal.ofReal_mul (mul_nonneg hs'.le (inv_nonneg.mpr (pow_nonneg hs'.le _))),ENNReal.ofReal_mul hs'.le]
  unfold gridOscillationConstant
  have hscale:ENNReal.ofReal (s^d)*ENNReal.ofReal s⁻¹*ENNReal.ofReal s*ENNReal.ofReal ((s^d)⁻¹)=1:=by
    rw [←ENNReal.ofReal_mul (pow_nonneg hs'.le _),←ENNReal.ofReal_mul (mul_nonneg (pow_nonneg hs'.le _) (inv_nonneg.mpr hs'.le)),
      ←ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (pow_nonneg hs'.le _) (inv_nonneg.mpr hs'.le)) hs'.le)]
    have he:s^d*s⁻¹*s*(s^d)⁻¹=1:=by field_simp [hs'.ne']
    rw [he,ENNReal.ofReal_one]
  change _=ENNReal.ofReal (2*T)*volume Q^((potentialExponent d-1)/potentialExponent d)*
    maximalStrongConstant d A (potentialExponent d)^(1/potentialExponent d)*gridPotentialConstant d H*ENNReal.ofReal D
  calc
    _=(ENNReal.ofReal (s^d)*ENNReal.ofReal s⁻¹*ENNReal.ofReal s*ENNReal.ofReal ((s^d)⁻¹))*
      (ENNReal.ofReal (2*T)*volume Q^((potentialExponent d-1)/potentialExponent d)*
        maximalStrongConstant d A (potentialExponent d)^(1/potentialExponent d)*gridPotentialConstant d H*ENNReal.ofReal D):=by ac_rfl
    _=_:=by rw [hscale,one_mul]

end
end R17

end

/-! ## R17.RunStartMarginals -/

@[expose] public section

namespace R17
open Real Metric Set Finset MeasureTheory Filter
open scoped BigOperators Classical Topology
noncomputable section
set_option maxHeartbeats 1800000
variable {d:ℕ}
variable {I J:Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

/-- Actual finite Markov state augmented by the starting time of its
current constant-label run. Staying retains that starting time,
changing resets it to the current time index. -/
def runStartRow (r:J) (P:I→I→ℝ) (a b:J×I):ℝ :=
  if b.1=(if b.2=a.2 then a.1 else r) then P a.2 b.2 else 0

def labelProjection (u:J×I→ℝ) (i:I):ℝ:=∑j,u (j,i)

lemma runStartRow_column (r:J) (P:I→I→ℝ) (a:J×I) (i:I):
    (∑j:J,runStartRow r P a (j,i))=P a.2 i := by
  change (∑j:J,if j=(if i=a.2 then a.1 else r) then P a.2 i else 0)=P a.2 i
  rw [sum_ite_eq']; simp

lemma runStartRow_stochastic (r:J) {P:I→I→ℝ} (hP:RowStochastic P):
    RowStochastic (runStartRow r P):=by
  constructor
  · intro a b
    unfold runStartRow
    split_ifs <;> first | exact hP.1 _ _ | norm_num
  · intro a
    rw [Fintype.sum_prod_type,sum_comm]
    simp_rw [runStartRow_column]
    exact hP.2 _

/-- Grouping by current label exactly forgets the start-time state.
This is a literal finite sum equality, not a probabilistic assumption. -/
lemma runStartPush_projection (r:J) (P:I→I→ℝ) (u:J×I→ℝ) (i:I):
    labelProjection (rowPush u (runStartRow r P)) i=
      rowPush (labelProjection u) P i:=by
  unfold labelProjection rowPush
  rw [sum_comm]
  simp_rw [←mul_sum,runStartRow_column]
  rw [Fintype.sum_prod_type,sum_comm]
  simp_rw [←sum_mul]

lemma runStartRow_differentiable (r:J) {P:I→I→X d→ℝ} {x:X d}
    (hP:∀i j,DifferentiableAt ℝ (P i j) x) (a b:J×I):
    DifferentiableAt ℝ (fun y=>runStartRow r (fun i j=>P i j y) a b) x := by
  by_cases h:b.1=(if b.2=a.2 then a.1 else r)
  · simpa [runStartRow,h] using hP a.2 b.2
  · simp [runStartRow,h]

lemma runStartRow_derivative_sum (r:J) (P:I→I→X d→ℝ) (x:X d) (a:J×I):
    (∑b:J×I,‖fderiv ℝ (fun y=>runStartRow r (fun i j=>P i j y) a b) x‖)=
      ∑i,‖fderiv ℝ (P a.2 i) x‖ := by
  rw [Fintype.sum_prod_type,sum_comm]
  apply sum_congr rfl
  intro i hi
  have H:∀j:J,‖fderiv ℝ (fun y=>runStartRow r (fun i j=>P i j y) a (j,i)) x‖=
      if j=(if i=a.2 then a.1 else r) then ‖fderiv ℝ (P a.2 i) x‖ else 0 := by
    intro j
    by_cases h:j=(if i=a.2 then a.1 else r)
    · simp only [runStartRow,h,if_true]
    · simp [runStartRow,h,fderiv_const_apply]
  simp_rw [H]
  simp

def actualRunMarginal (r:ℕ→J) (P:ℕ→I→I→X d→ℝ)
    (u:J×I→ℝ) (k:ℕ) (b:J×I) (x:X d):ℝ :=
    marginals (fun l=>runStartRow (r l) (fun i j=>P l i j x)) u k b

/-- The actual grouped-history marginal has exactly the original Markov
label marginal at each spatial point. -/
theorem actualRunMarginal_projection (r:ℕ→J) (P:ℕ→I→I→X d→ℝ)
    (u:J×I→ℝ) (x:X d):
    ∀k i,labelProjection (fun b=>actualRunMarginal r P u k b x) i=
      marginals (fun l i j=>P l i j x) (labelProjection u) k i:=by
  intro k
  induction k with
  | zero => intro i;rfl
  | succ k ih =>
    intro i
    change labelProjection (rowPush (fun b=>actualRunMarginal r P u k b x) (runStartRow (r k) (fun i j=>P k i j x))) i=_
    rw [runStartPush_projection]
    unfold rowPush
    simp_rw [ih]
    rfl

/-- True source grouped-history derivative budget, with no growth in the
number of possible starting times. The augmented-state derivative cost
is exactly that of its original label row, and label marginals agree. -/
theorem actualRunMarginal_gradient (r:ℕ→J) (P:ℕ→I→I→X d→ℝ)
    (u:J×I→ℝ) {x:X d} (hu:∀b,0≤ u b)
    (hs:∀k,RowStochastic (fun i j=>P k i j x)) (hd:∀k i j,DifferentiableAt ℝ (P k i j) x) (N:ℕ):
    (∑b:J×I,‖fderiv ℝ (actualRunMarginal r P u N b) x‖)≤
      ∑l∈range N,∑i,marginals (fun k j j'=>P k j j' x) (labelProjection u) l i*
        ∑j,‖fderiv ℝ (P l i j) x‖ := by
  let Q:=fun (k:ℕ) (a b:J×I) (y:X d)=>runStartRow (r k) (fun i j=>P k i j y) a b
  have H:=marginals_gradient Q u hu (fun k=>runStartRow_stochastic _ (hs k))
    (fun k a b=>runStartRow_differentiable _ (hd k) a b) N
  change _≤_ at H
  refine H.trans_eq ?_
  apply sum_congr rfl
  intro l hl
  simp_rw [Q,runStartRow_derivative_sum]
  rw [Fintype.sum_prod_type,sum_comm]
  simp_rw [←sum_mul]
  apply sum_congr rfl
  intro i hi
  change labelProjection (fun b=>actualRunMarginal r P u l b x) i * _ = _
  rw [actualRunMarginal_projection]

end
end R17

end

/-! ## R17.RunCompletion -/

@[expose] public section

namespace R17
open Finset Real
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 2200000
variable {I:Type*} [Fintype I] [DecidableEq I]

def timeTag (N k:ℕ):Fin (N+1):=⟨min k N,by omega⟩

lemma timeTag_val {N k:ℕ} (hk:k≤ N):(timeTag N k).val=k:=min_eq_left hk

/-- Actual time-start and label marginals for an arbitrary finite
transition system. k=0 means the first (forced) transition has occurred. -/
def runMass (N:ℕ) (P:ℕ→ I→ I→ℝ) (u:Fin (N+1)×I→ℝ) (k:ℕ) (i:Fin (N+1)) (n:I):ℝ:=
  marginals (fun l=> runStartRow (timeTag N l) (P l)) u (k+1) (i,n)

lemma runMass_nonneg (N:ℕ) (P:ℕ→ I→ I→ℝ) (u:Fin (N+1)×I→ℝ)
    (hu:∀a,0≤ u a) (hP:∀k,RowStochastic (P k)) (k:ℕ) (i:Fin (N+1)) (n:I):
    0≤ runMass N P u k i n:=
  marginals_nonneg _ u hu (fun l=> runStartRow_stochastic _ (hP l)) _ _

lemma runMass_mass (N:ℕ) (P:ℕ→ I→ I→ℝ) (u:Fin (N+1)×I→ℝ)
    (hP:∀k,RowStochastic (P k)) (hum:∑a,u a=1) (k:ℕ):
    (∑i:Fin (N+1),∑n:I,runMass N P u k i n)=1:=by
  rw [←Fintype.sum_prod_type (fun a:Fin (N+1)×I=> runMass N P u k a.1 a.2)]
  exact (marginals_mass _ u (fun l=> runStartRow_stochastic _ (hP l)) (k+1)).trans hum

lemma runMass_succ (N:ℕ) (P:ℕ→ I→ I→ℝ) (u:Fin (N+1)×I→ℝ) (k:ℕ) (i:Fin (N+1)) (n:I):
    runMass N P u (k+1) i n=
      ∑a:Fin (N+1)×I,runMass N P u k a.1 a.2*runStartRow (timeTag N (k+1)) (P (k+1)) a (i,n):=rfl

/-- New runs cannot be born retroactively. A fixed already-present
start/label mass only loses its off-diagonal transitions. -/
lemma runMass_retain (N:ℕ) (P:ℕ→ I→ I→ℝ) (u:Fin (N+1)×I→ℝ)
    {k:ℕ} (hk:k< N) {i:Fin (N+1)} (hi:i.val≤ k) (n:I):
    runMass N P u (k+1) i n=runMass N P u k i n*P (k+1) n n:=by
  rw [runMass_succ,sum_eq_single (i,n)]
  · simp [runStartRow]
  · intro a _ ha
    have hrow:runStartRow (timeTag N (k+1)) (P (k+1)) a (i,n)=0:=by
      by_cases hna:n=a.2
      · have hia:i≠a.1:=fun H=> ha (Prod.ext H.symm hna.symm)
        simp [runStartRow,hna,hia]
      · have hit:i≠timeTag N (k+1):=by
          intro H
          have hv:=congrArg Fin.val H
          rw [timeTag_val (by omega)] at hv
          omega
        simp [runStartRow,hna,hit]
    rw [hrow,mul_zero]
  · simp

lemma runMass_future_zero (N:ℕ) (P:ℕ→ I→ I→ℝ) (u:Fin (N+1)×I→ℝ)
    (hu:∀a,0< a.1.val→ u a=0):
    ∀k≤ N,∀i:Fin (N+1),k< i.val→∀n,runMass N P u k i n=0:=by
  intro k
  induction k with
  | zero=>
    intro _ i hi n
    unfold runMass marginals rowPush
    apply sum_eq_zero
    intro a ha
    by_cases h:a.1.val=0
    · have hrow:runStartRow (timeTag N 0) (P 0) a (i,n)=0:=by
        by_cases hn:n=a.2
        · have H:i≠a.1:=by intro H;have hv:=congrArg Fin.val H;omega
          simp [runStartRow,hn,H]
        · have H:i≠timeTag N 0:=by
            intro H
            have hv:=congrArg Fin.val H
            rw [timeTag_val (Nat.zero_le _)] at hv
            omega
          simp [runStartRow,hn,H]
      rw [hrow,mul_zero]
    · rw [marginals,hu a (by omega),zero_mul]
  | succ k ih=>
    intro hk i hi n
    rw [runMass_succ]
    apply sum_eq_zero
    intro a ha
    by_cases h:k< a.1.val
    · rw [ih (by omega) a.1 h a.2,zero_mul]
    · have hrow:runStartRow (timeTag N (k+1)) (P (k+1)) a (i,n)=0:=by
        by_cases hn:n=a.2
        · have H:i≠a.1:=by intro H;have hv:=congrArg Fin.val H;omega
          simp [runStartRow,hn,H]
        · have H:i≠timeTag N (k+1):=by
            intro H
            have hv:=congrArg Fin.val H
            rw [timeTag_val hk] at hv
            omega
          simp [runStartRow,hn,H]
      rw [hrow,mul_zero]

/-- Terminal completion of a run: its mass drops only at a genuine
label replacement, and the last unfinished run is closed at N. -/
def completionMass (N:ℕ) (b:ℕ→ Fin (N+1)→ I→ℝ) (k:ℕ) (i:Fin (N+1)) (n:I):ℝ:=
  if i.val≤ k then if k=N then b k i n else b k i n-b (k+1) i n else 0

lemma runMass_completion_nonneg (N:ℕ) (P:ℕ→ I→ I→ℝ) (u:Fin (N+1)×I→ℝ)
    (hu:∀a,0≤ u a) (hP:∀k,RowStochastic (P k))
    {k:ℕ} (hk:k≤ N) (i:Fin (N+1)) (n:I):
    0≤ completionMass N (runMass N P u) k i n:=by
  unfold completionMass
  split_ifs with hi he
  · exact runMass_nonneg N P u hu hP _ _ _
  · rw [runMass_retain N P u (lt_of_le_of_ne hk he) hi]
    apply sub_nonneg.mpr
    have Hp:P (k+1) n n≤1:=(single_le_sum (fun j _=>(hP (k+1)).1 n j) (mem_univ n)).trans_eq ((hP (k+1)).2 n)
    simpa only [mul_one] using mul_le_mul_of_nonneg_left Hp (runMass_nonneg N P u hu hP k i n)
  · exact le_rfl

/-- An already-existing run's remaining completion mass telescopes
exactly to its current marginal. This removes any need to enumerate
or differentiate complete histories. -/
theorem completionMass_tail (N:ℕ) (b:ℕ→ Fin (N+1)→ I→ℝ) {l:ℕ}
    (hl:l≤ N) (i:Fin (N+1)) (hi:i.val≤ l) (n:I):
    (∑k∈Icc l N,completionMass N b k i n)=b l i n:=by
  cases N with
  | zero=>
    have h:l=0:=by omega
    subst l
    simp [completionMass,hi]
  | succ N=>
    rw [sum_Icc_succ_top hl]
    have H:∀k∈Icc l N,completionMass (N+1) b k i n=b k i n-b (k+1) i n:=by
      intro k hk
      have hk':=mem_Icc.mp hk
      unfold completionMass
      rw [if_pos (hi.trans hk'.1),if_neg (by omega)]
    rw [sum_congr rfl H,completionMass,if_pos (hi.trans hl),if_pos rfl]
    have he:Icc l N=Ico l (N+1):=by ext k;simp only [mem_Icc,mem_Ico];omega
    rw [he]
    simp_rw [show ∀k,b k i n-b (k+1) i n=-(b (k+1) i n-b k i n) by intro k;ring,
      sum_neg_distrib]
    rw [sum_Ico_sub (fun k=>b k i n) hl]
    ring

/-- At each specified time t, the total completion mass of runs
covering t is exactly one (one such run in every actual history).
This is recovered solely by the genuine start marginals. -/
theorem completionMass_cover (N:ℕ) (P:ℕ→ I→ I→ℝ) (u:Fin (N+1)×I→ℝ)
    (hP:∀k,RowStochastic (P k)) (hu:∀a,0< a.1.val→ u a=0) (hum:∑a,u a=1)
    {t:ℕ} (ht:t≤ N):
    (∑i:Fin (N+1),∑n:I,if i.val≤ t then ∑k∈Icc t N,completionMass N (runMass N P u) k i n else 0)=1:=by
  have H:∀i:Fin (N+1),∀n:I,(if i.val≤ t then ∑k∈Icc t N,completionMass N (runMass N P u) k i n else 0)=runMass N P u t i n:=by
    intro i n
    by_cases hi:i.val≤ t
    · rw [if_pos hi,completionMass_tail N _ ht i hi]
    · rw [if_neg hi,runMass_future_zero N P u hu t ht i (by omega)]
  simp_rw [H]
  exact runMass_mass N P u hP hum t

end
end R17

end

/-! ## R17.MaximumAssembly -/

@[expose] public section

namespace R17
open Finset Set MeasureTheory Real Filter
open scoped BigOperators ENNReal NNReal Classical
noncomputable section
set_option maxHeartbeats 1400000
variable {d:ℕ} {ι:Type*} [DecidableEq ι]

/-- Actual maximum of a finite nonempty family of functions, not an
abstract selected-component assumption. -/
def finiteMaximum (I:Finset ι) (G:ι→X d→ℝ) (x:X d):ℝ :=
  sSup ((fun i=>G i x) '' (I:Set ι))

lemma max_bddAbove {I:Finset ι} (G:ι→X d→ℝ) (x:X d) :
    BddAbove ((fun i=>G i x) '' (I:Set ι)):= (I.finite_toSet.image _).bddAbove

lemma finiteMaximum_ge {I:Finset ι} (G:ι→X d→ℝ) (x:X d) {i:ι} (hi:i∈I) :
    G i x≤ finiteMaximum I G x :=
  le_csSup (max_bddAbove G x) ⟨i,hi,rfl⟩

lemma finiteMaximum_exists_active {I:Finset ι} (hI:I.Nonempty) (G:ι→X d→ℝ) (x:X d) :
    ∃i∈I,finiteMaximum I G x=G i x := by
  obtain ⟨i,hi,hmax⟩:=I.exists_max_image (fun i=>G i x) hI
  refine ⟨i,hi,le_antisymm ?_ (finiteMaximum_ge G x hi)⟩
  apply csSup_le ( (show (I:Set ι).Nonempty from hI).image _ )
  rintro t ⟨j,hj,rfl⟩
  exact hmax j hj

theorem finiteMaximum_lipschitz {I:Finset ι} (hI:I.Nonempty) {G:ι→X d→ℝ}
    {K:ℝ≥0} (hG:∀i∈I,LipschitzWith K (G i)) :
    LipschitzWith K (finiteMaximum I G) := by
  have haux (x y:X d):finiteMaximum I G x-finiteMaximum I G y≤(K:ℝ)*dist x y := by
    obtain ⟨i,hi,hmax⟩:=finiteMaximum_exists_active hI G x
    have H:=finiteMaximum_ge G y hi
    have HDist:|G i x-G i y|≤(K:ℝ)*dist x y:=by
      simpa [Real.dist_eq] using (hG i hi).dist_le_mul x y
    linarith [(le_abs_self _).trans HDist]
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.dist_eq]
  apply abs_le.mpr
  constructor
  · have hh := haux y x
    rw [dist_comm] at hh
    linarith only [hh]
  · exact haux x y

def reverseConeError (n p:X d) (γ:ℝ):ℝ:=
  if @inner ℝ _ _ n p ≤ γ*‖p‖ then ‖p‖ else 0

lemma reverseConeError_nonneg (n p:X d) (γ:ℝ):0≤ reverseConeError n p γ:=by
  unfold reverseConeError;split_ifs <;> positivity

lemma cone_component_bound {n p:X d} (hn:‖n‖=1) {γ:ℝ} (hγ:0≤γ) :
    γ*‖p‖≤@inner ℝ _ _ n p+(1+γ)*reverseConeError n p γ := by
  unfold reverseConeError
  split_ifs with H
  · have h := abs_real_inner_le_norm n p
    rw [hn,one_mul] at h
    linarith [(abs_le.mp h).1]
  · rw [mul_zero,add_zero]
    exact le_of_not_ge H

/-- The actual maximum's gradient is controlled by the signed derivative
in a common direction and the TRUE selected components' reverse cone
errors, as used for each constant segment of a direction history. -/
theorem finiteMaximum_cone_bound [Nonempty (Fin d)] {I:Finset ι} (hI:I.Nonempty)
    {G:ι→X d→ℝ} {x p n:X d} {p_i:ι→X d}
    (hmax:HasGradientAt (finiteMaximum I G) p x)
    (hgrad:∀i∈I,HasGradientAt (G i) (p_i i) x)
    (hn:‖n‖=1) {γ:ℝ} (hγ:0≤γ) :
    γ*‖p‖≤@inner ℝ _ _ n p+(1+γ)*∑ i∈I,reverseConeError n (p_i i) γ := by
  obtain ⟨i,hi,he⟩:=finiteMaximum_exists_active hI G x
  have hp := equal_gradient_of_touching hmax (hgrad i hi) (fun y=>finiteMaximum_ge G y hi) he
  have hC:=cone_component_bound (p:=p) hn hγ
  have hB : reverseConeError n p γ≤∑ i∈I,reverseConeError n (p_i i) γ := by
    rw [hp]
    exact single_le_sum (fun j _=>reverseConeError_nonneg n (p_i j) γ) hi
  linarith [mul_le_mul_of_nonneg_left hB (show 0≤1+γ by linarith)]

/-- Shared-radius gate: actual increment of a running maximum is bounded
by the corresponding oscillation whenever both components contain the
same reference average. -/
theorem max_increment_shared {a b W v:ℝ} (ha:W≤ a) (hb:W≤ b)
    (hV:b-W≤ v):
    0 ≤ max a b-a ∧ max a b-a≤ v := by
  constructor
  · exact sub_nonneg.mpr (le_max_left _ _)
  · rw [sub_le_iff_le_add]
    apply max_le
    · have hv:0≤ v:=by linarith
      linarith
    · linarith

end
end R17

end

/-! ## R17.RunCompletionReceiver -/

@[expose] public section

namespace R17
open Finset Real
open scoped BigOperators Classical Gradient
noncomputable section
set_option maxHeartbeats 2000000
variable {I:Type*} [Fintype I] [DecidableEq I]

/-- Signed receiver: summing a completed-run reward computed as a
sum of its running increments equals summing those increments
against the true time-start marginals. No positivity on rewards. -/
theorem completionMass_increment_receiver (N:ℕ) (b:ℕ→Fin (N+1)→I→ℝ)
    (i:Fin (N+1)) (n:I) (f:ℕ→ℝ):
    (∑k∈Icc i.val N,completionMass N b k i n*(∑l∈Icc i.val k,f l))=
      ∑l∈Icc i.val N,b l i n*f l:=by
  let A:=Icc i.val N
  have H:∀k∈A,Icc i.val k=A.filter (fun l=>l≤ k):=by
    intro k hk
    have hk':=mem_Icc.mp hk
    ext l
    simp only [A,mem_Icc,mem_filter]
    omega
  calc
    _=∑k∈A,∑l∈A,completionMass N b k i n*(if l≤ k then f l else 0):=by
      apply sum_congr rfl
      intro k hk
      rw [H k hk,sum_filter,mul_sum]
    _=∑l∈A,∑k∈A,completionMass N b k i n*(if l≤ k then f l else 0):=sum_comm
    _=∑l∈A,b l i n*f l:=by
      apply sum_congr rfl
      intro l hl
      let W:=A.filter (fun k=>l≤ k)
      have he:W=Icc l N:=by
        have HH:=mem_Icc.mp hl
        ext k
        simp only [W,A,mem_filter,mem_Icc]
        omega
      simp_rw [mul_ite,mul_zero]
      rw [←sum_filter,←sum_mul]
      change (∑k∈W,completionMass N b k i n)*f l=_
      rw [he,completionMass_tail N b (mem_Icc.mp hl).2 i (mem_Icc.mp hl).1]

variable {d:ℕ} [Nonempty (Fin d)]

def blockMaximum (G:ℕ→X d→ℝ) (i k:ℕ):X d→ℝ:=
  finiteMaximum (Icc i k) G

lemma blockMaximum_self (G:ℕ→X d→ℝ) (i:ℕ):blockMaximum G i i=G i:=by
  funext x
  unfold blockMaximum finiteMaximum
  rw [Icc_self]
  simp

lemma blockMaximum_ge (G:ℕ→X d→ℝ) {i k j:ℕ} (hij:i≤ j) (hjk:j≤ k) (x:X d):
    G j x≤ blockMaximum G i k x:=finiteMaximum_ge G x (mem_Icc.mpr ⟨hij,hjk⟩)

lemma blockMaximum_le_full (G:ℕ→X d→ℝ) {i k N:ℕ} (hik:i≤ k) (hk:k≤ N) (x:X d):
    blockMaximum G i k x≤ blockMaximum G 0 N x:=by
  obtain ⟨j,hj,he⟩:=finiteMaximum_exists_active (nonempty_Icc.mpr hik) G x
  unfold blockMaximum
  rw [he]
  exact finiteMaximum_ge G x (mem_Icc.mpr ⟨Nat.zero_le _,(mem_Icc.mp hj).2.trans hk⟩)

lemma blockMaximum_gradient_eq_cover (G:ℕ→X d→ℝ) {i k t N:ℕ} {x p q:X d}
    (hit:i≤ t) (htk:t≤ k) (hk:k≤ N)
    (hmax:HasGradientAt (blockMaximum G 0 N) p x)
    (hblock:HasGradientAt (blockMaximum G i k) q x)
    (ht:blockMaximum G 0 N x=G t x):
    p=q:=by
  apply equal_gradient_of_touching hmax hblock
  · exact fun y=>blockMaximum_le_full G (hit.trans htk) hk y
  · exact le_antisymm (by rw [ht];exact blockMaximum_ge G hit htk x) (blockMaximum_le_full G (hit.trans htk) hk x)

/-- The maximum gradient is paid by the expected completed-run cone
charge. The proof uses only one actual active component t and the
exact run coverage probability; no combinatorial run partition is
assumed, and ties are handled by the actual differentiable maximum. -/
theorem fullMaximum_completion_cone (N:ℕ) (P:ℕ→I→I→ℝ)
    (u:Fin (N+1)×I→ℝ) (hu:∀a,0≤ u a)
    (hu0:∀a,0< a.1.val→u a=0) (hum:∑a,u a=1) (hP:∀k,RowStochastic (P k))
    (G:ℕ→X d→ℝ) (lab:I→X d) (hlab:∀n,‖lab n‖=1)
    {x:X d} (p:ℕ→X d) (q:ℕ→ℕ→X d)
    (hg:∀j≤ N,HasGradientAt (G j) (p j) x)
    (hq:∀i k,i≤ k→k≤ N→HasGradientAt (blockMaximum G i k) (q i k) x)
    {γ:ℝ} (hγ:0≤γ):
    γ*‖q 0 N‖≤∑i:Fin (N+1),∑n:I,∑k∈Icc i.val N,
      completionMass N (runMass N P u) k i n*
        (@inner ℝ _ _ (lab n) (q i.val k)+(1+γ)*∑l∈Icc i.val k,reverseConeError (lab n) (p l) γ):=by
  let D:=completionMass N (runMass N P u)
  let E:=fun i k n=>@inner ℝ _ _ (lab n) (q i k)+(1+γ)*∑l∈Icc i k,reverseConeError (lab n) (p l) γ
  obtain ⟨t,ht,hact⟩:=finiteMaximum_exists_active (nonempty_Icc.mpr (Nat.zero_le N)) G x
  have htN: t≤ N:=(mem_Icc.mp ht).2
  have hc:∀i:Fin (N+1),∀n k,i.val≤ k→k≤ N→γ*‖q i.val k‖≤ E i.val k n:=by
    intro i n k hik hk
    exact finiteMaximum_cone_bound (nonempty_Icc.mpr hik)
      (hq i.val k hik hk) (fun j hj=>hg j ((mem_Icc.mp hj).2.trans hk)) (hlab n) hγ
  have hn:∀i:Fin (N+1),∀n k,i.val≤ k→k≤ N→0≤ D k i n*E i.val k n:=by
    intro i n k hik hk
    apply mul_nonneg (runMass_completion_nonneg N P u hu hP hk i n)
    exact (mul_nonneg hγ (norm_nonneg _)).trans (hc i n k hik hk)
  have Hcover: (∑i:Fin (N+1),∑n:I,∑k∈Icc i.val N,
      if i.val≤ t∧t≤ k then D k i n else 0)=1:=by
    have H:=completionMass_cover N P u hP hu0 hum htN
    refine (sum_congr rfl (fun i _=>sum_congr rfl (fun n _=>?_))).trans H
    by_cases hi:i.val≤ t
    · simp only [hi,true_and,if_true]
      rw [←sum_filter]
      have he:(Icc i.val N).filter (fun k=>t≤ k)=Icc t N:=by
        ext k
        simp only [mem_Icc,mem_filter]
        omega
      rw [he]
    · simp [hi]
  have hpoint:∀i:Fin (N+1),∀n k,i.val≤ k→k≤ N→
      (if i.val≤ t∧t≤ k then D k i n else 0)*(γ*‖q 0 N‖)≤ D k i n*E i.val k n:=by
    intro i n k hik hk
    by_cases H:i.val≤ t∧t≤ k
    · rw [if_pos H,blockMaximum_gradient_eq_cover G H.1 H.2 hk
        (hq 0 N (Nat.zero_le _) le_rfl) (hq i.val k hik hk) hact]
      exact mul_le_mul_of_nonneg_left (hc i n k hik hk) (runMass_completion_nonneg N P u hu hP hk i n)
    · rw [if_neg H,zero_mul]
      exact hn i n k hik hk
  have HH:=sum_le_sum (s:=univ) (fun i _=>sum_le_sum (s:=univ) (fun n _=>
    sum_le_sum (s:=Icc i.val N) (fun k hk=>hpoint i n k (mem_Icc.mp hk).1 (mem_Icc.mp hk).2)))
  simp_rw [←sum_mul] at HH
  rw [Hcover,one_mul] at HH
  exact HH

end
end R17

end

/-! ## R17.RunIncrementAssembly -/

@[expose] public section

namespace R17
open Finset Real MeasureTheory
open scoped BigOperators Classical Gradient
noncomputable section
set_option maxHeartbeats 2100000
variable {d:ℕ} [Nonempty (Fin d)]
variable {I:Type*} [Fintype I] [DecidableEq I]

def blockIncrementGradient (H:ℕ→X d) (q:ℕ→ℕ→X d) (i k:ℕ):X d:=
    if k=i then q i k-H i else q i k-q i (k-1)

lemma blockIncrementGradient_sum (H:ℕ→X d) (q:ℕ→ℕ→X d) {i k:ℕ} (hik:i≤ k):
    (∑l∈Icc i k,blockIncrementGradient H q i l)=q i k-H i:=by
  induction k,hik using Nat.le_induction with
  | base=>simp [blockIncrementGradient]
  | succ k hk ih=>
    rw [sum_Icc_succ_top (by omega),ih,blockIncrementGradient,if_neg (by omega),
      show k+1-1=k by omega]
    abel

/-- Every signed block gradient decomposes into its starting
baseline and running increments; the true completion mass receiver
turns it into the actual start-time marginals. -/
theorem completionMass_signed_increments (N:ℕ) (b:ℕ→Fin (N+1)→I→ℝ)
    (i:Fin (N+1)) (n:I) (v:X d) (H:ℕ→X d) (q:ℕ→ℕ→X d):
    (∑k∈Icc i.val N,completionMass N b k i n*@inner ℝ _ _ v (q i.val k))=
      b i.val i n*@inner ℝ _ _ v (H i.val)+
        ∑l∈Icc i.val N,b l i n*@inner ℝ _ _ v (blockIncrementGradient H q i.val l):=by
  let D:=completionMass N b
  have he:∀k∈Icc i.val N,@inner ℝ _ _ v (q i.val k)=
      @inner ℝ _ _ v (H i.val)+∑l∈Icc i.val k,@inner ℝ _ _ v (blockIncrementGradient H q i.val l):=by
    intro k hk
    rw [←inner_sum,blockIncrementGradient_sum H q (mem_Icc.mp hk).1,inner_sub_right]
    ring
  calc
    _=∑k∈Icc i.val N,D k i n*(@inner ℝ _ _ v (H i.val)+
        ∑l∈Icc i.val k,@inner ℝ _ _ v (blockIncrementGradient H q i.val l)):=by
      apply sum_congr rfl
      intro k hk
      rw [he k hk]
    _=_:=by
      simp_rw [mul_add,sum_add_distrib,←sum_mul]
      rw [completionMass_tail N b (Nat.le_of_lt_succ i.isLt) i le_rfl,
        completionMass_increment_receiver N b i n (fun l=>@inner ℝ _ _ v (blockIncrementGradient H q i.val l))]

/-- The final pointwise finite-running-maximum inequality in the
form needed for signed integration by parts. The entire history
has been replaced by its actual marginals and actual gradients. -/
theorem fullMaximum_signed_history (N:ℕ) (P:ℕ→I→I→ℝ)
    (u:Fin (N+1)×I→ℝ) (hu:∀a,0≤ u a)
    (hu0:∀a,0< a.1.val→u a=0) (hum:∑a,u a=1) (hP:∀k,RowStochastic (P k))
    (G:ℕ→X d→ℝ) (lab:I→X d) (hlab:∀n,‖lab n‖=1)
    {x:X d} (p:ℕ→X d) (q:ℕ→ℕ→X d) (H:ℕ→X d)
    (hg:∀j≤ N,HasGradientAt (G j) (p j) x)
    (hq:∀i k,i≤ k→k≤ N→HasGradientAt (blockMaximum G i k) (q i k) x)
    {γ:ℝ} (hγ:0≤γ):
    γ*‖q 0 N‖≤∑i:Fin (N+1),∑n:I,
      (runMass N P u i.val i n*@inner ℝ _ _ (lab n) (H i.val)+
        (∑l∈Icc i.val N,runMass N P u l i n*
          @inner ℝ _ _ (lab n) (blockIncrementGradient H q i.val l))+
        (1+γ)*∑l∈Icc i.val N,runMass N P u l i n*reverseConeError (lab n) (p l) γ) := by
  refine (fullMaximum_completion_cone N P u hu hu0 hum hP G lab hlab p q hg hq hγ).trans_eq ?_
  apply sum_congr rfl
  intro i hi
  apply sum_congr rfl
  intro n hn
  simp_rw [mul_add,sum_add_distrib]
  rw [completionMass_signed_increments N (runMass N P u) i n (lab n) H q]
  congr 1
  simp_rw [←mul_assoc,mul_comm (completionMass N (runMass N P u) _ i n) (1+γ),mul_assoc,←mul_sum]
  rw [completionMass_increment_receiver N (runMass N P u) i n
    (fun l=>reverseConeError (lab n) (p l) γ)]

/-- These are the actual functions Z_{i,k}; no derivative identity is
assumed. The first increment subtracts the baseline H_i; subsequent
increments are consecutive true running finite maxima. -/
def blockIncrement (G H:ℕ→X d→ℝ) (i k:ℕ):X d→ℝ:=
  if k=i then fun x=>blockMaximum G i k x-H i x else fun x=>blockMaximum G i k x-blockMaximum G i (k-1) x

lemma blockIncrement_hasGradient (G H:ℕ→X d→ℝ) {x:X d} (q:ℕ→ℕ→X d) (h:ℕ→X d)
    (hq:∀i k,i≤ k→HasGradientAt (blockMaximum G i k) (q i k) x)
    (hh:∀i,HasGradientAt (H i) (h i) x) {i k:ℕ} (hik:i≤ k):
    HasGradientAt (blockIncrement G H i k) (blockIncrementGradient h q i k) x:=by
  unfold blockIncrement blockIncrementGradient
  by_cases he:k=i
  · rw [if_pos he,if_pos he]
    unfold HasGradientAt HasGradientAtFilter
    rw [map_sub]
    exact (hq i k hik).sub (hh i)
  · rw [if_neg he,if_neg he]
    unfold HasGradientAt HasGradientAtFilter
    rw [map_sub]
    exact (hq i k hik).sub (hq i (k-1) (by omega))

end
end R17

end

/-! ## R17.RunStartBudget -/

@[expose] public section

namespace R17
open Finset Real MeasureTheory
open scoped BigOperators Classical Gradient
noncomputable section
set_option maxHeartbeats 1900000
variable {I:Type*} [Fintype I] [DecidableEq I]

lemma runMass_label (N:ℕ) (P:ℕ→I→I→ℝ) (u:Fin (N+1)×I→ℝ) (k:ℕ) (n:I):
    (∑i:Fin (N+1),runMass N P u k i n)=marginals P (labelProjection u) (k+1) n:=by
  have H:=actualRunMarginal_projection (d:=1) (timeTag N) (fun k i j (_:X 1)=>P k i j) u (0:X 1)
    (k+1) n
  exact H

lemma runMass_start_zero (N:ℕ) (P:ℕ→I→I→ℝ) (u:Fin (N+1)×I→ℝ)
    (hP:∀k,RowStochastic (P k)) (hum:∑a,u a=1) (hu:∀a,0< a.1.val→u a=0):
    (∑n,runMass N P u 0 (timeTag N 0) n)=1:=by
  rw [←runMass_mass N P u hP hum 0,sum_eq_single (timeTag N 0)]
  · intro i _ hi
    apply sum_eq_zero
    intro n _
    exact runMass_future_zero N P u hu 0 (Nat.zero_le _) i
      (by
        have H:i.val≠0:=by intro H;apply hi;apply Fin.ext;simpa [timeTag] using H
        exact Nat.pos_of_ne_zero H) n
  · simp

/-- The starting-mass marginal is the genuine probability of a new
label. At k=0 it is one regardless of the forced label. At subsequent
times this is exactly the off-diagonal transition probability. -/
theorem runMass_start_succ (N:ℕ) (P:ℕ→I→I→ℝ) (u:Fin (N+1)×I→ℝ)
    (hP:∀k,RowStochastic (P k)) (hu:∀a,0< a.1.val→u a=0)
    {k:ℕ} (hk:k< N):
    (∑n,runMass N P u (k+1) (timeTag N (k+1)) n)=
      ∑j,marginals P (labelProjection u) (k+1) j*(1-P (k+1) j j):=by
  let r:=timeTag N (k+1)
  simp_rw [runMass_succ]
  rw [sum_comm]
  have H:∀a:Fin (N+1)×I,(∑n,runMass N P u k a.1 a.2*runStartRow r (P (k+1)) a (r,n))=
      runMass N P u k a.1 a.2*(1-P (k+1) a.2 a.2):=by
    intro a
    by_cases ha:k< a.1.val
    · rw [runMass_future_zero N P u hu k hk.le a.1 ha a.2]
      simp
    · have hr:r≠a.1:=by
        intro he
        have he':=congrArg Fin.val he
        change (timeTag N (k+1)).val=a.1.val at he'
        rw [timeTag_val (by omega)] at he'
        omega
      have Hrow:∀n:I,runStartRow r (P (k+1)) a (r,n)=if n=a.2 then 0 else P (k+1) a.2 n:=by
        intro n
        by_cases he:n=a.2
        · simp [runStartRow,he,hr]
        · simp [runStartRow,he]
      simp_rw [Hrow,←mul_sum]
      have Hsum:(∑n:I,if n=a.2 then 0 else P (k+1) a.2 n)=1-P (k+1) a.2 a.2:=by
        have H:=sum_erase_add _ (fun n:I=>P (k+1) a.2 n) (mem_univ a.2)
        rw [(hP (k+1)).2] at H
        have he:(∑n:I,if n=a.2 then 0 else P (k+1) a.2 n)=∑n∈univ.erase a.2,P (k+1) a.2 n:=by
          rw [show univ.erase a.2=univ.filter (fun n=>n≠a.2) by ext n;simp]
          rw [sum_filter]
          apply sum_congr rfl
          intro n _
          by_cases h:n=a.2 <;> simp [h]
        rw [he]
        linarith
      rw [Hsum]
  change (∑a:Fin (N+1)×I,∑n,runMass N P u k a.1 a.2*runStartRow r (P (k+1)) a (r,n))=_
  simp_rw [H]
  rw [Fintype.sum_prod_type,sum_comm]
  simp_rw [←sum_mul,runMass_label]

variable {d:ℕ}

/-- Actual grouped spatial run-mass derivative bound (time k denotes
the first k+1 transitions, including the forced initial row). -/
theorem runMass_spatial_gradient (N:ℕ) (P:ℕ→I→I→X d→ℝ)
    (u:Fin (N+1)×I→ℝ) {x:X d} (hu:∀a,0≤ u a)
    (hs:∀k,RowStochastic (fun i j=>P k i j x))
    (hd:∀k i j,DifferentiableAt ℝ (P k i j) x) (k:ℕ):
    (∑i:Fin (N+1),∑n:I,‖fderiv ℝ (fun y=>runMass N (fun l a b=>P l a b y) u k i n) x‖)≤
      ∑l∈range (k+1),∑n,marginals (fun j a b=>P j a b x) (labelProjection u) l n*
        ∑j,‖fderiv ℝ (P l n j) x‖:=by
  have H:=actualRunMarginal_gradient (timeTag N) P u hu hs hd (k+1)
  rw [Fintype.sum_prod_type] at H
  exact H

end
end R17

end

/-! ## R17.FiniteHistoryRegularity -/

@[expose] public section

namespace R17
open MeasureTheory Finset Set Real Filter
open scoped ENNReal NNReal Classical BigOperators Gradient
noncomputable section
set_option maxHeartbeats 4500000
variable {d:ℕ} [Nonempty (Fin d)] {I:Type*} [Fintype I] [DecidableEq I]

lemma actualRow_entry_bounds {P:I→I→ℝ} (hP:RowStochastic P) (i j:I):0 ≤ P i j∧P i j ≤ 1:=
  ⟨hP.1 i j,(single_le_sum (fun t _=>hP.1 i t) (Finset.mem_univ j)).trans_eq (hP.2 i)⟩

lemma actualMarginal_bounds (P:ℕ→I→I→ℝ) (u:I→ℝ)
    (hu:∀i,0 ≤ u i) (hum:∑i,u i=1) (hP:∀l,RowStochastic (P l)) (k:ℕ) (i:I):
    0 ≤ marginals P u k i∧marginals P u k i ≤ 1:=
  ⟨marginals_nonneg P u hu hP k i,(single_le_sum (fun j _=>marginals_nonneg P u hu hP k j) (Finset.mem_univ i)).trans_eq
    ((marginals_mass P u hP k).trans hum)⟩

/-- Spatial probability marginals are genuinely globally Lipschitz
when each actual transition entry is. Constants may depend on the finite
depth; only the derivative receiver controls their uniform integral. -/
theorem actualMarginal_lipschitz (P:ℕ→I→I→X d→ℝ) (u:I→ℝ)
    (hu:∀i,0 ≤ u i) (hum:∑i,u i=1)
    (hP:∀l x,RowStochastic (fun i j=>P l i j x))
    (hLip:∀l i j,∃K:ℝ≥0,LipschitzWith K (P l i j)):
    ∀k i,∃K:ℝ≥0,LipschitzWith K (fun x=>marginals (fun l a b=>P l a b x) u k i):=by
  intro k
  induction k with
  | zero=>
    intro i
    exact ⟨0,by simpa [marginals] using (LipschitzWith.const (u i) : LipschitzWith 0 (fun _:X d=>u i))⟩
  | succ k ih=>
    intro i
    change ∃K:ℝ≥0,LipschitzWith K (fun x=>∑j,marginals (fun l a b=>P l a b x) u k j*P k j i x)
    apply finiteLipschitz_sum
    intro j
    obtain ⟨K,hK⟩:=ih j
    obtain ⟨L,hL⟩:=hLip k j i
    refine ⟨K*1+1*L,?_⟩
    change LipschitzWith _ (fun x=>marginals (fun l a b=>P l a b x) u k j *P k j i x)
    have hB:∀x,‖marginals (fun l a b=>P l a b x) u k j‖ ≤ (1:ℝ≥0):=by
      intro x
      have H:=actualMarginal_bounds (fun l a b=>P l a b x) u hu hum (fun l=>hP l x) k j
      simpa [Real.norm_of_nonneg H.1] using H.2
    have hB':∀x,‖P k j i x‖ ≤ (1:ℝ≥0):=by
      intro x
      have H:=actualRow_entry_bounds (hP k x) j i
      simpa [Real.norm_of_nonneg H.1] using H.2
    simpa [add_comm,mul_comm] using bounded_lipschitz_mul hK hL hB hB'

theorem runMass_lipschitz (N:ℕ) (P:ℕ→I→I→X d→ℝ) (u:Fin (N+1)×I→ℝ)
    (hu:∀a,0 ≤ u a) (hum:∑a,u a=1)
    (hP:∀l x,RowStochastic (fun i j=>P l i j x))
    (hLip:∀l i j,∃K:ℝ≥0,LipschitzWith K (P l i j)) (k:ℕ) (i:Fin (N+1)) (n:I):
    ∃K:ℝ≥0,LipschitzWith K (fun x=>runMass N (fun l a b=>P l a b x) u k i n):=by
  let Q:=fun l (a b:Fin (N+1)×I) (x:X d)=>runStartRow (timeTag N l) (fun j j'=>P l j j' x) a b
  have hQ:∀l x,RowStochastic (fun a b=>Q l a b x):=fun l x=>runStartRow_stochastic _ (hP l x)
  have hQL:∀l a b,∃K:ℝ≥0,LipschitzWith K (Q l a b):=by
    intro l a b
    unfold Q runStartRow
    split_ifs
    all_goals first | exact hLip _ _ _ | exact ⟨0,LipschitzWith.const 0⟩
  exact actualMarginal_lipschitz Q u hu hum hQ hQL (k+1) (i,n)

lemma blockMaximum_lipschitz (G:ℕ→X d→ℝ) {K:ℝ≥0} (hG:∀i,LipschitzWith K (G i))
    (i k:ℕ) : LipschitzWith K (blockMaximum G i k):=by
  by_cases hik:i ≤ k
  · exact finiteMaximum_lipschitz (nonempty_Icc.mpr hik) (fun j _=>hG j)
  · have he:Finset.Icc i k=∅:=by exact Finset.Icc_eq_empty hik
    unfold blockMaximum finiteMaximum
    simp only [he,Finset.coe_empty,Set.image_empty]
    exact (LipschitzWith.const (sSup (∅:Set ℝ))).weaken bot_le

lemma blockMaximum_compact (G:ℕ→X d→ℝ) (hG:∀i,HasCompactSupport (G i)) (i k:ℕ):
    HasCompactSupport (blockMaximum G i k):=by
  by_cases hik:i ≤ k
  · let U:=⋃j∈(Finset.Icc i k:Set ℕ),tsupport (G j)
    have hU:IsCompact U:=(Finset.Icc i k).isCompact_biUnion (f:=fun j=>tsupport (G j)) (fun j _=>hG j)
    refine HasCompactSupport.of_support_subset_isCompact hU ?_
    intro x hx
    obtain ⟨j,hj,he⟩:=finiteMaximum_exists_active (nonempty_Icc.mpr hik) G x
    exact Set.mem_iUnion₂.mpr ⟨j,hj,subset_tsupport _ (by intro H;exact hx (he.trans H))⟩
  · have he:Finset.Icc i k=∅:=Finset.Icc_eq_empty hik
    unfold blockMaximum finiteMaximum
    simp [he]
    exact HasCompactSupport.zero

lemma blockIncrement_lipschitz (G H:ℕ→X d→ℝ) {KG KH:ℝ≥0}
    (hG:∀i,LipschitzWith KG (G i)) (hH:∀i,LipschitzWith KH (H i)) (i k:ℕ):
    ∃K:ℝ≥0,LipschitzWith K (blockIncrement G H i k):=by
  unfold blockIncrement
  split_ifs
  · exact ⟨KG+KH,(blockMaximum_lipschitz G hG i k).sub (hH i)⟩
  · exact ⟨KG+KG,(blockMaximum_lipschitz G hG i k).sub (blockMaximum_lipschitz G hG i (k-1))⟩

lemma blockIncrement_compact (G H:ℕ→X d→ℝ)
    (hG:∀i,HasCompactSupport (G i)) (hH:∀i,HasCompactSupport (H i)) (i k:ℕ):
    HasCompactSupport (blockIncrement G H i k):=by
  unfold blockIncrement
  split_ifs
  · have he : (fun x => blockMaximum G i k x-H i x) = blockMaximum G i k + -(H i) := by
      funext x; simp only [Pi.add_apply,Pi.neg_apply,sub_eq_add_neg]
    rw [he]
    exact (blockMaximum_compact G hG i k).add (hH i).neg
  · have he : (fun x => blockMaximum G i k x-blockMaximum G i (k-1) x) = blockMaximum G i k + -(blockMaximum G i (k-1)) := by
      funext x; simp only [Pi.add_apply,Pi.neg_apply,sub_eq_add_neg]
    rw [he]
    exact (blockMaximum_compact G hG i k).add (blockMaximum_compact G hG i (k-1)).neg

lemma blockMaximum_succ (G:ℕ→X d→ℝ) {i k:ℕ} (hik:i ≤ k) (x:X d):
    blockMaximum G i (k+1) x=max (blockMaximum G i k x) (G (k+1) x):=by
  apply le_antisymm
  · obtain ⟨j,hj,he⟩:=finiteMaximum_exists_active (nonempty_Icc.mpr (by omega:i ≤ k+1)) G x
    change blockMaximum G i (k+1) x=G j x at he
    rw [he]
    have hj':=(Finset.mem_Icc.mp hj)
    by_cases h:j ≤ k
    · exact (blockMaximum_ge G hj'.1 h x).trans (le_max_left _ _)
    · have he:j=k+1:=by omega
      rw [he];exact le_max_right _ _
  · apply max_le
    · obtain ⟨j,hj,he⟩:=finiteMaximum_exists_active (nonempty_Icc.mpr hik) G x
      change blockMaximum G i k x=G j x at he
      rw [he]
      exact blockMaximum_ge G (Finset.mem_Icc.mp hj).1 (by have H:=(Finset.mem_Icc.mp hj).2;omega) x
    · exact blockMaximum_ge G (by omega) le_rfl x

/-- Exact shared-radius receiver for actual increments, conditional only
on the literal common reference values W and their oscillation envelope. -/
theorem blockIncrement_abs_bound (G H W:ℕ→X d→ℝ) (v:ℕ→X d→ℝ)
    (hprev:∀k>0,∀x,W k x ≤ G (k-1) x) (hcur:∀k x,W k x ≤ G k x)
    (hGH:∀k x,|G k x-H k x| ≤ v k x)
    (hGW:∀k x,|G k x-W k x| ≤ v k x)
    {i k:ℕ} (hik:i ≤ k) (x:X d):|blockIncrement G H i k x| ≤ v k x:=by
  unfold blockIncrement
  by_cases he:k=i
  · rw [if_pos he,he,blockMaximum_self]
    exact hGH _ _
  · rw [if_neg he]
    have hlt:i ≤ k-1:=by omega
    have hk:0 < k:=by omega
    have H:=blockMaximum_succ G hlt x
    rw [show k-1+1=k by omega] at H
    rw [H]
    have H1:=max_increment_shared ((hprev k hk x).trans (blockMaximum_ge G hlt le_rfl x))
      (hcur k x) ((le_abs_self _).trans (hGW k x))
    rw [abs_of_nonneg H1.1]
    exact H1.2

end
end R17

end

/-! ## R17.DyadicSamples -/

@[expose] public section

namespace R17
open MeasureTheory Set Metric Real Filter Finset
open scoped ENNReal NNReal Topology Classical BigOperators Gradient
noncomputable section
set_option maxHeartbeats 1800000
variable {d:ℕ} [Nonempty (Fin d)]

/-- Probability averaging of the actual compact input preserves its
global Lipschitz constant. -/
theorem bumpAverage_lipschitz (r:ℝ) {g:X d→ℝ} {K:ℝ≥0}
    (hg:LipschitzWith K g) (hS:HasCompactSupport g):
    LipschitzWith K (bumpAverage r g):=by
  let μ:=bumpLaw d 1
  letI:IsProbabilityMeasure μ:=bumpLaw_probability (by norm_num)
  obtain ⟨B,hB⟩:=hS.exists_bound_of_continuous hg.continuous
  have hI:∀x:X d,Integrable (fun z=>g (x-r • z)) μ:=by
    intro x
    exact (integrable_const B).mono' (hg.continuous.comp (by fun_prop)).aestronglyMeasurable
      (Eventually.of_forall fun z=>hB _)
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.dist_eq]
  change |(∫z,g (x-r • z) ∂μ)-(∫z,g (y-r • z) ∂μ)|≤_
  rw [←integral_sub (hI x) (hI y),←Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  have H:=integral_mono ((hI x).sub (hI y)).norm (integrable_const ((K:ℝ)*dist x y))
    (fun z=>by simpa [Real.dist_eq,Real.norm_eq_abs,dist_sub_right] using hg.dist_le_mul (x-r • z) (y-r • z))
  simpa using H

lemma bumpAverage_compact (r:ℝ) {g:X d→ℝ} (hS:HasCompactSupport g):
    HasCompactSupport (bumpAverage r g):=by
  obtain ⟨R,hR⟩:= (Metric.isBounded_iff_subset_closedBall (0:X d)).mp hS.isBounded
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:X d) (R+|r|))
  intro x hx
  by_contra hbad
  have H:R+|r| < ‖x‖:=by simpa [mem_closedBall,dist_zero_right,not_le] using hbad
  have hz:∀ᵐz ∂bumpLaw d 1,g (x-r • z)=0:=by
    filter_upwards [bumpLaw_ae_ball (d:=d) (by norm_num:(0:ℝ)<1)] with z hz
    by_contra hn
    have hY:‖x-r • z‖≤ R:=by simpa using hR (subset_tsupport _ hn)
    have Htri:=norm_add_le (x-r • z) (r • z)
    rw [sub_add_cancel,norm_smul,Real.norm_eq_abs] at Htri
    have HZ:‖z‖<1:=by simpa using hz
    linarith [mul_le_mul_of_nonneg_left HZ.le (abs_nonneg r)]
  exact hx (integral_eq_zero_of_ae hz)

/-- Use full dyadic radius bands. This avoids endpoint clipping and is
sufficient for an increasing all-radii BV exhaustion. -/
def dyadicRadius (s₀:ℝ) (N:ℕ) (L:ℝ) (k:ℕ):ℝ:=forwardScale s₀ N k/L

def dyadicBand (s₀:ℝ) (N:ℕ) (L:ℝ) (k:ℕ):Set ℝ:=
  Set.Icc (dyadicRadius s₀ N L k) (2*dyadicRadius s₀ N L k)

lemma dyadicRadius_pos {s₀ L:ℝ} (hs:0< s₀) (hL:0< L) (N k:ℕ):0< dyadicRadius s₀ N L k:=
  div_pos (forwardScale_pos hs N k) hL

lemma dyadicRadius_half (s₀:ℝ) (N:ℕ) (L:ℝ) (k:ℕ):
    dyadicRadius s₀ N L (k+1)=dyadicRadius s₀ N L k/2:=by
  unfold dyadicRadius
  rw [forwardScale_half]
  ring

lemma dyadicBand_nonempty {s₀ L:ℝ} (hs:0< s₀) (hL:0< L) (N k:ℕ):
    (dyadicBand s₀ N L k).Nonempty:=⟨_,le_rfl,by linarith [dyadicRadius_pos hs hL N k]⟩

lemma dyadicRadius_mono {s₀ L:ℝ} (hs:0< s₀) (hL:0< L) (N:ℕ) {k l:ℕ} (hkl:k≤ l):
    dyadicRadius s₀ N L l ≤ dyadicRadius s₀ N L k:=
  halvingScale_mono (dyadicRadius s₀ N L) (dyadicRadius_pos hs hL N) (dyadicRadius_half s₀ N L) hkl

lemma dyadicBand_cover {s₀ L:ℝ} (hs:0< s₀) (hL:0< L) (N:ℕ):
    ∀k:ℕ,⋃j∈(Finset.range (k+1):Set ℕ),dyadicBand s₀ N L j=
      Set.Icc (dyadicRadius s₀ N L k) (2*dyadicRadius s₀ N L 0):=by
  intro k
  induction k with
  | zero=>ext t;simp [dyadicBand]
  | succ k ih=>
    rw [Finset.range_add_one,Finset.coe_insert,Set.biUnion_insert,ih]
    let r:=dyadicRadius s₀ N L
    have hp:∀j,0< r j:=dyadicRadius_pos hs hL N
    have hhalf:r (k+1)=r k/2:=dyadicRadius_half s₀ N L k
    have hm:=dyadicRadius_mono hs hL N (Nat.zero_le k)
    ext t
    simp only [dyadicBand,Set.mem_union,Set.mem_Icc]
    change (r (k+1)≤ t∧t≤2*r (k+1)) ∨ (r k≤ t∧t≤2*r 0) ↔ r (k+1)≤ t∧t≤2*r 0
    rw [hhalf]
    constructor
    · rintro (h|h) <;> constructor <;> linarith [hp k,hp 0]
    · intro h
      by_cases hk':t≤ r k
      · left;constructor <;> linarith [h.1,h.2,hk']
      · right;constructor <;> linarith [h.1,h.2]

lemma signedBand_mono_radius {g:X d→ℝ} (hg:Continuous g) {α:ℝ} (hα:0≤α)
    {J J':Set ℝ} (hJ:IsCompact J) (hJn:J.Nonempty) (hJ':IsCompact J')
    (hsub:J⊆J') (x:X d):signedBand J α g x ≤ signedBand J' α g x:=by
  obtain ⟨p,hp,h⟩:=band_exists_maximizer g hg hJ hJn hα x
  rw [h]
  exact band_ge_value g hg hJ' α x ⟨hsub hp.1,hp.2⟩

def dyadicG (s₀:ℝ) (N:ℕ) (L α:ℝ) (g:X d→ℝ) (k:ℕ):X d→ℝ:=
  signedBand (dyadicBand s₀ N L k) α g

def dyadicH (s₀:ℝ) (N:ℕ) (g:X d→ℝ) (k:ℕ):X d→ℝ:=
  bumpAverage (forwardScale s₀ N k) g

def dyadicW (s₀:ℝ) (N:ℕ) (L α:ℝ) (g:X d→ℝ) (k:ℕ):X d→ℝ:=
  signedBand ({2*dyadicRadius s₀ N L k}:Set ℝ) α g

lemma dyadicW_current {s₀ L α:ℝ} (hs:0< s₀) (hL:0< L) (hα:0≤α)
    {g:X d→ℝ} (hg:Continuous g) (N k:ℕ) (x:X d):
    dyadicW s₀ N L α g k x ≤ dyadicG s₀ N L α g k x:=by
  apply signedBand_mono_radius hg hα isCompact_singleton (singleton_nonempty _) isCompact_Icc
  intro r hr
  rcases Set.mem_singleton_iff.mp hr with rfl
  exact ⟨by linarith [dyadicRadius_pos hs hL N k],le_rfl⟩

lemma dyadicW_previous {s₀ L α:ℝ} (hα:0≤α)
    {g:X d→ℝ} (hg:Continuous g) (N k:ℕ) (x:X d) (hk:0< k)
    (hs:0< s₀) (hL:0< L):
    dyadicW s₀ N L α g k x ≤ dyadicG s₀ N L α g (k-1) x:=by
  apply signedBand_mono_radius hg hα isCompact_singleton (singleton_nonempty _) isCompact_Icc
  intro r hr
  rcases Set.mem_singleton_iff.mp hr with rfl
  have H:=dyadicRadius_half s₀ N L (k-1)
  rw [show k-1+1=k by omega] at H
  exact ⟨by linarith [H],by linarith [H,dyadicRadius_pos hs hL N (k-1)]⟩

/-- True full dyadic band maximum equals the actual signed aperture
supremum over the entire compact radius interval. -/
theorem dyadicG_fullBand {s₀ L α:ℝ} (hs:0< s₀) (hL:0< L) (hα:0≤α)
    {g:X d→ℝ} (hg:Continuous g) (N:ℕ):
    blockMaximum (dyadicG s₀ N L α g) 0 N=
      signedBand (Set.Icc (dyadicRadius s₀ N L N) (2*dyadicRadius s₀ N L 0)) α g:=by
  funext x
  let J:=Set.Icc (dyadicRadius s₀ N L N) (2*dyadicRadius s₀ N L 0)
  have hJn:J.Nonempty:=⟨_,le_rfl,by linarith [dyadicRadius_mono hs hL N (Nat.zero_le N),dyadicRadius_pos hs hL N 0]⟩
  have H:(⋃j∈(Finset.range (N+1):Set ℕ),dyadicBand s₀ N L j)=J:=dyadicBand_cover hs hL N N
  apply le_antisymm
  · obtain ⟨k,hk,h⟩:=finiteMaximum_exists_active (nonempty_Icc.mpr (Nat.zero_le N)) (dyadicG s₀ N L α g) x
    change blockMaximum (dyadicG s₀ N L α g) 0 N x=dyadicG s₀ N L α g k x at h
    rw [h]
    apply signedBand_mono_radius hg hα isCompact_Icc (dyadicBand_nonempty hs hL N k) isCompact_Icc
    intro r hr
    change r∈J
    rw [←H]
    exact Set.mem_iUnion₂.mpr ⟨k,mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hk).2),hr⟩
  · obtain ⟨p,hp,he⟩:=band_exists_maximizer g hg (J:=J) isCompact_Icc hJn hα x
    have hr:p.1∈J:=hp.1
    rw [←H] at hr
    obtain ⟨k,hk,hr'⟩:=Set.mem_iUnion₂.mp hr
    change signedBand J α g x≤_
    rw [he]
    exact (band_ge_value g hg (J:=dyadicBand s₀ N L k) isCompact_Icc α x ⟨hr',hp.2⟩).trans
      (blockMaximum_ge (dyadicG s₀ N L α g) (i:=0) (k:=N) (j:=k) (Nat.zero_le k) (by have H:=mem_range.mp hk;omega) x)

def finerSample (G H W:ℕ→X d→ℝ) (N k:ℕ) (i:Fin (N+1-k)×Fin 3):X d→ℝ:=
  if i.2=0 then G (k+i.1.val) else if i.2=1 then H (k+i.1.val) else W (k+i.1.val)

def finerDiameter (G H W:ℕ→X d→ℝ) (N k:ℕ):X d→ℝ:=
  finiteSampleDiameter (finerSample G H W N k)

lemma finerDiameter_bound_current (G H W:ℕ→X d→ℝ) (N k:ℕ) (hk:k≤ N) (x:X d):
    |G k x-H k x| ≤ finerDiameter G H W N k x ∧ |G k x-W k x| ≤ finerDiameter G H W N k x:=by
  letI:Nonempty (Fin (N+1-k)):=⟨⟨0,by omega⟩⟩
  let i:Fin (N+1-k):=⟨0,by omega⟩
  constructor
  · simpa [finerDiameter,finerSample,i] using sampleDiameter_pair_le (finerSample G H W N k) x (i,0) (i,1)
  · simpa [finerDiameter,finerSample,i] using sampleDiameter_pair_le (finerSample G H W N k) x (i,0) (i,2)

lemma finiteSampleDiameter_integrable {I:Type*} [Fintype I] [Nonempty I] {F:I→X d→ℝ}
    (hm:∀i,Measurable (F i)) (hI:∀i,Integrable (F i) volume):
    Integrable (finiteSampleDiameter F) volume:=by
  have H:Integrable (fun x=>2*∑i,|F i x|) volume:=
    (integrable_finsetSum _ (fun i _=>(hI i).abs)).const_mul 2
  apply H.mono' (sampleDiameter_measurable hm).aestronglyMeasurable
  apply Eventually.of_forall
  intro x
  rw [Real.norm_of_nonneg (finiteSampleDiameter_nonneg F x)]
  exact finiteSampleDiameter_le (F:=F) (x:=x) (c:=0) (M:=∑i,|F i x|)
    (fun i=>by simpa only [sub_zero] using single_le_sum (f:=fun j=>|F j x|) (fun j _=>abs_nonneg _) (mem_univ i))

end
end R17

end

/-! ## R17.ActualTotalErrorCharge -/

@[expose] public section

namespace R17
open MeasureTheory Real Finset
open scoped ENNReal NNReal Classical BigOperators Gradient
noncomputable section
set_option maxHeartbeats 2000000
variable {d:ℕ} [Nonempty (Fin d)]

def directionalLocalCharge {g:X d→ℝ} (hg:ContDiff ℝ 1 g) (hgc:HasCompactSupport g)
    (w:X d) {s₀:ℝ} (hs:0 < s₀) (M k:ℕ) (S:Finset (LatticeIndex d M)):ℝ:=
  ∑q∈S,∑l∈range (k+1),(3/4:ℝ)^(k-l)*∑z:LatticeIndex d M,
    composedCoeff (actualGridWeight s₀ M) k l q z*directionalFineErrorNorm hg hgc w hs M l z

lemma directionalLocalCharge_nonneg {g:X d→ℝ} (hg:ContDiff ℝ 1 g) (hgc:HasCompactSupport g)
    (w:X d) {s₀:ℝ} (hs:0 < s₀) (M k:ℕ) (S:Finset (LatticeIndex d M)):
    0 ≤ directionalLocalCharge hg hgc w hs M k S:=
  sum_nonneg fun _ _=>sum_nonneg fun _ _=>mul_nonneg (by positivity)
    (sum_nonneg fun _ _=>mul_nonneg
      (composedCoeff_nonneg _ (fun _ _ _=>interpolationCoeff_nonneg _ _ _) _ _ _ _)
      (directionalFineErrorNorm_nonneg hg hgc w hs M _ _))

lemma directionalLocalCharge_total {g:X d→ℝ} (hg:ContDiff ℝ 1 g) (hgc:HasCompactSupport g)
    (w:X d) {s₀:ℝ} (hs:0 < s₀) (M:ℕ) (hM:0 < M) (N L:ℕ):
    (∑k∈range (N+1),∑p:LatticeIndex d M,directionalLocalCharge hg hgc w hs M k (gridNeighborhood L p)) ≤ 4*((2*(L:ℝ)+1)^d)*‖w‖*(∫y,‖gradient g y‖ ∂volume):=by
  let W:=fun (_:ℕ) (p q:LatticeIndex d M)=>if q∈gridNeighborhood L p then (1:ℝ) else 0
  have hW:∀k p q,0 ≤ W k p q:=by intro k p q;unfold W;split_ifs <;>norm_num
  have hcol:∀k q,∑p,W k p q ≤ (2*(L:ℝ)+1)^d:=by
    intro k q
    have he:∀p:LatticeIndex d M,W k p q=if p∈gridNeighborhood L q then 1 else 0:=by
      intro p
      unfold W
      by_cases h:q∈gridNeighborhood L p
      · simp [h,(gridNeighborhood_symm L p q).mp h]
      · have hn:p∉gridNeighborhood L q:=fun H=>h ((gridNeighborhood_symm L p q).mpr H)
        simp [h,hn]
    simp_rw [he,←sum_filter]
    rw [sum_const, nsmul_eq_mul,mul_one]
    have HH:univ.filter (fun p:LatticeIndex d M=>p∈gridNeighborhood L q)=gridNeighborhood L q:=by ext p;simp
    rw [HH]
    exact_mod_cast gridNeighborhood_card L q
  let E:=directionalFineErrorNorm hg hgc w hs M
  have H:=finiteErrorCharge_total (r:=(3/4:ℝ)) (by norm_num) (by norm_num)
    (C:=(2*(L:ℝ)+1)^d) (by positivity) W (actualGridWeight s₀ M) E hW hcol
    (fun _ _ _=>interpolationCoeff_nonneg _ _ _) (actualGridWeight_columns hs hM)
    (fun k q=>directionalFineErrorNorm_nonneg hg hgc w hs M k q) N
  have he:∀k p,finiteErrorCharge (3/4) W (actualGridWeight s₀ M) E k p=
      directionalLocalCharge hg hgc w hs M k (gridNeighborhood L p):=by
    intro k p
    unfold finiteErrorCharge directionalLocalCharge W E
    simp_rw [ite_mul,one_mul,zero_mul,←sum_filter]
    have HH:univ.filter (fun q:LatticeIndex d M=>q∈gridNeighborhood L p)=gridNeighborhood L p:=by ext q;simp
    rw [HH]
  simp_rw [he] at H
  refine H.trans ?_
  have hN:=directionalFineErrorNorm_total hg hgc w hs M hM N
  have H1:=mul_le_mul_of_nonneg_left hN (show 0 ≤ (2*(L:ℝ)+1)^d*(1-(3/4:ℝ))⁻¹ by positivity)
  refine H1.trans_eq ?_
  norm_num
  ring

/-- Total D_p for the actual finite family of coordinate and cone
directions. The finite family, the scalar cancellation packets, all
composed refinement weights and the receiver neighborhood are literal. -/
theorem actualLocalCharge_total {g:X d→ℝ} (hg:ContDiff ℝ 1 g) (hgc:HasCompactSupport g)
    {s₀:ℝ} (hs:0 < s₀) (M:ℕ) (hM:0 < M) (N L:ℕ)
    {J:Type*} [Fintype J] (v:J→X d):
    (∑k∈range (N+1),∑p:LatticeIndex d M,∑j:J,directionalLocalCharge hg hgc (v j) hs M k (gridNeighborhood L p)) ≤ 4*((2*(L:ℝ)+1)^d)*(∑j,‖v j‖)*(∫y,‖gradient g y‖ ∂volume):=by
  rw [sum_comm]
  -- Move the direction index past both finite level and receiver sums.
  have he:(∑p:LatticeIndex d M,∑k∈range (N+1),∑j:J,directionalLocalCharge hg hgc (v j) hs M k (gridNeighborhood L p))=
      ∑j:J,∑k∈range (N+1),∑p:LatticeIndex d M,directionalLocalCharge hg hgc (v j) hs M k (gridNeighborhood L p):=by
    calc
      _=∑p:LatticeIndex d M,∑j:J,∑k∈range (N+1),directionalLocalCharge hg hgc (v j) hs M k (gridNeighborhood L p):=by
        apply sum_congr rfl
        intro p _
        rw [sum_comm]
      _=_:=by
        rw [sum_comm]
        apply sum_congr rfl
        intro j _
        rw [sum_comm]
  rw [he]
  refine (sum_le_sum fun j _=>directionalLocalCharge_total hg hgc (v j) hs M hM N L).trans_eq ?_
  rw [←sum_mul,←mul_sum]

end
end R17

end

/-! ## R17.ActualGridMeshReverse -/

@[expose] public section

namespace R17
open MeasureTheory Set Metric Real Filter Finset
open scoped BigOperators ENNReal NNReal Topology Classical Gradient
noncomputable section
set_option maxHeartbeats 2500000

/-- Mesh enlargement for arbitrary compact aperture ranges. A small
receiver ball has physical radius s, while maximizing radii are in
[s/L,2s/L]. The local partition is required only in B(a,2s). -/
theorem grid_reverse_mesh_bound {n:ℕ} (hd:2≤ n+1) {amin A L:ℝ}
    (hamin:0< amin) (hA:amin≤ A) (hL:1≤ L) (hL':2*A+4≤ L) :
    ∃C:ℝ,0≤ C ∧ ∀ (α:ℝ) (_:amin≤α) (_:α≤ A)
      (g:X (n+1)→ℝ) (hg:ContDiff ℝ 1 g) (hgc:HasCompactSupport g)
      {K:ℝ≥0} (_:LipschitzWith K g)
      {s₀:ℝ} (hs:0< s₀) (M k:ℕ)
      (_:∀y,gradient g y≠0→ ∀i,|y i|≤ s₀*(M:ℝ))
      (J:Set ℝ) (_:IsCompact J) (_:J.Nonempty)
      (_:J⊆Icc (physicalScale s₀ k/L) (2*(physicalScale s₀ k/L)))
      (e:OrthonormalBasis (Fin (n+1)) ℝ (X (n+1))) (i0:Fin (n+1))
      (a:X (n+1)) (S:Finset (LatticeIndex (n+1) M))
      (_:∀x∈closedBall a (2*physicalScale s₀ k),
        ∑q∈S,tensorHat (physicalScale s₀ k) q.1 x=1),
      (∫ x in reverseConeSet (signedBand J α g) a (e i0) (physicalScale s₀ k) (apertureConeGamma (n+1)),
        ‖gradient (signedBand J α g) x‖ ∂volume) ≤
      C*directionalErrorCost hg hgc hs M k S e i0 := by
  obtain ⟨C,hC,H⟩:=actual_singleScale_reverse_all_scales hd hamin hA (R:=L) (by linarith)
    (D:=L*((n+1:ℕ):ℝ)) (by positivity)
  refine ⟨C,hC,?_⟩
  intro α hαmin hαA g hg hgc K hLip s₀ hs M k hbox J hJ hJn hJsub e i0 a S hpart
  let s:=physicalScale s₀ k
  let r:=s/L
  have hLp:0< L:=by linarith
  have hR:0< r:=div_pos (physicalScale_pos hs k) hLp
  let f:=fun j:ConeIndex (n+1)=>fun y=>fderiv ℝ g y (coneVec e i0 j)
  have hm:∀j,Measurable (f j):=fun j=>((hg.continuous_fderiv (by norm_num)).clm_apply continuous_const).measurable
  have hI:∀j,Integrable (f j) volume:=fun j=>scalar_directional_integrable hg hgc (coneVec e i0 j)
  let good:LatticeIndex (n+1) M→Bool:=goodGridLabel e i0 s g
  let σ:=fun j=>localPositiveDensity (hm j) (hI j) hs M k S good
  let β:=fun j=>localErrorPacket (hm j) (hI j) hs M k S good
  let E:∀j (i:GridPacketIndex (n+1) M k),DensityError (β j i) (s*((n+1:ℕ):ℝ)):=
    fun j i=>localErrorWitness (hm j) (hI j) hs M k S good i
  have hσn:∀j x,0≤σ j x:=by
    intro j
    apply localPositive_nonneg
    intro q hq hgood
    have hθ:‖gridDirection (e i0) s q.1 (gradient g)-e i0‖≤1/4:=by
      simpa [good,goodGridLabel] using hgood
    exact directional_residual_nonnegative hg hgc hs M hbox (e i0) (coneVec e i0 j) k q
      (coneVec_close_nonneg e i0 _ hθ j)
  have hσI:∀j,Integrable (σ j) volume:=fun j=>localPositive_integrable (hm j) (hI j) hs M k S good
  have hdec:∀j,∀x∈closedBall a (r*(L+2*A+4)),
      fderiv ℝ g x (coneVec e i0 j)=σ j x+∑i,β j i x:=by
    intro j x hx
    exact localGrid_packet_identity (hm j) (hI j) hs M k S good
      (scalar_directional_box hbox (coneVec e i0 j)) x (hpart x (closedBall_subset_closedBall (by
        change r*(L+2*A+4)≤2*s
        have H:r*L=s:=div_mul_cancel₀ _ hLp.ne'
        nlinarith [mul_le_mul_of_nonneg_left hL' hR.le]) hx))
  have hD:r*(L*((n+1:ℕ):ℝ))=s*((n+1:ℕ):ℝ):=by unfold r;field_simp [hLp.ne']
  let E':∀j (i:GridPacketIndex (n+1) M k),DensityError (β j i) (r*(L*((n+1:ℕ):ℝ))):=
    fun j i=>⟨(E j i).integrable,(E j i).scale,(E j i).scale_pos,(E j i).scale_le,(E j i).anchor,
      (fun x hx=>by rw [hD];exact (E j i).support_diameter x hx),(E j i).zero_mass⟩
  have hcost:∀j i,errorCost (E' j i)=errorCost (E j i):=by
    intro j i
    rfl
  have H0:=H α hαmin hαA r hR g hg hgc hLip J hJ hJn hJsub e i0 a σ β E' hσn hσI hdec
  simp_rw [hcost] at H0
  have heq:r*L=s:=div_mul_cancel₀ _ hLp.ne'
  rw [heq] at H0
  exact H0


end
end R17

end

