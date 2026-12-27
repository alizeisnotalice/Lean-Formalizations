module

public import R17.GeneralSingleScaleAllRadii

/-! ## R17.GeneralSampleGeometry -/

@[expose] public section
namespace R17
open MeasureTheory Set Metric Real Filter Finset
open scoped ENNReal NNReal Topology Classical BigOperators Gradient
noncomputable section
set_option maxHeartbeats 2200000
variable {d:ℕ} [Nonempty (Fin d)] {B ρ δ:ℝ}
variable {I:Type*} [Fintype I] [Nonempty I] [DecidableEq I]

lemma generalFiniteBand_mono_radius (F:I→GeneralPair d B ρ δ) (hρ:0≤ρ)
    {g:X d→ℝ} (hg:Continuous g) {J J':Set ℝ} (hJ:IsCompact J) (hJn:J.Nonempty)
    (hJ':IsCompact J') (hsub:J⊆J') (x:X d):
    generalFiniteBand F g J x≤generalFiniteBand F g J' x:=by
  obtain ⟨i,p,hp,he⟩:=generalFiniteBand_exists_maximizer F hρ hg hJ hJn x
  rw [he]
  exact generalFiniteBand_ge_value F hg hJ' i x ⟨hsub hp.1,hp.2⟩

lemma generalFiniteBand_shiftedInput (F:I→GeneralPair d B ρ δ) (hρ:0≤ρ)
    {g:X d→ℝ} (hg:Continuous g) {J:Set ℝ} (hJ:IsCompact J) (hJn:J.Nonempty)
    (c x:X d):
    generalFiniteBand F (shiftedInput c g) J x=generalFiniteBand F g J (c+x):=by
  have heq (i:I) (p:ℝ×X d):
      pairValue (F i) (shiftedInput c g) x p=pairValue (F i) g (c+x) p:=by
    unfold pairValue kernelAvg shiftedInput
    simp only [add_assoc,add_sub_assoc]
  have hgc:Continuous (shiftedInput c g):=hg.comp (continuous_const.add continuous_id)
  apply le_antisymm
  · obtain ⟨i,p,hp,he⟩:=generalFiniteBand_exists_maximizer F hρ hgc hJ hJn x
    rw [he,heq]
    exact generalFiniteBand_ge_value F hg hJ i _ hp
  · obtain ⟨i,p,hp,he⟩:=generalFiniteBand_exists_maximizer F hρ hg hJ hJn (c+x)
    rw [he,←heq]
    exact generalFiniteBand_ge_value F hgc hJ i _ hp

lemma generalFiniteBand_normalizedInput (F:I→GeneralPair d B ρ δ) (hρ:0≤ρ)
    {g:X d→ℝ} (hg:Continuous g) {J:Set ℝ} (hJ:IsCompact J) (hJn:J.Nonempty)
    {s:ℝ} (hs:0<s) (c x:X d):
    generalFiniteBand F (normalizedInput c s g) ((fun r:ℝ=>s⁻¹*r) '' J) x=
      generalFiniteBand F g J (c+s • x):=by
  unfold normalizedInput
  have he:(fun r:ℝ=>s⁻¹*r)=(fun r:ℝ=>r/s):=by funext r;rw [div_eq_inv_mul]
  have hgc:Continuous (shiftedInput c g):=hg.comp (continuous_const.add continuous_id)
  rw [he,generalFiniteBand_dilate F hρ hgc hs hJ hJn,
    generalFiniteBand_shiftedInput F hρ hg hJ hJn]

def generalKernelBallRatio (d:ℕ) (B:ℝ):ℝ:=B*2^d*(volume (ball (0:X d) 1)).toReal
lemma generalKernelBallRatio_nonneg {B:ℝ} (hB:0≤B):
    0≤generalKernelBallRatio d B:=by unfold generalKernelBallRatio;positivity

lemma scaledDensity_integrable (k:GeneralDensity d B) (c:X d) {r:ℝ} (hr:0<r):
    Integrable (fun z=>scaledDensity k r (z-c)) volume:=by
  exact scaled_translate_integrable k.density k.integrable_density hr c

lemma kernelAvg_local_abs_le_max (k:GeneralDensity d B) {g:X d→ℝ} (hg:Continuous g)
    {U:Set (X d)} (hUm:MeasurableSet U) (c₀:ℝ)
    {T:ℝ} (hT:0≤T) (hb:∀z∈U,|g z-c₀|≤T)
    {r:ℝ} {x c:X d} (hr:0<r) (hxy:dist c x≤r)
    (hball:ball c (2*r)⊆U):
    |kernelAvg k g c r-c₀|≤generalKernelBallRatio d B*maxReal 1 (U.indicator (fun z=>|g z-c₀|)) x:=by
  let q:=fun z:X d=>scaledDensity k r (z-c)
  have hq:Measurable q:=(scaledDensity_measurable k r).comp (by fun_prop)
  have hqi:=scaledDensity_integrable k c hr
  have hqn:∀z,0≤q z:=fun z=>scaledDensity_nonneg k hr _
  have hqm:(∫z,q z ∂volume)=1:=by
    have H:=kernelAvg_density k (fun _:X d=>(1:ℝ)) c hr
    letI:IsProbabilityMeasure (densityLaw k):=densityLaw_probability k
    simpa [kernelAvg,q] using H.symm
  have hqs:Function.support q⊆ball c (2*r):=by
    intro z hz
    have H:=scaledDensity_support k hr (show scaledDensity k r (z-c)≠0 from hz)
    have hN:‖z-c‖≤r:=by simpa using H
    rw [mem_ball,dist_eq_norm]
    linarith
  have hv:0<(volume (ball (0:X d) 1)).toReal:=unitVolume_real_pos d
  have hqb:∀z,q z≤generalKernelBallRatio d B/(volume (ball c (2*r))).toReal:=by
    intro z
    have H:=Measure.addHaar_ball_of_pos (volume:Measure (X d)) c (by positivity:0<2*r)
    rw [finrank_euclideanSpace_fin] at H
    rw [H,ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity:0≤(2*r)^d)]
    have he:generalKernelBallRatio d B/((2*r)^d*(volume (ball (0:X d) 1)).toReal)=(r^d)⁻¹*B:=by
      unfold generalKernelBallRatio
      rw [mul_pow]
      field_simp [pow_ne_zero _ hr.ne',hv.ne'] <;> ring
    rw [he]
    exact mul_le_mul_of_nonneg_left (k.bounded _) (inv_nonneg.mpr (pow_nonneg hr.le _))
  have hratio:0≤generalKernelBallRatio d B:=generalKernelBallRatio_nonneg ((k.nonnegative 0).trans (k.bounded 0))
  rw [kernelAvg_density k g c hr]
  have he:(∫z,g z*scaledDensity k r (z-c) ∂volume)=∫z,q z*g z ∂volume:=by simp [q,mul_comm]
  rw [he]
  exact weightedSample_local_abs_le_max hg hq hqi hqn hqm hUm c₀ hT hb hratio (by positivity)
    (by simpa using hxy.trans (by linarith: r≤2*r)) hball hqs hqb

/-- Uniform local oscillation sample domination with exact source densities. -/
theorem generalFiniteBand_local_abs_le_max (F:I→GeneralPair d B ρ δ) (hρ:0≤ρ)
    {g:X d→ℝ} (hg:Continuous g) {J:Set ℝ} (hJ:IsCompact J) (hJn:J.Nonempty)
    {U:Set (X d)} (hUm:MeasurableSet U) (c₀:ℝ) {T:ℝ} (hT:0≤T)
    (hb:∀z∈U,|g z-c₀|≤T)
    {x:X d} (hr:∀r∈J,0<r)
    (hball:∀r∈J,∀c:X d,dist c x≤r→ball c (2*r)⊆U):
    |generalFiniteBand F g J x-c₀|≤generalKernelBallRatio d B*maxReal 1 (U.indicator (fun z=>|g z-c₀|)) x:=by
  obtain ⟨idx,⟨r,b⟩,hp,he⟩:=generalFiniteBand_exists_maximizer F hρ hg hJ hJn x
  have hbr:‖b‖≤1:=by simpa using (F idx).L.bounded_body hp.2
  have hr':0<r:=hr r hp.1
  have hc:dist (x-r • b) x≤r:=by
    rw [dist_eq_norm,show x-r • b-x= -(r • b) by abel,norm_neg,norm_smul,Real.norm_of_nonneg hr'.le]
    exact (mul_le_mul_of_nonneg_left hbr hr'.le).trans_eq (mul_one _)
  rw [he,pairValue]
  exact kernelAvg_local_abs_le_max (F idx).κ hg hUm c₀ hT hb hr' hc (hball r hp.1 _ hc)

lemma normalized_general_sample_ball {L r:ℝ} (hL:6≤L)
    (hr:0<r) (hru:r≤2/L) {x c:X d} (hx:x∈closedBall 0 1) (hc:dist c x≤r):
    ball c (2*r)⊆closedBall (0:X d) 3:=by
  intro y hy
  have hr':3*r≤1:=by
    refine (mul_le_mul_of_nonneg_left hru (by norm_num)).trans ?_
    rw [←mul_div_assoc]
    exact (div_le_iff₀ (by linarith : 0<L)).mpr (by linarith)
  have hx':dist x 0≤1:=hx
  have hy':dist y c<2*r:=hy
  change dist y 0≤3
  linarith [dist_triangle y c x,dist_triangle y x (0:X d)]
end
end R17

end

/-! ## R17.GeneralGridOscillation -/

@[expose] public section
namespace R17
open MeasureTheory Set Metric Real Filter Finset
open scoped ENNReal NNReal Topology Classical BigOperators Gradient
noncomputable section
set_option maxHeartbeats 2500000
variable {d:ℕ} [Nonempty (Fin d)] {B ρ δ:ℝ}
def generalGridOscillationConstant (d:ℕ) (B H:ℝ):ℝ≥0∞ :=
    ENNReal.ofReal (2*max (generalKernelBallRatio d B) (bumpBallRatio d)) *
    volume (closedBall (0:X d) 1)^((potentialExponent d-1)/potentialExponent d) *
    (maximalStrongConstant d 1 (potentialExponent d))^(1/potentialExponent d) *
    gridPotentialConstant d H

lemma generalGridOscillationConstant_finite (d:ℕ) [Nonempty (Fin d)] (hd:1 ≤ d) (B H:ℝ):
    generalGridOscillationConstant d A H<⊤:=by
  have hp:=potentialExponent_gt_one hd
  unfold generalGridOscillationConstant
  exact ENNReal.mul_lt_top
    (ENNReal.mul_lt_top
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (ENNReal.rpow_lt_top_of_nonneg (div_nonneg (by linarith) (by linarith)) measure_closedBall_lt_top.ne))
      (ENNReal.rpow_lt_top_of_nonneg (div_nonneg zero_le_one (by linarith)) ENNReal.ofReal_ne_top))
    (potentialPacketConstant_finite d hd _ _ _ _)


variable {I J0:Type*} [Fintype I] [Nonempty I] [Fintype J0] [Nonempty J0] [DecidableEq J0]
theorem generalGrid_localOscillation (F0:J0→GeneralPair d B ρ δ) (hB0:0≤B) (hρ:0≤ρ) {g:X d→ℝ} (hg:ContDiff ℝ 1 g) (hgc:HasCompactSupport g)
    {s₀:ℝ} (hs:0 < s₀) (M k:ℕ) (S:Finset (LatticeIndex d M))
    (hbox:∀y,gradient g y ≠ 0→∀i,|y i| ≤ s₀*(M:ℝ))
    (c:X d) {H L:ℝ} (hH:0 ≤ H) (hd:1 ≤ d)
    (hLp:0 < L) (hL:6 ≤ L)
    (hS:∀q∈S,∀i,|gridCenter (physicalScale s₀ k) q.1 i-c i| ≤ H*physicalScale s₀ k)
    (hpart:∀y∈closedBall c (3*physicalScale s₀ k),∑q∈S,tensorHat (physicalScale s₀ k) q.1 y=1)
    (F:I→X d→ℝ) (hF:∀i,Measurable (F i))
    (hFam:∀i,(∃ J:Set ℝ,IsCompact J ∧ J.Nonempty ∧
      (∀r∈J,0 < r ∧ r ≤ 2*physicalScale s₀ k/L) ∧ F i=generalFiniteBand F0 g J) ∨
      (∃r:ℝ,0 < r ∧ r ≤ physicalScale s₀ k ∧ F i=bumpAverage r g)):
    let s:=physicalScale s₀ k
    (∫⁻x in closedBall c s,ENNReal.ofReal (finiteSampleDiameter F x/s) ∂volume) ≤ generalGridOscillationConstant d B H*ENNReal.ofReal (coordinatePacketCost hg hgc hs M k S):=by
  let s:=physicalScale s₀ k
  have hs':0 < s:=physicalScale_pos hs k
  let G:=normalizedInput c s g
  let C:=∫z,normalizedBump 1 z*G z ∂volume
  let U:=closedBall (0:X d) 3
  let Q:=closedBall (0:X d) 1
  let F':I→X d→ℝ:=fun i x=>F i (c+s • x)
  let T:=max (generalKernelBallRatio d B) (bumpBallRatio d)
  have hGc:=normalizedInput_compact hgc c hs'
  have hG:= (normalizedInput_contDiff hg c s).continuous
  obtain ⟨B1,hB⟩:=hGc.exists_bound_of_continuous hG
  let B':ℝ:=max B1 0+|C|
  have hB':0 ≤ B':=add_nonneg (le_max_right _ _) (abs_nonneg _)
  have hb:∀z∈U,|G z-C| ≤ B':=by
    intro z _
    exact (abs_sub (G z) C).trans (add_le_add_left ((by simpa [Real.norm_eq_abs] using hB z : |G z| ≤ B1).trans (le_max_left _ _)) _)
  have hfb:∀z,U.indicator (fun z=>|G z-C|) z ≤ B':=by
    intro z
    by_cases hz:z∈U
    · exact (indicator_of_mem hz _).trans_le (hb z hz)
    · exact (indicator_of_notMem hz _).trans_le hB'
  have hfI:Integrable (U.indicator (fun z=>|G z-C|)) volume:=by
    rw [integrable_indicator_iff measurableSet_closedBall]
    exact (hG.sub continuous_const).abs.continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  have hT:0 ≤ T:=(generalKernelBallRatio_nonneg (d:=d) hB0).trans (le_max_left _ _)
  have hv:∀x∈Q,∀i,|F' i x-C| ≤ T*maxReal 1 (U.indicator (fun z=>|G z-C|)) x:=by
    intro x hx i
    have hMA:0 ≤ maxReal 1 (U.indicator (fun z=>|G z-C|)) x:=ENNReal.toReal_nonneg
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
      have he':F' i x=generalFiniteBand F0 G J' x:=by
        change F i (c+s • x)=_
        rw [he,←generalFiniteBand_normalizedInput F0 hρ hg.continuous hJ hJn hs' c x]
      rw [he']
      refine (generalFiniteBand_local_abs_le_max F0 hρ hG hJ' hJn' measurableSet_closedBall C hB' hb
        (fun r hr=>(hJr' r hr).1) (fun r hr y hy=>
          normalized_general_sample_ball hL (hJr' r hr).1 (hJr' r hr).2 hx hy)).trans ?_
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) hMA
    · have he':F' i x=bumpAverage (s⁻¹*r) G x:=by
        change F i (c+s • x)=_
        rw [he,←bumpAverage_normalizedInput c x g r hs']
      rw [he']
      have hr':0 < s⁻¹*r:=mul_pos (inv_pos.mpr hs') hr
      have hru':s⁻¹*r ≤ 1:=by
        have H:=mul_le_mul_of_nonneg_left hru (inv_nonneg.mpr hs'.le)
        change s⁻¹*r ≤ s⁻¹*s at H
        simpa [hs'.ne'] using H
      refine (bumpAverage_local_abs_le_max hG measurableSet_closedBall C hB' hb (by norm_num : (0:ℝ)≤1) hr' (normalized_bump_ball hru' hx)).trans ?_
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) hMA
  have hPot:=actualGrid_normalizedPotential hg hgc hs M k S hbox c hH hd hS hpart
  let D:=coordinatePacketCost hg hgc hs M k S
  have hpot':realMomentNorm (volume.restrict U) (potentialExponent d) (fun x=>G x-C) ≤ gridPotentialConstant d H*ENNReal.ofReal ((s*(s^d)⁻¹)*D):=hPot
  have Hosc:=finiteSampleDiameter_integral_bound (F:=F') (Q:=Q) (U:=U)
    measurableSet_closedBall measurableSet_closedBall hG.measurable C hfI (by norm_num : (0:ℝ)≤1)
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
  unfold generalGridOscillationConstant
  have hscale:ENNReal.ofReal (s^d)*ENNReal.ofReal s⁻¹*ENNReal.ofReal s*ENNReal.ofReal ((s^d)⁻¹)=1:=by
    rw [←ENNReal.ofReal_mul (pow_nonneg hs'.le _),←ENNReal.ofReal_mul (mul_nonneg (pow_nonneg hs'.le _) (inv_nonneg.mpr hs'.le)),
      ←ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (pow_nonneg hs'.le _) (inv_nonneg.mpr hs'.le)) hs'.le)]
    have he:s^d*s⁻¹*s*(s^d)⁻¹=1:=by field_simp [hs'.ne']
    rw [he,ENNReal.ofReal_one]
  change _=ENNReal.ofReal (2*T)*volume Q^((potentialExponent d-1)/potentialExponent d)*
    maximalStrongConstant d 1 (potentialExponent d)^(1/potentialExponent d)*gridPotentialConstant d H*ENNReal.ofReal D
  calc
    _=(ENNReal.ofReal (s^d)*ENNReal.ofReal s⁻¹*ENNReal.ofReal s*ENNReal.ofReal ((s^d)⁻¹))*
      (ENNReal.ofReal (2*T)*volume Q^((potentialExponent d-1)/potentialExponent d)*
        maximalStrongConstant d 1 (potentialExponent d)^(1/potentialExponent d)*gridPotentialConstant d H*ENNReal.ofReal D):=by ac_rfl
    _=_:=by rw [hscale,one_mul]

end
end R17

end
