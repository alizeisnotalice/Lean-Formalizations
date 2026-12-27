module

public import R136.BVLipschitzCutoff
public import R17.BallBandGradient
public import R17.PotentialKernel
public import R17.BVCompactSmoothApprox
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import R136.BVFullLocality
public import R136.DensityEndpoint
public import R17.PrefixMarkBudget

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

/-! ## R17.BVActualSobolevMax -/

@[expose] public section
namespace R17
open MeasureTheory Set Metric Real Filter
open scoped ENNReal NNReal Topology Classical Gradient
noncomputable section
set_option maxHeartbeats 1800000
variable {d:ℕ} [Nonempty (Fin d)]

lemma bvSobolevExponent_gt_one (hd:2≤ d):1< R136.bvSobolevExponent d:=by
  rw [R136.bvSobolevExponent_eq hd]
  have H:1<(d:ℝ):=by exact_mod_cast (show 1< d by omega)
  apply (lt_div_iff₀ (sub_pos.mpr H)).mpr
  linarith

/-- The actual nonnegative global BV datum has finite genuine Sobolev
moment in d≥2. This uses compact smooth BV approximation and the smooth
Gagliardo estimate, not an assumed BV embedding. -/
theorem actual_BV_sobolev_moment_finite (hd:2≤ d) {u:X d→ℝ}
    (hu:Integrable u volume)(hN:∀x,0≤ u x)(G:R136.PolarGradient univ u):
    (∫⁻x,ENNReal.ofReal (u x ^ R136.bvSobolevExponent d) ∂volume)<⊤:=by
  let p:=R136.bvSobolevExponent d
  have hp:0< p:=(zero_lt_one.trans (bvSobolevExponent_gt_one hd))
  let ε:=fun j:ℕ=>1/((j:ℝ)+1)
  have hε(j:ℕ):0<ε j:=by unfold ε;positivity
  have hε1(j:ℕ):ε j≤1:=by
    unfold ε
    simpa only [div_one] using one_div_le_one_div_of_le (by norm_num:0<(1:ℝ)) (show (1:ℝ)≤(j:ℝ)+1 by linarith [Nat.cast_nonneg (α:=ℝ) j])
  choose f hfs hfK hfN hfE hfD using (fun j=>actual_BV_smooth_compact_approx hu hN G (hε j))
  have hfi(j:ℕ):Integrable (f j) volume:=(hfs j).continuous.integrable_of_hasCompactSupport (hfK j)
  have hSN:Tendsto (fun j=>eLpNorm (f j-u) 1 volume) atTop (𝓝 0):=by
    have HT:Tendsto (fun j=>ENNReal.ofReal (ε j)) atTop (𝓝 0):=by
      simpa only [ENNReal.ofReal_zero, Function.comp_def] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        (show Tendsto ε atTop (𝓝 (0:ℝ)) from tendsto_one_div_add_atTop_nhds_zero_nat)
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds HT (fun _=>zero_le)
    intro j
    have hI:Integrable (fun x=>|f j x-u x|) volume:=((hfi j).sub hu).abs
    change eLpNorm (f j-u) 1 volume≤ ENNReal.ofReal (ε j)
    rw [eLpNorm_one_eq_lintegral_eNorm ((hfi j).sub hu).aestronglyMeasurable]
    simp_rw [←ofReal_norm,Real.norm_eq_abs,Pi.sub_apply]
    rw [←ofReal_integral_eq_lintegral_ofReal hI (Eventually.of_forall fun _=>abs_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (hfE j).le
  have hMeasure:=tendstoInMeasure_of_tendsto_eLpNorm (p:=1) (one_ne_zero: (1:ℝ≥0∞)≠0)
    hSN
  obtain ⟨ns,hns,hAe⟩:=hMeasure.exists_seq_tendsto_ae
  have hpC:Real.HolderConjugate (Module.finrank ℝ (X d)) p:=by
    rw [finrank_euclideanSpace_fin]
    exact .conjExponent (by exact_mod_cast (show 1< d by omega))
  let F:=fun j x=>ENNReal.ofReal (f (ns j) x)^p
  let K:=R136.bvSobolevConstant d*(ENNReal.ofReal ((G.mass univ).toReal+1))^p
  have hK:K<⊤:=ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr (R136.bvSobolevConstant_finite d))
    (ENNReal.rpow_lt_top_of_nonneg hp.le ENNReal.ofReal_ne_top)
  have hMeas(j:ℕ):Measurable (F j):=(hfs (ns j)).continuous.measurable.ennreal_ofReal.pow_const p
  have hF(j:ℕ):(∫⁻x,F j x ∂volume)≤ K:=by
    have H:=lintegral_pow_le_pow_lintegral_fderiv (volume:Measure (X d)) (hfs (ns j)) (hfK (ns j)) hpC
    simp_rw [←ofReal_norm,Real.norm_eq_abs,abs_of_nonneg (hfN (ns j) _)] at H
    have hDi:Integrable (fun x=>‖fderiv ℝ (f (ns j)) x‖) volume:=
      lipschitz_compact_derivative_norm_integrable
        (Classical.choose_spec (ContDiff.lipschitzWith_of_hasCompactSupport (hfK (ns j)) (hfs (ns j)) (by norm_num))) (hfK (ns j))
    have hD: (∫⁻x,ENNReal.ofReal ‖fderiv ℝ (f (ns j)) x‖ ∂volume)≤
        ENNReal.ofReal ((G.mass univ).toReal+1):=by
      rw [←ofReal_integral_eq_lintegral_ofReal hDi (Eventually.of_forall fun _=>norm_nonneg _)]
      apply ENNReal.ofReal_le_ofReal
      have HH:=hfD (ns j)
      simp_rw [gradient_norm_eq] at HH
      linarith [hε1 (ns j)]
    change (∫⁻x,F j x)≤ K
    refine H.trans ?_
    exact mul_le_mul (le_max_right _ _) (ENNReal.rpow_le_rpow hD hp.le) (zero_le) (zero_le)
  have hLim:∀ᵐ x ∂volume,liminf (fun j=>F j x) atTop=ENNReal.ofReal (u x ^ p):=by
    filter_upwards [hAe] with x hx
    have H:=((ENNReal.continuous_rpow_const (y:=p)).continuousAt.tendsto.comp
      (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hx))
    exact H.liminf_eq.trans (ENNReal.ofReal_rpow_of_nonneg (hN x) hp.le)
  calc
    (∫⁻x,ENNReal.ofReal (u x ^ R136.bvSobolevExponent d))=∫⁻x,liminf (fun j=>F j x) atTop:=
      lintegral_congr_ae (hLim.mono fun _ hx=>hx.symm)
    _≤ liminf (fun j=>∫⁻x,F j x) atTop:=lintegral_liminf_le hMeas
    _≤ K:=liminf_le_of_le (h:=fun b hb=>by obtain ⟨j,hj⟩:=hb.exists;exact hj.trans (hF j))
    _<⊤:=hK

/-- Positive-aperture true maximal function of actual nonnegative BV
is locally integrable, independently of the endpoint BV estimate:
strong p Hardy–Littlewood plus the actual Sobolev moment above. -/
theorem actual_BV_max_locallyIntegrable (hd:2≤ d) {u:X d→ℝ} (hm:Measurable u)
    (hu:Integrable u volume)(hN:∀x,0≤ u x)(G:R136.PolarGradient univ u)
    {α:ℝ}(hα:0≤α):LocallyIntegrable (maxReal α u) volume:=by
  let p:=R136.bvSobolevExponent d
  have hp:1< p:=bvSobolevExponent_gt_one hd
  let U:=maxReal α u
  have hUm:Measurable U:=(R136.posMax_measurable hα _).ennreal_toReal
  have hUN(x:X d):0≤ U x:=ENNReal.toReal_nonneg
  have hMom:(∫⁻x,ENNReal.ofReal ((U x)^p) ∂volume)<⊤:=
    (actual_maximal_strong_rpow hm hu hN hα hp).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (actual_BV_sobolev_moment_finite hd hu hN G))
  rw [locallyIntegrable_iff]
  intro K hK
  let μ:Measure (X d):=volume.restrict K
  letI:IsFiniteMeasure μ:=⟨by rw [Measure.restrict_apply_univ];exact hK.measure_lt_top⟩
  refine ⟨hUm.aestronglyMeasurable,?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall hUN)]
  have HM:(∫⁻x,ENNReal.ofReal ((U x)^p) ∂μ)<⊤:=
    (lintegral_mono' Measure.restrict_le_self (le_refl _)).trans_lt hMom
  calc
    _≤∫⁻x,(1:ℝ≥0∞)+ENNReal.ofReal ((U x)^p) ∂μ:=by
      apply lintegral_mono
      intro x
      by_cases h:U x≤1
      · exact (ENNReal.ofReal_le_ofReal h).trans (by rw [ENNReal.ofReal_one];exact le_self_add)
      · have h1:1≤ U x:=(lt_of_not_ge h).le
        have H:U x≤(U x)^p:=by
          conv_lhs=>rw [←Real.rpow_one (U x)]
          exact Real.rpow_le_rpow_of_exponent_le h1 hp.le
        exact (ENNReal.ofReal_le_ofReal H).trans (le_add_of_nonneg_left (zero_le))
    _=μ univ+(∫⁻x,ENNReal.ofReal ((U x)^p) ∂μ):=by
      rw [lintegral_add_left measurable_const,lintegral_const,one_mul]
    _<⊤:=ENNReal.add_lt_top.mpr ⟨by rw [Measure.restrict_apply_univ];exact hK.measure_lt_top,HM⟩

end
end R17

end

/-! ## R17.ActualBandLimitGeometry -/

@[expose] public section
namespace R17
open MeasureTheory Set Metric Real Filter
open scoped ENNReal NNReal Topology Classical Gradient
noncomputable section
set_option maxHeartbeats 1600000
variable {d:ℕ} [Nonempty (Fin d)]

def actualExhaustBand (N:ℕ):Set ℝ:=Icc ((2:ℝ)^N)⁻¹ ((2:ℝ)^(N+1))
lemma actualExhaust_lo_pos (N:ℕ):0<((2:ℝ)^N)⁻¹:=by positivity
lemma actualExhaust_lo_le_hi(N:ℕ):((2:ℝ)^N)⁻¹≤(2:ℝ)^(N+1):=by
  have h:(1:ℝ)≤(2:ℝ)^N:=one_le_pow₀ (by norm_num : 1≤(2:ℝ))
  exact (inv_le_one_of_one_le₀ h).trans (one_le_pow₀ (by norm_num : 1≤(2:ℝ)))
lemma actualExhaust_nonempty(N:ℕ):(actualExhaustBand N).Nonempty:=
  ⟨_,le_rfl,actualExhaust_lo_le_hi N⟩
lemma actualExhaust_mono:Monotone actualExhaustBand:=by
  intro n m hnm
  intro r hr
  exact ⟨((inv_le_inv₀ (by positivity : 0<(2:ℝ)^m) (by positivity : 0<(2:ℝ)^n)).mpr (pow_le_pow_right₀ (by norm_num:1≤(2:ℝ)) hnm)).trans hr.1,
    hr.2.trans (pow_le_pow_right₀ (by norm_num:1≤(2:ℝ)) (by omega))⟩
lemma actualExhaust_covers {r:ℝ}(hr:0< r):∃N:ℕ,r∈actualExhaustBand N:=by
  have H:Tendsto (fun n:ℕ=>((2:ℝ)^n)⁻¹) atTop (𝓝 0):=
    tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt (by norm_num:1<(2:ℝ)))
  have H':Tendsto (fun n:ℕ=>(2:ℝ)^(n+1)) atTop atTop:=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num:1<(2:ℝ))).comp (tendsto_add_atTop_nat 1)
  obtain ⟨n,hn,hn'⟩:=((H.eventually (Iio_mem_nhds hr)).and (H'.eventually_ge_atTop r)).exists
  exact ⟨n,hn.le,hn'⟩

def exhaustBallVol (d N:ℕ):ℝ:=(volume (ball (0:X d) (((2:ℝ)^N)⁻¹))).toReal
lemma exhaustBallVol_pos (d N:ℕ):0< exhaustBallVol d N:=
  ENNReal.toReal_pos (measure_ball_pos volume _ (actualExhaust_lo_pos N)).ne' measure_ball_lt_top.ne

/-- Uniform true fixed-positive-radius L¹ receiver, with no continuity
assumption on either input. -/
theorem actual_bandValue_L1_bound {f g:X d→ℝ} (hf:Integrable f volume)(hg:Integrable g volume)
    {r₀:ℝ}(hr₀:0< r₀) {J:Set ℝ}(hJ:∀r∈J,r₀≤ r) (α:ℝ)(x:X d)
    {z:ℝ×X d}(hz:z∈bandParam J α):
    |bandValue f x z-bandValue g x z|≤
      (∫y,|f y-g y| ∂volume)/(volume (ball (0:X d) r₀)).toReal:=by
  have hr:=hr₀.trans_le (hJ z.1 hz.1)
  unfold bandValue
  rw [unitAvg_eq_ballAvg _ _ hr,unitAvg_eq_ballAvg _ _ hr]
  let c:=x-z.1 • z.2
  have H:=R136.ballAvg_sub_abs_le (z:=c) (s:=z.1) hf.integrableOn hg.integrableOn
  refine H.trans ?_
  have hI: (∫ y in ball c z.1,|f y-g y| ∂volume)≤∫ y,|f y-g y| ∂volume:=
    setIntegral_le_integral ((hf.sub hg).abs) (Eventually.of_forall fun _=>abs_nonneg _)
  have hV:(volume (ball (0:X d) r₀)).toReal≤(volume (ball c z.1)).toReal:=by
    have he:volume (ball c z.1)=volume (ball (0:X d) z.1):=by
      rw [R136.volume_ball_scale c hr,R136.volume_ball_scale (0:X d) hr]
    rw [he]
    exact ENNReal.toReal_mono measure_ball_lt_top.ne (measure_mono (ball_subset_ball (hJ z.1 hz.1)))
  have hV0:0<(volume (ball (0:X d) r₀)).toReal:=
    ENNReal.toReal_pos (measure_ball_pos volume _ hr₀).ne' measure_ball_lt_top.ne
  exact (div_le_div_of_nonneg_right hI ENNReal.toReal_nonneg).trans
    (div_le_div_of_nonneg_left (integral_nonneg fun _=>abs_nonneg _) hV0 hV)

lemma actual_band_bddAbove {g:X d→ℝ}(hg:Integrable g volume) {r₀:ℝ}(hr₀:0< r₀)
    {J:Set ℝ}(hJ:∀r∈J,r₀≤ r)(α:ℝ)(x:X d):
    BddAbove (bandValue g x '' bandParam J α):=by
  refine ⟨(∫y,|g y| ∂volume)/(volume (ball (0:X d) r₀)).toReal,?_⟩
  rintro _ ⟨z,hz,rfl⟩
  have H:=actual_bandValue_L1_bound hg (integrable_zero (X d) ℝ volume : Integrable (fun _:X d=>(0:ℝ)) volume) hr₀ hJ α x hz
  have h0:bandValue (0 : X d → ℝ) x z=0:=by
    unfold bandValue
    rw [unitAvg_eq_ballAvg _ _ (hr₀.trans_le (hJ z.1 hz.1))]
    simp [R136.ballAvg]
  rw [h0] at H
  exact (le_abs_self _).trans (by simpa using H)

/-- Every actual restricted band is uniformly stable under L¹
approximation, with the exact reciprocal smallest ball volume. -/
theorem actual_signedBand_L1_bound {f g:X d→ℝ} (hf:Integrable f volume)(hg:Integrable g volume)
    {r₀:ℝ}(hr₀:0< r₀) {J:Set ℝ}(hJ:∀r∈J,r₀≤ r)(hJn:J.Nonempty)
    {α:ℝ}(hα:0≤α)(x:X d):
    |signedBand J α f x-signedBand J α g x|≤
      (∫y,|f y-g y| ∂volume)/(volume (ball (0:X d) r₀)).toReal:=by
  let C:ℝ:=(∫y,|f y-g y| ∂volume)/(volume (ball (0:X d) r₀)).toReal
  have hb:=bandParam_nonempty (d:=d) hJn hα
  have hfB:=actual_band_bddAbove hf hr₀ hJ α x
  have hgB:=actual_band_bddAbove hg hr₀ hJ α x
  have hLeft:signedBand J α f x≤ signedBand J α g x+C:=by
    unfold signedBand
    apply csSup_le (hb.image _)
    rintro _ ⟨z,hz,rfl⟩
    have H:=actual_bandValue_L1_bound hf hg hr₀ hJ α x hz
    have h:=le_csSup hgB ⟨z,hz,rfl⟩
    linarith [le_abs_self (bandValue f x z-bandValue g x z)]
  have hRight:signedBand J α g x≤ signedBand J α f x+C:=by
    unfold signedBand
    apply csSup_le (hb.image _)
    rintro _ ⟨z,hz,rfl⟩
    have H:=actual_bandValue_L1_bound hf hg hr₀ hJ α x hz
    have h:=le_csSup hfB ⟨z,hz,rfl⟩
    linarith [neg_abs_le (bandValue f x z-bandValue g x z)]
  exact abs_le.mpr ⟨by linarith,by linarith⟩

lemma actual_bandValue_nonneg {g:X d→ℝ} (hN:∀y,0≤ g y)(x:X d)(z:ℝ×X d)(hr:0< z.1):
    0≤ bandValue g x z:=by
  unfold bandValue
  rw [unitAvg_eq_ballAvg _ _ hr]
  exact div_nonneg (integral_nonneg hN) ENNReal.toReal_nonneg

lemma actual_exhaustBand_nonneg {g:X d→ℝ} (hg:Integrable g volume)(hN:∀y,0≤ g y)
    {α:ℝ}(hα:0≤α)(N:ℕ)(x:X d):0≤ signedBand (actualExhaustBand N) α g x:=by
  obtain ⟨z,hz⟩:=bandParam_nonempty (d:=d) (actualExhaust_nonempty N) hα
  exact (actual_bandValue_nonneg hN x z ((actualExhaust_lo_pos N).trans_le hz.1.1)).trans
    (le_csSup (actual_band_bddAbove hg (actualExhaust_lo_pos N) (fun _ (h : _ ∈ actualExhaustBand N)=>h.1) α x) ⟨z,hz,rfl⟩)

lemma actual_exhaustBand_mono {g:X d→ℝ} (hg:Integrable g volume)
    {α:ℝ}(hα:0≤α)(x:X d):Monotone (fun N=>signedBand (actualExhaustBand N) α g x):=by
  intro n m hnm
  unfold signedBand
  apply csSup_le ((bandParam_nonempty (d:=d) (actualExhaust_nonempty n) hα).image _)
  rintro _ ⟨z,hz,rfl⟩
  exact le_csSup (actual_band_bddAbove hg (actualExhaust_lo_pos m) (fun _ (h : _ ∈ actualExhaustBand m)=>h.1) α x)
    ⟨z,⟨actualExhaust_mono hnm hz.1,hz.2⟩,rfl⟩

lemma actual_ballAvg_ofReal {g:X d→ℝ}(hg:Integrable g volume)(hN:∀y,0≤ g y)(y:X d)
    {r:ℝ}(hr:0< r):ENNReal.ofReal (R136.ballAvg g y r)=R136.posBallAvg (fun x=>ENNReal.ofReal (g x)) y r:=by
  rw [R136.posBallAvg_real_local hg.locallyIntegrable hN y hr]
  unfold R136.ballAvg R136.realBallMean
  rw [div_eq_mul_inv,mul_comm]

/-- True all-radii maximal supremum is exactly the monotone supremum
of the actual symmetric compact dyadic radius bands, including infinite
values; no continuity or selection assumption on the input. -/
theorem actual_exhaustBand_sup {g:X d→ℝ}(hg:Integrable g volume)(hN:∀y,0≤ g y)
    {α:ℝ}(hα:0≤α)(x:X d):
    (⨆N:ℕ,ENNReal.ofReal (signedBand (actualExhaustBand N) α g x))=
      R136.posMax α (fun y=>ENNReal.ofReal (g y)) x:=by
  let M:=R136.posMax α (fun y=>ENNReal.ofReal (g y)) x
  apply le_antisymm
  · apply iSup_le
    intro N
    by_cases hMt:M=⊤
    · exact le_top.trans_eq hMt.symm
    · have H:signedBand (actualExhaustBand N) α g x≤ M.toReal:=by
        unfold signedBand
        apply csSup_le ((bandParam_nonempty (d:=d) (actualExhaust_nonempty N) hα).image _)
        rintro _ ⟨z,hz,rfl⟩
        have hr:0< z.1:=(actualExhaust_lo_pos N).trans_le hz.1.1
        have hn:‖z.2‖≤α:=by simpa [mem_closedBall,dist_zero_right] using hz.2
        have hxy:dist (x-z.1 • z.2) x≤α*z.1:=by
          rw [dist_eq_norm,show x-z.1 • z.2-x=-(z.1 • z.2) by abel,norm_neg,norm_smul,Real.norm_of_nonneg hr.le,mul_comm]
          exact mul_le_mul_of_nonneg_right hn hr.le
        have H:=R136.posAvg_le_max (g:=fun y=>ENNReal.ofReal (g y)) hr hxy
        unfold bandValue
        rw [unitAvg_eq_ballAvg _ _ hr]
        have H':ENNReal.ofReal (R136.ballAvg g (x-z.1 • z.2) z.1)≤ ENNReal.ofReal M.toReal:=by
          rw [actual_ballAvg_ofReal hg hN _ hr,ENNReal.ofReal_toReal hMt]
          exact H
        exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp H'
      exact (ENNReal.ofReal_le_ofReal H).trans_eq (ENNReal.ofReal_toReal hMt)
  · apply le_of_not_gt
    intro hbad
    obtain ⟨r,hr,y,hxy,havg⟩:=R136.posMax_witness hbad
    obtain ⟨N,hN'⟩:=actualExhaust_covers hr
    let z:ℝ×X d:=(r,r⁻¹ • (x-y))
    have hNorm:‖z.2‖≤α:=by
      change ‖r⁻¹ • (x-y)‖≤α
      rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hr.le)]
      have H:‖x-y‖≤α*r:=by simpa [dist_eq_norm,norm_sub_rev] using hxy
      rw [mul_comm,←div_eq_mul_inv]
      exact (div_le_iff₀ hr).mpr H
    have hz:z∈bandParam (actualExhaustBand N) α:=⟨hN',by simpa using hNorm⟩
    have he:x-z.1 • z.2=y:=by
      change x-r • (r⁻¹ • (x-y))=y
      rw [smul_smul,mul_inv_cancel₀ hr.ne',one_smul,sub_sub_cancel]
    have H:=le_csSup (actual_band_bddAbove hg (actualExhaust_lo_pos N) (fun _ (h : _ ∈ actualExhaustBand N)=>h.1) α x) ⟨z,hz,rfl⟩
    unfold bandValue at H
    rw [he,unitAvg_eq_ballAvg _ _ hr] at H
    have HH: R136.posBallAvg (fun y=>ENNReal.ofReal (g y)) y r≤ ENNReal.ofReal (signedBand (actualExhaustBand N) α g x):=by
      rw [←actual_ballAvg_ofReal hg hN _ hr]
      exact ENNReal.ofReal_le_ofReal H
    exact (not_lt_of_ge (HH.trans (le_iSup (fun N:ℕ=>ENNReal.ofReal (signedBand (actualExhaustBand N) α g x)) N))) havg

/-- At each point of finite actual maximal value the real compact-band
values converge to the actual real maximal value monotonically. -/
theorem actual_exhaustBand_tendsto {g:X d→ℝ}(hg:Integrable g volume)(hN:∀y,0≤ g y)
    {α:ℝ}(hα:0≤α)(x:X d)(hM:R136.posMax α (fun y=>ENNReal.ofReal (g y)) x≠⊤):
    Tendsto (fun N=>signedBand (actualExhaustBand N) α g x) atTop (𝓝 (maxReal α g x)):=by
  have H:=tendsto_atTop_iSup (f:=fun N:ℕ=>ENNReal.ofReal (signedBand (actualExhaustBand N) α g x))
    (fun n m h=>ENNReal.ofReal_le_ofReal (actual_exhaustBand_mono hg hα x h))
  rw [actual_exhaustBand_sup hg hN hα x] at H
  have H':= (ENNReal.continuousAt_toReal hM).tendsto.comp H
  exact H'.congr (fun n=>ENNReal.toReal_ofReal (actual_exhaustBand_nonneg hg hN hα n x))

lemma actual_exhaustBand_le_max {g:X d→ℝ}(hg:Integrable g volume)(hN:∀y,0≤ g y)
    {α:ℝ}(hα:0≤α)(x:X d)(hM:R136.posMax α (fun y=>ENNReal.ofReal (g y)) x≠⊤)(N:ℕ):
    signedBand (actualExhaustBand N) α g x ≤ maxReal α g x:=by
  have H:=le_iSup (fun N:ℕ=>ENNReal.ofReal (signedBand (actualExhaustBand N) α g x)) N
  rw [actual_exhaustBand_sup hg hN hα x] at H
  have HH:=ENNReal.toReal_mono hM H
  rw [ENNReal.toReal_ofReal (actual_exhaustBand_nonneg hg hN hα N x)] at HH
  exact HH

end
end R17

end

/-! ## R17.CompactBands -/

@[expose] public section

namespace R17
open MeasureTheory Set Metric Real Filter
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1300000
variable {d:ℕ} [Nonempty (Fin d)]

/-- Every literal average vanishes if its samples miss the support. -/
theorem unitAvg_eq_zero_of_far {g:X d→ℝ} {R r:ℝ} (c:X d)
    (hS:tsupport g⊆closedBall 0 R) (hr:0≤ r) (hc:R+r<‖c‖) :
    unitAvg g c r=0 := by
  unfold unitAvg R136.ballAvg
  have h : ∀ u∈ball (0:X d) 1,g (c+r • u)=0 := by
    intro u hu
    have hn:‖u‖<1:=by simpa using hu
    by_contra hnon
    have H:=hS (subset_tsupport g hnon)
    have H' : ‖c+r • u‖≤ R:=by simpa using H
    have htri : ‖c‖≤‖c+r • u‖+‖r • u‖:=by simpa using norm_sub_le (c+r • u) (r • u)
    rw [norm_smul,Real.norm_of_nonneg hr] at htri
    nlinarith [mul_le_mul_of_nonneg_left hn.le hr]
  rw [setIntegral_eq_zero_of_forall_eq_zero h,zero_div]

/-- True compact support of the continuum-centre, compact bounded-radius
signed ball band of a compactly supported input. -/
theorem signedBand_compactSupport {g:X d→ℝ} (hg:Continuous g)
    (hS:HasCompactSupport g) {J:Set ℝ} (hJn:J.Nonempty) {α Rmax:ℝ}
    (hα:0≤α) (hRmax:0≤ Rmax) (hsub:J⊆Icc 0 Rmax):
    HasCompactSupport (signedBand J α g) := by
  obtain ⟨R,hR⟩:=(Metric.isBounded_iff_subset_closedBall (0:X d)).mp hS.isBounded
  let T:=R+(1+α)*Rmax
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:X d) T)
  intro x hx
  by_contra! hnot
  have hxR : T<‖x‖:=by
    apply lt_of_not_ge
    intro H;exact hnot (by simpa using H)
  have hzero : ∀ p∈bandParam J α,bandValue g x p=0 := by
    intro p hp
    have hr := (hsub hp.1).1
    have hrmax := (hsub hp.1).2
    have hb : ‖p.2‖≤α:=by simpa using hp.2
    have htri : ‖x‖≤‖x-p.1 • p.2‖+‖p.1 • p.2‖ := by
      simpa using norm_add_le (x-p.1 • p.2) (p.1 • p.2)
    rw [norm_smul,Real.norm_of_nonneg hr] at htri
    have H: R+p.1<‖x-p.1 • p.2‖ := by
      dsimp [T] at hxR
      nlinarith [mul_le_mul_of_nonneg_left hb hr,
        mul_le_mul_of_nonneg_left hrmax hα]
    exact unitAvg_eq_zero_of_far _ hR hr H
  have he : (bandValue g x '' bandParam (d:=d) J α)={0} := by
    ext a
    constructor
    · rintro ⟨p,hp,rfl⟩
      exact mem_singleton_iff.mpr (hzero p hp)
    · intro ha
      obtain ⟨p,hp⟩:=bandParam_nonempty (d:=d) hJn hα
      exact ⟨p,hp,(hzero p hp).trans (mem_singleton_iff.mp ha).symm⟩
  apply hx
  rw [signedBand,he,csSup_singleton]

/-- A single finite radius band really is locally and globally integrable
with integrable directional derivatives, before the uniform multiscale
variation estimate. -/
theorem actual_band_and_derivative_integrable {g:X d→ℝ} {K:ℝ≥0}
    (hg:LipschitzWith K g) (hS:HasCompactSupport g)
    {J:Set ℝ} (hJ:IsCompact J) (hJn:J.Nonempty) {α Rmax:ℝ}
    (hα:0≤α) (hRmax:0≤ Rmax) (hsub:J⊆Icc 0 Rmax) (w:X d):
    Integrable (signedBand J α g) volume ∧
      Integrable (fun x=>fderiv ℝ (signedBand J α g) x w) volume := by
  have hG:=signedBand_lipschitz hg hJ hJn hα
  have hGc:=signedBand_compactSupport hg.continuous hS hJn hα hRmax hsub
  refine ⟨hG.continuous.integrable_of_hasCompactSupport hGc,?_⟩
  exact integrable_of_compact_support_bounded
    (measurable_fderiv_apply_const ℝ (signedBand J α g) w).aestronglyMeasurable
    (hGc.fderiv_apply (𝕜:=ℝ) w)
    (mul_nonneg K.coe_nonneg (norm_nonneg _))
    (directional_derivative_norm_bound hG w)

end
end R17

end

/-! ## R17.ActualEndpointBVLimit -/

@[expose] public section
namespace R17
open MeasureTheory Set Metric Real Filter
open scoped ENNReal NNReal Topology Classical Gradient
noncomputable section
set_option maxHeartbeats 2200000
variable {d:ℕ} [Nonempty (Fin d)]

/-- Actual compact Lipschitz distributional test is bounded by its true
total pointwise gradient integral, even at nonsmooth maxima. -/
theorem compact_lipschitz_test_gradient_bound {f:X d→ℝ}{K:ℝ≥0}
    (hf:LipschitzWith K f)(hF:HasCompactSupport f)
    (φ:X d→ℝ)(hφ:ContDiff ℝ 1 φ)(hK:HasCompactSupport φ)
    {B:ℝ}(hB:0≤ B)(hb:∀x,|φ x|≤ B)(v:X d):
    ‖∫x,f x*fderiv ℝ φ x v ∂volume‖≤ B*‖v‖*(∫x,‖gradient f x‖ ∂volume):=by
  obtain ⟨L,hL⟩:=ContDiff.lipschitzWith_of_hasCompactSupport hK hφ (by norm_num)
  obtain ⟨M,hM⟩:=hF.exists_bound_of_continuous hf.continuous
  let M':ℝ≥0:=⟨max M 0,le_max_right _ _⟩
  let B':ℝ≥0:=⟨B,hB⟩
  have hM':∀x,‖f x‖≤ M':=fun x=>(hM x).trans (le_max_left _ _)
  have hB':∀x,‖φ x‖≤ B':=fun x=>by change ‖φ x‖≤B; rw [Real.norm_eq_abs]; exact hb x
  rw [lipschitz_product_IBP hf hL hM' hB' hK v,norm_neg,←integral_const_mul]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hI:Integrable (fun x=>φ x*fderiv ℝ f x v) volume:=
    (lipschitz_compact_direction_integrable hf hF v).bdd_mul (c:=B) hφ.continuous.aestronglyMeasurable
      (Filter.Eventually.of_forall (fun x=>by simpa [Real.norm_eq_abs] using hb x))
  apply integral_mono hI.norm ((lipschitz_compact_gradient_norm_integrable hf hF).const_mul (B*‖v‖))
  intro x
  change ‖φ x*fderiv ℝ f x v‖≤ B*‖v‖*‖gradient f x‖
  rw [norm_mul,Real.norm_eq_abs (φ x),gradient_norm_eq]
  have H:‖fderiv ℝ f x v‖≤‖fderiv ℝ f x‖*‖v‖:=(fderiv ℝ f x).le_opNorm v
  exact (mul_le_mul (hb x) H (norm_nonneg _) hB).trans_eq (by ring)

/-- The literal smooth compact dyadic-band premise of the source's
finite multiscale theorem. This is not a BV conclusion or axiom:
the separately verified smooth proof supplies this proposition. -/
def SmoothDyadicBandVariation (d:ℕ) (α C:ℝ):Prop:=
  ∀g:X d→ℝ,ContDiff ℝ 1 g→HasCompactSupport g→∀N:ℕ,
    (∫x,‖gradient (signedBand (actualExhaustBand N) α g) x‖ ∂volume)
      ≤ C*(∫x,‖gradient g x‖ ∂volume)

/-- Actual continuum all-radius maximal output for measurable
nonnegative BV data, derived from literal smooth multiscale bound.
The only loss 3d comes from the already-proved scalar Riesz–Markov
receiver converting bounded coordinate actions into a polar gradient. -/
theorem actual_endpoint_from_smooth_measurable (hd:2≤ d) {α C:ℝ}(hα:0≤α)(hC:0< C)
    (hSmooth:SmoothDyadicBandVariation d α C)
    {g:X d→ℝ}(hm:Measurable g)(hg:Integrable g volume)(hN:∀x,0≤ g x)
    (G:R136.PolarGradient univ g):
    LocallyIntegrable (maxReal α g) volume ∧
    ∃ K:R136.PolarGradient univ (maxReal α g),
      K.mass univ≤ ENNReal.ofReal (3*(d:ℝ)*C)*G.mass univ:=by
  let U:=maxReal α g
  have hUloc:LocallyIntegrable U volume:=actual_BV_max_locallyIntegrable hd hm hg hN G hα
  let δ:=fun n:ℕ=>1/((n:ℝ)+1)
  have hδ(n:ℕ):0<δ n:=by unfold δ;positivity
  have hδ1(n:ℕ):δ n≤1:=by
    unfold δ
    simpa only [div_one] using one_div_le_one_div_of_le (by norm_num:0<(1:ℝ))
      (show (1:ℝ)≤(n:ℝ)+1 by linarith [Nat.cast_nonneg (α:=ℝ) n])
  have hδT:Tendsto δ atTop (𝓝 0):=tendsto_one_div_add_atTop_nhds_zero_nat
  let ε:=fun n=>min (δ n) (exhaustBallVol d n*δ n)
  have hε(n:ℕ):0<ε n:=lt_min_iff.mpr ⟨hδ n,mul_pos (exhaustBallVol_pos d n) (hδ n)⟩
  have hεT:Tendsto ε atTop (𝓝 0):=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hδT (fun n=>(hε n).le) (fun _=>min_le_left _ _)
  choose f hfs hfK hfN hfE hfD using (fun n=>actual_BV_smooth_compact_approx hg hN G (hε n))
  have hfi(n:ℕ):Integrable (f n) volume:=(hfs n).continuous.integrable_of_hasCompactSupport (hfK n)
  let B:=fun n=>signedBand (actualExhaustBand n) α (f n)
  let V:=fun n=>signedBand (actualExhaustBand n) α g
  have hBL(n:ℕ):∃ K:ℝ≥0,LipschitzWith K (B n):=by
    obtain ⟨K,hK⟩:=ContDiff.lipschitzWith_of_hasCompactSupport (hfK n) (hfs n) (by norm_num)
    exact ⟨K,signedBand_lipschitz hK isCompact_Icc (actualExhaust_nonempty n) hα⟩
  choose KB hKB using hBL
  have hBC(n:ℕ):HasCompactSupport (B n):=by
    apply signedBand_compactSupport (hfs n).continuous (hfK n) (actualExhaust_nonempty n) hα
      (show 0≤(2:ℝ)^(n+1) by positivity)
    intro r hr
    exact ⟨(actualExhaust_lo_pos n).le.trans hr.1,hr.2⟩
  have hBE(n:ℕ):(∫x,‖gradient (B n) x‖ ∂volume)≤ C*((G.mass univ).toReal+ε n):=
    (hSmooth (f n) (hfs n) (hfK n) n).trans (mul_le_mul_of_nonneg_left (hfD n) hC.le)
  have hBV(n:ℕ)(x:X d):|B n x-V n x|≤δ n:=by
    have H:=actual_signedBand_L1_bound (hfi n) hg (actualExhaust_lo_pos n)
      (J:=actualExhaustBand n) (fun _ h=>h.1) (actualExhaust_nonempty n) hα x
    change |B n x-V n x|≤(∫y,|f n y-g y| ∂volume)/exhaustBallVol d n at H
    refine H.trans ?_
    apply (div_le_iff₀ (exhaustBallVol_pos d n)).mpr
    exact (hfE n).le.trans ((min_le_right _ _).trans_eq (mul_comm _ _))
  have hFinite:∀ᵐ x ∂volume,R136.posMax α (fun y=>ENNReal.ofReal (g y)) x≠⊤:=
    R136.apertureMax_ae_finite (by omega) hα _ (by
      rw [←ofReal_integral_eq_lintegral_ofReal hg (Eventually.of_forall hN)]
      exact ENNReal.ofReal_ne_top)
  have hAe:∀ᵐ x ∂volume,Tendsto (fun n=>B n x) atTop (𝓝 (U x)):=by
    filter_upwards [hFinite] with x hx
    have hDiff:Tendsto (fun n=>B n x-V n x) atTop (𝓝 0):=by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      simp only [sub_zero,Real.norm_eq_abs]
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hδT (fun _=>abs_nonneg _) (fun n=>hBV n x)
    have H:=hDiff.add (actual_exhaustBand_tendsto hg hN hα x hx)
    rw [zero_add] at H
    exact H.congr (fun n=>sub_add_cancel _ _)
  have hDom(n:ℕ):∀ᵐ x ∂volume,0≤ B n x∧B n x≤ U x+1:=by
    filter_upwards [hFinite] with x hx
    have H:=actual_exhaustBand_le_max hg hN hα x hx n
    exact ⟨actual_exhaustBand_nonneg (hfi n) (hfN n) hα n x,by linarith [le_abs_self (B n x-V n x),hBV n x,hδ1 n]⟩
  have hTestConv(φ:X d→ℝ)(hφ:ContDiff ℝ 1 φ)(hK:HasCompactSupport φ)(v:X d):
      Tendsto (fun n=>∫x,B n x*fderiv ℝ φ x v ∂volume) atTop
      (𝓝 (∫x,U x*fderiv ℝ φ x v ∂volume)):=by
    have hDomI:Integrable (fun x=>‖(U x+1)*fderiv ℝ φ x v‖) volume:=
      (R136.local_test_product_integrable (hUloc.add (locallyIntegrable_const 1)) φ hφ hK v).norm
    have hMeas(n:ℕ):AEStronglyMeasurable (fun x=>B n x*fderiv ℝ φ x v) volume:=
      ((hKB n).continuous.mul ((hφ.continuous_fderiv (by norm_num)).clm_apply continuous_const)).aestronglyMeasurable
    have hD(n:ℕ):∀ᵐ x ∂volume,‖B n x*fderiv ℝ φ x v‖≤‖(U x+1)*fderiv ℝ φ x v‖:=by
      filter_upwards [hDom n] with x hx
      have hUx:0≤ U x:=ENNReal.toReal_nonneg
      simp only [norm_mul,Real.norm_of_nonneg hx.1,Real.norm_of_nonneg (add_nonneg hUx (by norm_num:0≤(1:ℝ)))]
      exact mul_le_mul_of_nonneg_right hx.2 (norm_nonneg _)
    have hLim:∀ᵐ x ∂volume,Tendsto (fun n=>B n x*fderiv ℝ φ x v) atTop (𝓝 (U x*fderiv ℝ φ x v)):=by
      filter_upwards [hAe] with x hx
      exact hx.mul_const _
    exact tendsto_integral_of_dominated_convergence _ hMeas hDomI hD hLim
  let C₀:=C*(G.mass univ).toReal
  obtain ⟨K,hK⟩:=R136.actualGradient_of_sup_actions U hUloc (fun _=>C₀)
    (fun _=>mul_nonneg hC.le ENNReal.toReal_nonneg) (by
      intro i φ L hL hbound
      let v:=EuclideanSpace.single i (1:ℝ)
      have hv:‖v‖=1:=by simp [v]
      change ‖-(∫x,U x*fderiv ℝ φ.1 x v)‖≤ C₀*L
      rw [norm_neg]
      have hT: Tendsto (fun n=>‖∫x,B n x*fderiv ℝ φ.1 x v‖) atTop (𝓝 ‖∫x,U x*fderiv ℝ φ.1 x v‖):=
        (hTestConv φ.1 (φ.2.1.of_le (by norm_num)) φ.2.2 v).norm
      have hT':Tendsto (fun n=>L*C*((G.mass univ).toReal+ε n)) atTop (𝓝 (C₀*L)):=by
        have H:=((tendsto_const_nhds (x:=(G.mass univ).toReal)).add hεT).const_mul (L*C)
        simpa only [add_zero,C₀,mul_assoc,mul_left_comm,mul_comm] using H
      apply le_of_tendsto_of_tendsto' hT hT'
      intro n
      have H:=compact_lipschitz_test_gradient_bound (hKB n) (hBC n) φ.1 (φ.2.1.of_le (by norm_num)) φ.2.2 hL hbound v
      rw [hv,mul_one] at H
      exact H.trans ((mul_le_mul_of_nonneg_left (hBE n) hL).trans_eq (by ring)))
  refine ⟨hUloc,K,hK.trans_eq ?_⟩
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [show (d:ℝ≥0∞)=ENNReal.ofReal (d:ℝ) by simp,←ENNReal.ofReal_mul (by positivity)]
  unfold C₀
  rw [show (d:ℝ)*(3*(C*(G.mass univ).toReal))=3*(d:ℝ)*C*(G.mass univ).toReal by ring,
    ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_toReal G.finite.ne]

/-- Removes the measurable-representative restriction. All actual
integrable nonnegative BV data and true all-radius suprema are kept. -/
theorem actual_endpoint_from_smooth (hd:2≤ d) {α C:ℝ}(hα:0≤α)(hC:0< C)
    (hSmooth:SmoothDyadicBandVariation d α C)
    (g:X d→ℝ)(hg:Integrable g volume)(G:R136.PolarGradient univ g)(hN:∀x,0≤ g x):
    LocallyIntegrable (maxReal α g) volume ∧
    ∃ K:R136.PolarGradient univ (maxReal α g),
      K.mass univ≤ ENNReal.ofReal (3*(d:ℝ)*C)*G.mass univ:=by
  let g':=fun y=>|hg.1.mk g y|
  have hm':Measurable g':=hg.1.stronglyMeasurable_mk.measurable.abs
  have he:g=ᵐ[(volume:Measure (X d))]g':=by
    filter_upwards [hg.1.ae_eq_mk] with y hy
    unfold g'
    rw [←hy,abs_of_nonneg (hN y)]
  have hi':Integrable g' volume:=hg.congr he
  have h:=R136.posMax_ae_congr_all (he.fun_comp ENNReal.ofReal) α
  have hU:maxReal α g=maxReal α g':=by
    funext x
    exact congrArg ENNReal.toReal (congrFun h x)
  have H:=actual_endpoint_from_smooth_measurable hd hα hC hSmooth hm' hi' (fun _=>abs_nonneg _)
    (R136.polarGradient_ae_congr G he)
  rw [hU]
  exact H

/-- Uniform quantified actual positive-aperture result once the actual
smooth theorem has supplied a constant uniform over [a,A]. -/
theorem actual_positive_aperture_BV_after_smooth (hd:2≤ d)(a A:ℝ)(ha:0< a)(hA:a≤ A)
    (hSmooth:∃ C:ℝ,0< C ∧ ∀α:ℝ,a≤α→α≤ A→SmoothDyadicBandVariation d α C):
    ∃ C:ℝ,0< C ∧ ∀α:ℝ,a≤α→α≤ A→∀u:X d→ℝ,Integrable u volume→
      ∀Gu:R136.PolarGradient univ u,(∀x,0≤ u x)→
      let U:=fun x=>(R136.posMax α (fun y=>ENNReal.ofReal (u y)) x).toReal
      LocallyIntegrable U volume ∧ ∃ GU:R136.PolarGradient univ U,
        GU.mass univ≤ ENNReal.ofReal C*Gu.mass univ:=by
  obtain ⟨C,hC,hB⟩:=hSmooth
  refine ⟨3*(d:ℝ)*C,by positivity,?_⟩
  intro α haa hAA u hu Gu hN
  exact actual_endpoint_from_smooth hd (ha.le.trans haa) hC (hB α haa hAA) u hu Gu hN

end
end R17

end

/-! ## R17.TerminalSuffixOccupation -/

@[expose] public section

namespace R17
open Finset Real
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 2200000
variable {I:Type*} [Fintype I] [DecidableEq I]

/-- Exchange arbitrary signed finite suffix rewards with initial
birth-time prefixes. This is purely a finite exact sum identity. -/
theorem suffix_prefix_exchange (N:ℕ) (P:ℕ→I→ℝ) (C:ℕ→I→ℝ):
    (∑q:I,∑m∈range (N+1),P m q*(∑k∈Icc m N,C k q))=
      ∑k∈range (N+1),∑q:I,(∑m∈range (k+1),P m q)*C k q:=by
  have H:∀m:(ℕ),Icc m N=(range (N+1)).filter (fun k=>m≤ k):=by
    intro m
    ext k
    simp only [mem_Icc,mem_filter,mem_range]
    omega
  calc
    _=∑q:I,∑m∈range (N+1),∑k∈range (N+1),P m q*(if m≤ k then C k q else 0):=by
      simp_rw [H,sum_filter,mul_sum]
    _=∑q:I,∑k∈range (N+1),∑m∈range (N+1),P m q*(if m≤ k then C k q else 0):=by
      apply sum_congr rfl
      intro q _
      rw [sum_comm]
    _=∑k∈range (N+1),∑q:I,∑m∈range (N+1),P m q*(if m≤ k then C k q else 0):=sum_comm
    _=_:=by
      apply sum_congr rfl
      intro k hk
      apply sum_congr rfl
      intro q hq
      simp_rw [mul_ite,mul_zero]
      rw [←sum_filter,←sum_mul]
      have he:(range (N+1)).filter (fun m=>m≤ k)=range (k+1):=by
        ext m
        have hk':=mem_range.mp hk
        simp only [mem_filter,mem_range]
        omega
      rw [he]
/-- Exact occupation of the actual terminal refinement tree, for all
suffix times and arbitrary actual prefix observables, including marks
that depend on the entire preceding refinement prefix. -/
theorem terminalBirth_suffix_occupation (parent:I→Option I) (a:I→ℝ) (lev:I→ℕ) (N:ℕ)
    (hlev:∀p q,parent q=some p→lev q=lev p+1)
    (hN:∀p,lev p≤ N) (ha:∀p,0≤ a p)
    (hgrowth:∀p,lev p< N→ a p≤ childTotal parent a p)
    (f:ℕ→I→ℝ):
    (∑q:I,∑m∈range (N+1),terminalBirthMass parent a lev N m q*
      (∑k∈Icc m N,ancestralPullback parent (f k) (N-k) q))=
      ∑k∈range (N+1),∑q∈univ.filter (fun q=>lev q=k),a q*f k q:=by
  rw [suffix_prefix_exchange]
  apply sum_congr rfl
  intro k hk
  exact terminalBirth_occupation parent a lev N k (by have H:=mem_range.mp hk;omega) hlev hN ha hgrowth (f k)

lemma terminalBirthMass_le_arrival (parent:I→Option I) (a:I→ℝ) (lev:I→ℕ) (N:ℕ)
    (ha:∀p,0≤ a p) (hgrowth:∀p q,parent q=some p→ a p≤ childTotal parent a p)
    (m:ℕ) (q:I):
    terminalBirthMass parent a lev N m q≤ arrival parent a lev N q:=by
  have H:=single_le_sum (s:=range (m+1)) (fun j _=>terminalBirthMass_nonneg parent a lev N ha hgrowth j q)
    (mem_range.mpr (Nat.lt_succ_self m))
  rw [terminalBirthMass_partial] at H
  exact H.trans (cappedArrival_le_arrival parent a lev m ha hgrowth N q)

/-- A positive terminal-born mass lies at the true final level and has
a strictly positive prescribed prefix mass. In particular zero
interpolation paths can never create bogus terminal geometry. -/
lemma terminalBirthMass_positive_support (parent:I→Option I) (a:I→ℝ) (lev:I→ℕ) (N:ℕ)
    (hlev:∀p q,parent q=some p→lev q=lev p+1)
    (ha:∀p,0≤ a p) (hgrowth:∀p q,parent q=some p→ a p≤ childTotal parent a p)
    (m:ℕ) (q:I) (h:0< terminalBirthMass parent a lev N m q):
    lev q=N∧0< a q:=by
  have H:=h.trans_le (terminalBirthMass_le_arrival parent a lev N ha hgrowth m q)
  rw [arrival_occupation parent a lev hlev] at H
  split_ifs at H with he
  · exact ⟨he,H⟩
  · linarith

lemma prefixAt_parent {N k:ℕ} (hk:k+1≤ N) (p:Fin (k+2)→I):
    prefixParent (prefixAt hk p)=some (prefixAt (show k≤ N by omega) (Fin.init p)):=by
  have H:prefixChild (prefixAt (show k≤ N by omega) (Fin.init p)) (by change k< N;omega)
      (p (Fin.last (k+1)))=prefixAt hk p:=by
    change (⟨⟨k+1,_⟩,Fin.snoc (Fin.init p) (p (Fin.last (k+1)))⟩:PrefixNode N I)=_
    rw [Fin.snoc_init_self]
    rfl
  rw [←H,prefixParent_child]

/-- The true ancestor pullback on an actual prefix is evaluation on its
literal truncated tuple, including all earlier labels. -/
theorem prefixAt_ancestor {N:ℕ} (f:PrefixNode N I→ℝ):
    ∀l k (hl:l≤ k) (hk:k≤ N) (p:Fin (k+1)→I),
    ancestralPullback prefixParent f l (prefixAt hk p)=
      f (prefixAt (show k-l≤ N by omega) (fun j:Fin (k-l+1)=>p ⟨j.val,by have H:=j.isLt;omega⟩)):=by
  intro l
  induction l with
  | zero=>
    intro k hl hk p
    rw [ancestralPullback]
    congr
  | succ l ih=>
    intro k hl hk p
    cases k with
    | zero=>omega
    | succ k=>
      rw [ancestralPullback_parent prefixParent f l (prefixAt_parent hk p),
        ih k (by omega) (by omega) (Fin.init p)]
      have H:k-l=k+1-(l+1):=by omega
      apply congrArg f
      refine prefixNode_ext (by exact H) ?_
      intro j
      rfl

end
end R17

end

/-! ## R17.PathNeighborhoodTransfer -/

@[expose] public section

namespace R17
open Finset Real Metric
open scoped BigOperators Classical NNReal ENNReal
noncomputable section
set_option maxHeartbeats 2500000
variable {d M:ℕ} [Nonempty (Fin d)] {I:Type*} [Fintype I] [DecidableEq I]

lemma euclidean_norm_le_coord_sum (v:X d):‖v‖≤∑i:Fin d,|v i|:=by
  have he:(∑i:Fin d,v i • EuclideanSpace.single i (1:ℝ))=v:=by
    ext j
    change EuclideanSpace.proj j (∑i:Fin d,v i • EuclideanSpace.single i (1:ℝ))=v j
    rw [map_sum]
    change (∑i:Fin d,(v i • EuclideanSpace.single i (1:ℝ)) j)=v j
    simp only [PiLp.smul_apply,PiLp.single_apply,smul_eq_mul]
    rw [sum_eq_single j]
    · simp
    · intro i hi hne;simp [Ne.symm hne]
    · simp
  conv_lhs=>rw [←he]
  refine (norm_sum_le _ _).trans_eq ?_
  simp [norm_smul,EuclideanSpace.single, PiLp.norm_single,Real.norm_eq_abs]

lemma halvingScale_ratio (s:ℕ→ℝ) (hs:∀k,0< s k) (hhalf:∀k,s (k+1)=s k/2)
    {l j:ℕ} (hl:l≤ j):
    s j/s l=(1/2:ℝ)^(j-l):=by
  induction j,hl using Nat.le_induction with
  | base=>simp [(hs l).ne']
  | succ j hj ih=>
    rw [hhalf,show s j/2/s l=(s j/s l)/2 by ring,ih,show j+1-l=j-l+1 by omega,pow_succ]
    ring

lemma halvingScale_mono (s:ℕ→ℝ) (hs:∀k,0< s k) (hhalf:∀k,s (k+1)=s k/2)
    {l j:ℕ} (hl:l≤ j):s j≤ s l:=by
  induction j,hl using Nat.le_induction with
  | base=>exact le_rfl
  | succ j hj ih=>rw [hhalf];linarith [hs j]

lemma path_endpoint_distance {N:ℕ} (s:ℕ→ℝ) (hs:∀k,0< s k) (hhalf:∀k,s (k+1)=s k/2)
    (p:Fin (N+1)→LatticeIndex d M)
    (hp:prefixCoeff (fun l p q=>interpolationCoeff (s l) p.1 q.1) N p≠0)
    {k:ℕ} (hk:k≤ N) (x:X d)
    (hx:∀i,|x i-gridCenter (s k) (p ⟨k,by omega⟩).1 i|≤24*s k):
    ‖x-gridCenter (s N) (p (Fin.last N)).1‖≤25*(d:ℝ)*s k:=by
  refine (euclidean_norm_le_coord_sum _).trans ?_
  have H:∀i:Fin d,|(x-gridCenter (s N) (p (Fin.last N)).1) i|≤25*s k:=by
    intro i
    change |x i-gridCenter (s N) (p (Fin.last N)).1 i|≤_
    have H1:=refinementPath_center_drop s hs hhalf N p hp k hk i
    exact (abs_sub_le _ (gridCenter (s k) (p ⟨k,by omega⟩).1 i) _).trans
      ((add_le_add (hx i) H1).trans (by linarith [hs N]))
  refine (sum_le_sum fun i _=>H i).trans_eq ?_
  simp [nsmul_eq_mul]
  ring

lemma path_active_neighborhood {N:ℕ} (s:ℕ→ℝ)
    (hs:∀k,0< s k) (hhalf:∀k,s (k+1)=s k/2)
    (p:Fin (N+1)→LatticeIndex d M)
    (hp:prefixCoeff (fun l p q=>interpolationCoeff (s l) p.1 q.1) N p≠0)
    {l k:ℕ} (hl:l≤ k) (hk:k≤ N) (x:X d)
    (hx:∀i,|x i-gridCenter (s k) (p ⟨k,by omega⟩).1 i|≤24*s k)
    (z:LatticeIndex d M) (hz:tensorHat (s l) z.1 x≠0∨
      tensorHat (s l) z.1 (gridCenter (s N) (p (Fin.last N)).1)≠0):
    z∈gridNeighborhood 80 (p ⟨l,by omega⟩):=by
  apply mem_filter.mpr
  refine ⟨mem_univ _,?_⟩
  have H:∀i,|(z.1 i:ℝ)-((p ⟨l,by omega⟩).1 i:ℝ)|≤51:=by
    rcases hz with hz|hz
    · exact refinementPath_active_near s hs hhalf p hp hl hk x z hx hz
    · apply refinementPath_active_near s hs hhalf p hp (hl.trans hk) le_rfl _ z _ hz
      intro i
      have H:|gridCenter (s N) (p (Fin.last N)).1 i-gridCenter (s N) (p ⟨N,by omega⟩).1 i|=0:=by simp [Fin.last]
      rw [H]
      exact mul_nonneg (by norm_num) (hs N).le
  intro i
  have H1: |z.1 i-(p ⟨l,by omega⟩).1 i|≤(51:ℤ):=by exact_mod_cast H i
  change |(p ⟨l,by omega⟩).1 i-z.1 i|≤(80:ℤ)
  rw [abs_sub_comm]
  exact H1.trans (by norm_num)

/-- Quantitative path-endpoint to an actual receiver at any earlier
level. All spatial directions, row weights, defects, and derivative
costs refer to the real grid and the source clipped Markov process.
Only the explicit padded-interior and differentiability hypotheses
remain geometric/local assumptions here. -/
theorem pathNeighborhood_cost {N:ℕ} (s:ℕ→ℝ)
    (hs:∀k,0< s k) (hhalf:∀k,s (k+1)=s k/2)
    {τ:ℝ} (hτ:0<τ) (z₀:LatticeIndex d M) (lab:I→X d)
    (a:ℕ→LatticeIndex d M→ℝ) (θ:ℕ→LatticeIndex d M→X d)
    (ν:ℕ→LatticeIndex d M→I)
    (u:I→ℝ) (hu:∀i,0≤ u i)
    (p:Fin (N+1)→LatticeIndex d M)
    (hp:prefixCoeff (fun l p q=>interpolationCoeff (s l) p.1 q.1) N p≠0)
    {k:ℕ} (hk:k≤ N) (x:X d)
    (hx:∀i,|x i-gridCenter (s k) (p ⟨k,by omega⟩).1 i|≤24*s k)
    (hxin:∀l≤ k,∀i,|x i|< s l*(M:ℝ))
    (hyin:∀l≤ k,∀i,|gridCenter (s N) (p (Fin.last N)).1 i|< s l*(M:ℝ))
    (hdiff:∀l≤ k,∀z,DifferentiableAt ℝ (paddedHat (s l) z₀ z) x)
    {j:ℕ} (hj:j≤ k):
    let y:=gridCenter (s N) (p (Fin.last N)).1
    let Θ:=fun l=>preferredDirection (a l) (θ l)
    let P:=fun l=>gridMixedRow (s l) τ z₀ lab (Θ l) (ν l) l x
    let Q:=fun l=>gridMixedRow (s l) τ z₀ lab (Θ l) (ν l) l y
    let c:=fun l i=>gridMixedRate (s l) τ z₀ lab (Θ l) l y i+
      spatialDefect (a l) (θ l) (p ⟨min l N,by omega⟩)
    let C:=rowCompareConstant d τ*(1+25*(d:ℝ))
    (∑i,marginals P u j i*gridMixedCost (s j) τ z₀ lab (Θ j) (ν j) j x i)≤
      (C+rowCap d*C)*pastDecay (fun l=>∑i,marginals Q u l i*c l i) (j+1):=by
  let y:=gridCenter (s N) (p (Fin.last N)).1
  let Θ:=fun l=>preferredDirection (a l) (θ l)
  let P:=fun l=>gridMixedRow (s l) τ z₀ lab (Θ l) (ν l) l x
  let Q:=fun l=>gridMixedRow (s l) τ z₀ lab (Θ l) (ν l) l y
  let c:=fun l i=>gridMixedRate (s l) τ z₀ lab (Θ l) l y i+
      spatialDefect (a l) (θ l) (p ⟨min l N,by omega⟩)
  let C:=rowCompareConstant d τ*(1+25*(d:ℝ))
  let V:=fun l i=>if l≤ k then gridMixedCost (s l) τ z₀ lab (Θ l) (ν l) l x i else 0
  have hC:0≤ C:=by unfold C;exact mul_nonneg (rowCompareConstant_nonneg d τ) (by positivity)
  have hB:0≤ rowCap d:=by unfold rowCap;positivity
  have hV:∀l i,0≤ V l i∧V l i≤ rowCap d:=by
    intro l i
    unfold V
    split_ifs with hl
    · exact ⟨gridMixedCost_nonneg (hs l) z₀ lab _ _ l x i,
        gridMixedCost_cap (hs l) hτ z₀ lab _ _ l (hxin l hl) (hdiff l hl) i⟩
    · exact ⟨le_rfl,hB⟩
  have hc:∀l i,0≤ c l i:=fun l i=>add_nonneg (gridMixedRate_nonneg _ _ _ _ _ _ _ _)
    (spatialDefect_nonneg _ _ _)
  have Hcompare:∀l≤ k,∀i,
      gridMixedCost (s l) τ z₀ lab (Θ l) (ν l) l x i≤ rowCompareConstant d τ*c l i∧
      rowL1 (P l i) (Q l i)≤ rowCompareConstant d τ*(‖x-y‖/s l)*c l i:=by
    intro l hl i
    have H:=gridMixedRow_compare (hs l) hτ z₀ (p ⟨l,by omega⟩) lab (a l) (θ l) (ν l) l
      (hxin l hl) (hyin l hl) (path_active_neighborhood s hs hhalf p hp hl hk x hx) (hdiff l hl) i
    have hm:min l N=l:=min_eq_left (hl.trans hk)
    unfold c
    -- cast-proof irrelevance yields the literal same prefix label.
    have he:(p ⟨min l N,by omega⟩)=p ⟨l,by omega⟩:=by congr 1;apply Fin.ext;exact hm
    rw [he]
    exact H
  have hrow:∀i,V j i≤ C*c j i:=by
    intro i
    unfold V
    rw [if_pos hj]
    refine (Hcompare j hj i).1.trans ?_
    apply mul_le_mul_of_nonneg_right _ (hc j i)
    unfold C
    have H:(1:ℝ)≤1+25*(d:ℝ):=by linarith [show 0≤25*(d:ℝ) by positivity]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left H (rowCompareConstant_nonneg d τ)
  have hD:∀l< j,∀i,rowL1 (P l i) (Q l i)≤ C*(1/2:ℝ)^(j-l)*c l i:=by
    intro l hl i
    have Hl: l≤ k:=hl.le.trans hj
    have Hdist:=path_endpoint_distance s hs hhalf p hp hk x hx
    have Hmono:=halvingScale_mono s hs hhalf hj
    have Hd:‖x-y‖/s l≤25*(d:ℝ)*(1/2:ℝ)^(j-l):=by
      rw [←halvingScale_ratio s hs hhalf hl.le]
      apply (div_le_iff₀ (hs l)).mpr
      have H:=mul_le_mul_of_nonneg_left Hmono (by positivity : 0≤25*(d:ℝ))
      change ‖x-y‖≤25*(d:ℝ)*s k at Hdist
      refine (Hdist.trans H).trans_eq ?_
      field_simp [(hs l).ne']
    refine (Hcompare l Hl i).2.trans ?_
    have Cn:=rowCompareConstant_nonneg d τ
    have H1:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left Hd Cn) (hc l i)
    have H2:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (show 25*(d:ℝ)≤1+25*(d:ℝ) by linarith) Cn)
      (show 0≤(1/2:ℝ)^(j-l) by positivity)) (hc l i)
    refine H1.trans ?_
    calc
      _=rowCompareConstant d τ*(25*(d:ℝ))*(1/2:ℝ)^(j-l)*c l i:=by ring
      _≤_:=H2
  have H:=marginal_history_cost P Q u hu
    (fun l=>gridMixedRow_stochastic hτ z₀ lab (Θ l) (ν l) l x)
    (fun l=>gridMixedRow_stochastic hτ z₀ lab (Θ l) (ν l) l y)
    V c (rowCap d) C hB hC hV hc hrow hD
  simpa only [V,if_pos hj] using H

end
end R17

end

/-! ## R17.TerminalPathRates -/

@[expose] public section

namespace R17
open Finset Real
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 2500000
variable {d M:ℕ} [Nonempty (Fin d)] {I:Type*} [Fintype I] [DecidableEq I]

def truncatedPath {N:ℕ} (p:Fin (N+1)→LatticeIndex d M) (k:ℕ):
    Fin (min k N+1)→LatticeIndex d M:=
  fun j=>p ⟨j.val,by have H:=j.isLt;have H':min k N≤ N:=min_le_right _ _;omega⟩

def terminalMarkDirection {N:ℕ} (p:Fin (N+1)→LatticeIndex d M)
    (θ:ℕ→LatticeIndex d M→X d) (ε:ℝ) (k:ℕ):X d:=
  prefixMarkDirection θ ε (min k N) (truncatedPath p k)

def terminalMarked {N:ℕ} (p:Fin (N+1)→LatticeIndex d M)
    (θ:ℕ→LatticeIndex d M→X d) (ε:ℝ) (k:ℕ):Prop:=
  k≤ N∧prefixMarked θ ε (min k N) (truncatedPath p k)

def pathMarkCost {N:ℕ} (p:Fin (N+1)→LatticeIndex d M)
    (θ:ℕ→LatticeIndex d M→X d) (ε:ℝ) (k:ℕ):ℝ:=
  if terminalMarked p θ ε k then 1 else 0

lemma prefixMarkDirection_congr (θ:ℕ→LatticeIndex d M→X d) (ε:ℝ)
    {k l:ℕ} (h:k=l) (p:Fin (k+1)→LatticeIndex d M) (q:Fin (l+1)→LatticeIndex d M)
    (hv:∀j:Fin (k+1),p j=q ⟨j.val,by have H:=j.isLt;omega⟩):
    prefixMarkDirection θ ε k p=prefixMarkDirection θ ε l q:=by
  subst l
  have he:p=q:=funext hv
  rw [he]

lemma prefixMarked_congr (θ:ℕ→LatticeIndex d M→X d) (ε:ℝ)
    {k l:ℕ} (h:k=l) (p:Fin (k+1)→LatticeIndex d M) (q:Fin (l+1)→LatticeIndex d M)
    (hv:∀j:Fin (k+1),p j=q ⟨j.val,by have H:=j.isLt;omega⟩):
    prefixMarked θ ε k p=prefixMarked θ ε l q:=by
  subst l
  have he:p=q:=funext hv
  rw [he]

lemma terminalMark_close {N:ℕ} (p:Fin (N+1)→LatticeIndex d M)
    (θ:ℕ→LatticeIndex d M→X d) {ε:ℝ} (he:0≤ε) {k:ℕ} (hk:k≤ N):
    ‖θ k (p ⟨k,by omega⟩)-terminalMarkDirection p θ ε k‖≤ε:=by
  have H:=prefixMarkDirection_close θ he (min k N) (truncatedPath p k)
  unfold terminalMarkDirection
  have h: min k N=k:=min_eq_left hk
  have hv:truncatedPath p k (Fin.last (min k N))=p ⟨k,by omega⟩:=by
    unfold truncatedPath
    apply congrArg p
    apply Fin.ext
    exact h
  have hd:θ (min k N) (truncatedPath p k (Fin.last (min k N)))=θ k (p ⟨k,by omega⟩):=by rw [hv,h]
  rw [hd] at H
  exact H

lemma terminalMark_no_next {N:ℕ} (p:Fin (N+1)→LatticeIndex d M)
    (θ:ℕ→LatticeIndex d M→X d) (ε:ℝ) {k:ℕ} (hk:k≤ N)
    (hm:¬terminalMarked p θ ε (k+1)):
    terminalMarkDirection p θ ε (k+1)=terminalMarkDirection p θ ε k:=by
  by_cases he:k=N
  · subst k
    have h:min (N+1) N=N:=min_eq_right (Nat.le_succ _)
    unfold terminalMarkDirection
    have h':min N N=N:=min_eq_left le_rfl
    refine prefixMarkDirection_congr θ ε (h.trans h'.symm) _ _ ?_
    intro j;rfl
  · have hk':k+1≤ N:=by omega
    have h0:min k N=k:=min_eq_left hk
    have h1:min (k+1) N=k+1:=min_eq_left hk'
    let t:Fin (k+2)→LatticeIndex d M:=fun j=>p ⟨j.val,by have H:=j.isLt;omega⟩
    let q:Fin (k+1)→LatticeIndex d M:=Fin.init t
    have hT:terminalMarkDirection p θ ε (k+1)=prefixMarkDirection θ ε (k+1) t:=by
      unfold terminalMarkDirection
      refine prefixMarkDirection_congr θ ε h1 _ _ ?_
      intro j;rfl
    have hQ:terminalMarkDirection p θ ε k=prefixMarkDirection θ ε k q:=by
      unfold terminalMarkDirection
      refine prefixMarkDirection_congr θ ε h0 _ _ ?_
      intro j;rfl
    have hn:¬prefixMarked θ ε (k+1) t:=by
      intro H
      apply hm
      refine ⟨hk',?_⟩
      have he':prefixMarked θ ε (min (k+1) N) (truncatedPath p (k+1))=prefixMarked θ ε (k+1) t:=by
        refine prefixMarked_congr θ ε h1 _ _ ?_
        intro j;rfl
      rwa [he']
    rw [hT,hQ,prefixMarkDirection]
    rw [if_neg]
    exact hn

lemma pathMarkCost_nonneg {N:ℕ} (p:Fin (N+1)→LatticeIndex d M)
    (θ:ℕ→LatticeIndex d M→X d) (ε:ℝ) (k:ℕ):0≤ pathMarkCost p θ ε k:=by
  unfold pathMarkCost
  split_ifs <;> norm_num

lemma pathMarkCost_after_end {N:ℕ} (p:Fin (N+1)→LatticeIndex d M)
    (θ:ℕ→LatticeIndex d M→X d) (ε:ℝ):
    pathMarkCost p θ ε (N+1)=0:=by
  unfold pathMarkCost terminalMarked
  rw [if_neg (by omega)]

/-- One-step-shifted mark charges stay controlled by the same suffix
mark sum, because the Mark direction is frozen after the terminal step. -/
lemma pathMark_shift {N m:ℕ} (hm:m≤ N) (p:Fin (N+1)→LatticeIndex d M)
    (θ:ℕ→LatticeIndex d M→X d) (ε:ℝ):
    (∑k∈Icc m N,pathMarkCost p θ ε (k+1))≤∑k∈Icc m N,pathMarkCost p θ ε k:=by
  have he:Icc m N=Ico m (N+1):=by ext k;simp only [mem_Icc,mem_Ico];omega
  have H:=sum_Ico_sub (pathMarkCost p θ ε) (show m≤ N+1 by omega)
  rw [sum_sub_distrib,←he,pathMarkCost_after_end] at H
  linarith [pathMarkCost_nonneg p θ ε m]

/-- Endpoint path replacement cost for arbitrary actual finite birth
suffix. The good runs use the true clipped transition probabilities,
the angular deficit buys every bad spatial level, and mark changes
are charged only at their genuine reset times. -/
theorem actualTerminalPath_rates {N m:ℕ} (hm:m≤ N)
    (s:ℕ→ℝ) (hs:∀k,0< s k) (hhalf:∀k,s (k+1)=s k/2)
    {τ:ℝ} (hτ:0<τ) (z₀:LatticeIndex d M) (lab:I→X d)
    (a:ℕ→LatticeIndex d M→ℝ) (θ:ℕ→LatticeIndex d M→X d)
    (ν:ℕ→LatticeIndex d M→I) (hν:∀k z,‖lab (ν k z)-preferredDirection (a k) (θ k) z‖≤τ/16)
    (u:I→ℝ) (hu:∀i,0≤ u i) (hum:∑i,u i=1)
    (p:Fin (N+1)→LatticeIndex d M)
    (hp:prefixCoeff (fun l p q=>interpolationCoeff (s l) p.1 q.1) N p≠0)
    (hyin:∀k≤ N,∀i,|gridCenter (s N) (p (Fin.last N)).1 i|< s k*(M:ℝ)):
    let y:=gridCenter (s N) (p (Fin.last N)).1
    let Θ:=fun k=>preferredDirection (a k) (θ k)
    let Q:=fun k=>gridMixedRow (s k) τ z₀ lab (Θ k) (ν k) k y
    let e:=fun k=>spatialDefect (a k) (θ k) (p ⟨min k N,by omega⟩)
    let c:=fun k=>∑i,marginals Q u k i*(gridMixedRate (s k) τ z₀ lab (Θ k) k y i+e k)
    (∑k∈Icc m N,c k)≤3+(1+2/(τ/16)^2)*(∑k∈Icc m N,e k)+
      2*∑k∈Icc m N,pathMarkCost p θ (τ/8) k:=by
  let y:=gridCenter (s N) (p (Fin.last N)).1
  let Θ:=fun k=>preferredDirection (a k) (θ k)
  let φ:=fun k z=>paddedHat (s k) z₀ z y
  let Q:=fun k=>gridMixedRow (s k) τ z₀ lab (Θ k) (ν k) k y
  let e:=fun k=>spatialDefect (a k) (θ k) (p ⟨min k N,by omega⟩)
  let B:=fun k=>decide (k=0∨(τ/16)^2< e k∨terminalMarked p θ (τ/8) (k+1))
  let mark:=terminalMarkDirection p θ (τ/8)
  have hQ:∀k,RowStochastic (Q k):=fun k=>gridMixedRow_stochastic hτ z₀ lab _ _ k y
  have hQm:∀k,∑i,marginals Q u k i=1:=fun k=>(marginals_mass _ _ hQ k).trans hum
  have hEq:Q=mixedDirectionRow τ lab Θ ν φ:=by
    funext k
    unfold Q mixedDirectionRow gridMixedRow gridReplacementRow
    rfl
  have hbad:∀k,B k=false→k≠0∧e k≤(τ/16)^2∧¬terminalMarked p θ (τ/8) (k+1):=by
    intro k hk
    have H:¬(k=0∨(τ/16)^2< e k∨terminalMarked p θ (τ/8) (k+1)):=by simpa [B] using hk
    exact ⟨fun h=>H (Or.inl h),le_of_not_gt (fun h=>H (Or.inr (Or.inl h))),fun h=>H (Or.inr (Or.inr h))⟩
  have hmark:∀k∈Icc m N,B k=false→mark (k+1)=mark k:=fun k hk hb=>
    terminalMark_no_next p θ _ (mem_Icc.mp hk).2 (hbad k hb).2.2
  have hnear:∀k∈Icc m N,B k=false→∀z,φ k z≠0→‖Θ k z-mark k‖≤3*τ/16:=by
    intro k hk hb z hz
    have hkN: k≤ N:=(mem_Icc.mp hk).2
    have he':(p ⟨min k N,by omega⟩)=p ⟨k,by omega⟩:=by congr 1;apply Fin.ext;exact min_eq_left hkN
    have hn:z∈gridNeighborhood 80 (p ⟨k,by omega⟩):=by
      have H0:tensorHat (s k) z.1 y≠0:=by
        change paddedHat (s k) z₀ z y≠0 at hz
        rw [paddedHat_eq_interior (hs k) z₀ _ (hyin k hkN)] at hz
        exact hz
      apply path_active_neighborhood s hs hhalf p hp hkN le_rfl y _ z (Or.inr H0)
      intro i
      have H1:|y i-gridCenter (s N) (p ⟨N,by omega⟩).1 i|=0:=by simp [y,Fin.last]
      rw [H1]
      exact mul_nonneg (by norm_num) (hs N).le
    have H:=spatialDefect_dominates (a k) (θ k) hn
    have H': ‖Θ k z-θ k (p ⟨k,by omega⟩)‖^2≤(τ/16)^2:=by
      have H0:= (hbad k hb).2.1
      unfold e at H0
      rw [he'] at H0
      exact H.trans H0
    have H1:‖Θ k z-θ k (p ⟨k,by omega⟩)‖≤τ/16:=by nlinarith [norm_nonneg (Θ k z-θ k (p ⟨k,by omega⟩))]
    have H2:=terminalMark_close p θ (show 0≤τ/8 by positivity) hkN
    have H3:=norm_add_le (Θ k z-θ k (p ⟨k,by omega⟩)) (θ k (p ⟨k,by omega⟩)-mark k)
    rw [sub_add_sub_cancel] at H3
    linarith
  have H:=mixedAngular_suffix hτ lab Θ ν φ (fun k z=>paddedHat_nonneg _ _ _ _)
    (fun k=>paddedHat_sum _ _ _) u hu hum mark B hm (by simp [B]) hmark hnear hν
  rw [←hEq] at H
  let R:=fun k=>mixedDirectionRate τ lab Θ φ (marginals Q u k) k
  have heq:∀k,(∑i,marginals Q u k i*(gridMixedRate (s k) τ z₀ lab (Θ k) k y i+e k))=R k+e k:=by
    intro k
    simp_rw [mul_add,sum_add_distrib,←sum_mul,hQm,one_mul]
    congr 1
    unfold gridMixedRate R mixedDirectionRate
    by_cases he:k=0
    · simp only [if_pos he,mul_one,hQm]
    · simp only [if_neg he]
      rfl
  have hB:∀k,(if B k then (1:ℝ) else 0)≤(if k=0 then 1 else 0)+e k/(τ/16)^2+
      pathMarkCost p θ (τ/8) (k+1):=by
    intro k
    have hn:0≤ e k:=spatialDefect_nonneg _ _ _
    have hdiv:0≤ e k/(τ/16)^2:=div_nonneg hn (sq_nonneg _)
    have hp0:=pathMarkCost_nonneg p θ (τ/8) (k+1)
    unfold B
    by_cases hb:k=0∨(τ/16)^2< e k∨terminalMarked p θ (τ/8) (k+1)
    · rw [decide_eq_true_eq.mpr hb,if_pos rfl]
      rcases hb with h|h|h
      · rw [if_pos h];linarith
      · have H:1≤ e k/(τ/16)^2:=(le_div_iff₀ (by positivity)).mpr (by linarith)
        split_ifs <;> linarith
      · unfold pathMarkCost
        rw [if_pos h]
        split_ifs <;> linarith
    · simp only [decide_eq_false_iff_not.mpr hb,Bool.false_eq_true,if_false]
      split_ifs <;> linarith
  have HB:=sum_le_sum (s:=Icc m N) (fun k _=>hB k)
  simp_rw [sum_add_distrib,←sum_div] at HB
  have Hfirst:(∑k∈Icc m N,if k=0 then (1:ℝ) else 0)≤1:=by
    rw [sum_ite_eq']
    split_ifs <;> norm_num
  have Hshift:=pathMark_shift hm p θ (τ/8)
  change (∑k∈Icc m N,∑i,marginals Q u k i*(gridMixedRate (s k) τ z₀ lab (Θ k) k y i+e k))≤_
  simp_rw [heq,sum_add_distrib]
  change (∑k∈Icc m N,R k)+(∑k∈Icc m N,e k)≤_
  change (∑k∈Icc m N,R k)≤_ at H
  change (∑k∈Icc m N,R k)+(∑k∈Icc m N,e k)≤3+(1+2/(τ/16)^2)*(∑k∈Icc m N,e k)+2*∑k∈Icc m N,pathMarkCost p θ (τ/8) k
  rw [show (1+2/(τ/16)^2)*(∑k∈Icc m N,e k)=(∑k∈Icc m N,e k)+2*((∑k∈Icc m N,e k)/(τ/16)^2) by ring]
  linarith only [H,HB,Hfirst,Hshift]

end
end R17

end

/-! ## R17.PrefixGlobalReceiver -/

@[expose] public section

namespace R17
open Finset Real
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 2400000
variable {I E:Type*} [Fintype I] [DecidableEq I]
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def prefixBirthLaw (w:ℕ→I→I→ℝ) (a:ℕ→I→ℝ) (N m:ℕ) (q:PrefixNode N I):ℝ:=
  terminalBirthMass prefixParent (actualPrefixMass w a) prefixLevel N m q

lemma prefixBirthLaw_nonneg (w:ℕ→I→I→ℝ) (a:ℕ→I→ℝ)
    (hw:∀k p q,0≤ w k p q) (ha:∀k q,0≤ a k q)
    (hg:∀k p,a k p≤∑q,w k p q*a (k+1) q)
    (N m:ℕ) (q:PrefixNode N I):
    0≤ prefixBirthLaw w a N m q:=by
  apply terminalBirthMass_nonneg _ _ _ _ (actualPrefixMass_nonneg w a hw ha)
  intro p q h
  exact actualPrefixMass_growth w a hw hg p (by have H:=prefixParent_level h
                                                have hN:prefixLevel q≤ N:=Nat.le_of_lt_succ q.1.isLt
                                                omega)

lemma prefixBirthLaw_positive (w:ℕ→I→I→ℝ) (a:ℕ→I→ℝ)
    (hw:∀k p q,0≤ w k p q) (ha:∀k q,0≤ a k q)
    (hg:∀k p,a k p≤∑q,w k p q*a (k+1) q)
    (N m:ℕ) (q:PrefixNode N I) (h:0< prefixBirthLaw w a N m q):
    ∃p:Fin (N+1)→I,q=prefixAt le_rfl p∧prefixCoeff w N p≠0:=by
  have H:=terminalBirthMass_positive_support prefixParent (actualPrefixMass w a (N:=N))
    prefixLevel N (fun _ _ h=>prefixParent_level h) (actualPrefixMass_nonneg w a hw ha)
    (fun p q h=>actualPrefixMass_growth w a hw hg p (by
      have H:=prefixParent_level h
      have hN:prefixLevel q≤ N:=Nat.le_of_lt_succ q.1.isLt
      omega)) m q h
  let p:Fin (N+1)→I:=fun i=>q.2 ⟨i.val,by have Hi:=i.isLt;have H0:=H.1;unfold prefixLevel at H0;omega⟩
  have he:q=prefixAt le_rfl p:=by
    refine prefixNode_ext (by exact H.1) ?_
    intro i
    rfl
  refine ⟨p,he,?_⟩
  have H1:=H.2
  rw [he,prefixAt_mass] at H1
  unfold prefixMass at H1
  exact left_ne_zero_of_mul (ne_of_gt H1)

/-- Actual total terminal mass with all birth times and path indices. -/
lemma prefixBirthLaw_total (w:ℕ→I→I→ℝ) (a:ℕ→I→ℝ)
    (hw:∀k p q,0≤ w k p q) (ha:∀k q,0≤ a k q) (hc:∀k q,∑p,w k p q=1)
    (hg:∀k p,a k p≤∑q,w k p q*a (k+1) q) (N:ℕ):
    (∑q:PrefixNode N I,∑m∈range (N+1),prefixBirthLaw w a N m q)=∑q,a N q:=
  actualPrefix_terminal_total w a hw ha hc hg N

def prefixLabelObservable {N:ℕ} (f:ℕ→I→ℝ) (k:ℕ) (q:PrefixNode N I):ℝ:=f k (prefixLabel q)

def prefixMarkedObservable {N:ℕ} (θ:ℕ→I→E) (ε:ℝ) (_k:ℕ) (q:PrefixNode N I):ℝ:=
    if prefixMarked θ ε (prefixLevel q) q.2 then 1 else 0

theorem prefixBirthLaw_suffix_label (w:ℕ→I→I→ℝ) (a:ℕ→I→ℝ)
    (hw:∀k p q,0≤ w k p q) (ha:∀k q,0≤ a k q) (hc:∀k q,∑p,w k p q=1)
    (hg:∀k p,a k p≤∑q,w k p q*a (k+1) q) (N:ℕ) (f:ℕ→I→ℝ):
    (∑q:PrefixNode N I,∑m∈range (N+1),prefixBirthLaw w a N m q*
      (∑k∈Icc m N,ancestralPullback prefixParent (prefixLabelObservable f k) (N-k) q))=
      ∑k∈range (N+1),∑q,a k q*f k q:=by
  unfold prefixBirthLaw
  rw [terminalBirth_suffix_occupation prefixParent (actualPrefixMass w a (N:=N)) prefixLevel N
      (fun _ _ h=>prefixParent_level h) (fun p=>Nat.le_of_lt_succ p.1.isLt)
      (actualPrefixMass_nonneg w a hw ha) (actualPrefixMass_growth w a hw hg) (prefixLabelObservable f)]
  apply sum_congr rfl
  intro k hk
  have hkN:k≤ N:=by have H:=mem_range.mp hk;omega
  rw [←sum_prefixAt hkN]
  exact prefixMass_label_sum w a hc k (f k)

theorem prefixBirthLaw_suffix_mark (w:ℕ→I→I→ℝ) (a:ℕ→I→ℝ)
    (hw:∀k p q,0≤ w k p q) (ha:∀k q,0≤ a k q)
    (hg:∀k p,a k p≤∑q,w k p q*a (k+1) q) (N:ℕ) (θ:ℕ→I→E) (ε:ℝ):
    (∑q:PrefixNode N I,∑m∈range (N+1),prefixBirthLaw w a N m q*
      (∑k∈Icc m N,ancestralPullback prefixParent (prefixMarkedObservable θ ε k) (N-k) q))=
      ∑k∈range (N+1),markedLevelMass w a θ ε k:=by
  unfold prefixBirthLaw
  rw [terminalBirth_suffix_occupation prefixParent (actualPrefixMass w a (N:=N)) prefixLevel N
      (fun _ _ h=>prefixParent_level h) (fun p=>Nat.le_of_lt_succ p.1.isLt)
      (actualPrefixMass_nonneg w a hw ha) (actualPrefixMass_growth w a hw hg) (prefixMarkedObservable θ ε)]
  apply sum_congr rfl
  intro k hk
  have hkN:k≤ N:=by have H:=mem_range.mp hk;omega
  rw [←sum_prefixAt hkN]
  unfold markedLevelMass
  apply sum_congr rfl
  intro p _
  change prefixMass w a k p*(if prefixMarked θ ε k p then 1 else 0)=_
  split_ifs <;> ring

lemma prefixBirthLaw_mark_total_le (w:ℕ→I→I→ℝ) (a:ℕ→I→ℝ) (θ:ℕ→I→E)
    (hw:∀k p q,0≤ w k p q) (ha:∀k q,0≤ a k q) (hc:∀k q,∑p,w k p q=1)
    (hθ:∀k q,‖θ k q‖=1)
    (hvec:∀k i,(∑q,(w k i q*a (k+1) q) • θ (k+1) q)=a k i • θ k i)
    {ε:ℝ} (he:0<ε) (N:ℕ):
    (∑k∈range (N+1),markedLevelMass w a θ ε k)≤
      (∑q,a 0 q)+(2/ε^2)*(∑q,a N q):=by
  have H:=prefixMark_total w a θ hw ha hc hθ hvec ε he.le N
  have H0:markedLevelMass w a θ ε 0=∑q,a 0 q:=by
    unfold markedLevelMass
    simp only [prefixMarked, ↓reduceIte]
    exact prefixMass_level_total w a hc 0
  rw [sum_range_succ'] -- first slot followed by successor slots
  rw [H0]
  have Hd: (∑k∈range N,markedLevelMass w a θ ε (k+1))≤(2/ε^2)*(∑q,a N q):=by
    rw [show (2/ε^2)*(∑q,a N q)=(∑q,a N q)/(ε^2/2) by ring]
    apply (le_div_iff₀ (by positivity :0<ε^2/2)).mpr
    simpa [mul_comm] using H
  linarith

/-- Actual global occupation receiver. Once a bound on every positive
terminal suffix is proved from its own geometry and Markov dynamics,
the whole global spatial charge follows with no repetition factor.
The two charged observables here are exactly the per-cell angular
defect and the genuine path mark process. -/
theorem prefixGlobal_receiver (w:ℕ→I→I→ℝ) (a:ℕ→I→ℝ) (θ:ℕ→I→E)
    (hw:∀k p q,0≤ w k p q) (ha:∀k q,0≤ a k q) (hc:∀k q,∑p,w k p q=1)
    (hg:∀k p,a k p≤∑q,w k p q*a (k+1) q)
    (hθ:∀k q,‖θ k q‖=1)
    (hvec:∀k i,(∑q,(w k i q*a (k+1) q) • θ (k+1) q)=a k i • θ k i)
    {ε:ℝ} (he:0<ε) (N:ℕ) (f e:ℕ→I→ℝ) (C₀ C₁ C₂:ℝ) (hC₂:0≤ C₂)
    (hpath:∀m≤ N,∀q:PrefixNode N I,0< prefixBirthLaw w a N m q→
      (∑k∈Icc m N,ancestralPullback prefixParent (prefixLabelObservable f k) (N-k) q)≤
        C₀+C₁*(∑k∈Icc m N,ancestralPullback prefixParent (prefixLabelObservable e k) (N-k) q)+
        C₂*∑k∈Icc m N,ancestralPullback prefixParent (prefixMarkedObservable θ ε k) (N-k) q):
    (∑k∈range (N+1),∑q,a k q*f k q)≤
      C₀*(∑q,a N q)+C₁*(∑k∈range (N+1),∑q,a k q*e k q)+
      C₂*((∑q,a 0 q)+(2/ε^2)*(∑q,a N q)):=by
  let P:=prefixBirthLaw w a N
  let F:=fun m (q:PrefixNode N I)=>∑k∈Icc m N,ancestralPullback prefixParent (prefixLabelObservable f k) (N-k) q
  let A:=fun m (q:PrefixNode N I)=>∑k∈Icc m N,ancestralPullback prefixParent (prefixLabelObservable e k) (N-k) q
  let T:=fun m (q:PrefixNode N I)=>∑k∈Icc m N,ancestralPullback prefixParent (prefixMarkedObservable θ ε k) (N-k) q
  have H:∀q m,m≤ N→P m q*F m q≤ P m q*(C₀+C₁*A m q+C₂*T m q):=by
    intro q m hm
    have H0:=prefixBirthLaw_nonneg w a hw ha hg N m q
    by_cases h:P m q=0
    · simp [h]
    · exact mul_le_mul_of_nonneg_left (hpath m hm q (lt_of_le_of_ne H0 (Ne.symm h))) H0
  have HH:=sum_le_sum (s:=univ) (fun q _=>sum_le_sum (s:=range (N+1)) (fun m hm=>H q m (by have H:=mem_range.mp hm;omega)))
  have heq:∀q m,P m q*(C₀+C₁*A m q+C₂*T m q)=C₀*P m q+C₁*(P m q*A m q)+C₂*(P m q*T m q):=by intro q m;ring
  simp_rw [heq,sum_add_distrib,←mul_sum] at HH
  rw [prefixBirthLaw_total w a hw ha hc hg N] at HH
  have Hf:=prefixBirthLaw_suffix_label w a hw ha hc hg N f
  have He:=prefixBirthLaw_suffix_label w a hw ha hc hg N e
  have Hm:=prefixBirthLaw_suffix_mark w a hw ha hg N θ ε
  change _≤_ at HH
  change (∑q,∑m∈range (N+1),P m q*F m q)=_ at Hf
  change (∑q,∑m∈range (N+1),P m q*A m q)=_ at He
  change (∑q,∑m∈range (N+1),P m q*T m q)=_ at Hm
  rw [Hf,He,Hm] at HH
  exact HH.trans (add_le_add_right (mul_le_mul_of_nonneg_left
    (prefixBirthLaw_mark_total_le w a θ hw ha hc hθ hvec he N) hC₂) _)

end
end R17

end

/-! ## R17.GridReceiverSup -/

@[expose] public section

namespace R17
open Finset Real Metric Set Filter MeasureTheory
open scoped BigOperators Classical ENNReal NNReal Topology
noncomputable section
set_option maxHeartbeats 2500000
variable {d M:ℕ} [Nonempty (Fin d)] {I:Type*} [Fintype I] [DecidableEq I]

/-- Literal receiver cube of the source, measured in coordinate norm. -/
def receiverCube (s:ℝ) (q:LatticeIndex d M):Set (X d):=
  {x|∀i,|x i-gridCenter s q.1 i|≤24*s}

def gridGoodPoint (s:ℕ→ℝ) (z₀:LatticeIndex d M) (N:ℕ) (x:X d):Prop:=
  ∀l≤ N,∀z,DifferentiableAt ℝ (paddedHat (s l) z₀ z) x

lemma gridGoodPoint_ae (s:ℕ→ℝ) (hs:∀k,0< s k) (z₀:LatticeIndex d M) (N:ℕ):
    ∀ᵐx∂(volume:Measure (X d)),gridGoodPoint s z₀ N x:=by
  have H:∀ᵐx∂(volume:Measure (X d)),∀l:ℕ,∀z,DifferentiableAt ℝ (paddedHat (s l) z₀ z) x:=
    ae_all_iff.mpr (fun l=>paddedHat_differentiable_ae (hs l) z₀)
  filter_upwards [H] with x hx
  exact fun l _ z=>hx l z

def gridExpectedCost (s:ℕ→ℝ) (τ:ℝ) (z₀:LatticeIndex d M) (lab:I→X d)
    (Θ:ℕ→LatticeIndex d M→X d) (ν:ℕ→LatticeIndex d M→I)
    (u:I→ℝ) (j:ℕ) (x:X d):ℝ:=
  ∑i,marginals (fun l=>gridMixedRow (s l) τ z₀ lab (Θ l) (ν l) l x) u j i*
    gridMixedCost (s j) τ z₀ lab (Θ j) (ν j) j x i

lemma gridExpectedCost_nonneg (s:ℕ→ℝ) (hs:∀k,0< s k) {τ:ℝ} (hτ:0<τ)
    (z₀:LatticeIndex d M) (lab:I→X d) (Θ:ℕ→LatticeIndex d M→X d)
    (ν:ℕ→LatticeIndex d M→I) (u:I→ℝ) (hu:∀i,0≤ u i) (j:ℕ) (x:X d):
    0≤ gridExpectedCost s τ z₀ lab Θ ν u j x:=by
  unfold gridExpectedCost
  exact sum_nonneg (fun i _=>mul_nonneg
    (marginals_nonneg _ u hu (fun l=>gridMixedRow_stochastic hτ z₀ lab (Θ l) (ν l) l x) j i)
    (gridMixedCost_nonneg (hs j) z₀ lab _ _ j x i))

lemma gridExpectedCost_cap (s:ℕ→ℝ) (hs:∀k,0< s k) {τ:ℝ} (hτ:0<τ)
    (z₀:LatticeIndex d M) (lab:I→X d) (Θ:ℕ→LatticeIndex d M→X d)
    (ν:ℕ→LatticeIndex d M→I) (u:I→ℝ) (hu:∀i,0≤ u i) (hum:∑i,u i=1) (j:ℕ) (x:X d)
    (hx:∀i,|x i|< s j*(M:ℝ)) (hd:∀z,DifferentiableAt ℝ (paddedHat (s j) z₀ z) x):
    gridExpectedCost s τ z₀ lab Θ ν u j x≤ rowCap d:=by
  let P:=fun l=>gridMixedRow (s l) τ z₀ lab (Θ l) (ν l) l x
  have hP:∀l,RowStochastic (P l):=fun l=>gridMixedRow_stochastic hτ z₀ lab _ _ _ _
  have H:∀i,gridMixedCost (s j) τ z₀ lab (Θ j) (ν j) j x i≤ rowCap d:=
    gridMixedCost_cap (hs j) hτ z₀ lab _ _ _ hx hd
  change (∑i,marginals P u j i*gridMixedCost (s j) τ z₀ lab (Θ j) (ν j) j x i)≤_
  refine (sum_le_sum (fun i _=>mul_le_mul_of_nonneg_left (H i) (marginals_nonneg P u hu hP j i))).trans_eq ?_
  rw [←sum_mul,marginals_mass _ _ hP j,hum,one_mul]

/-- Supremum of actual costs on differentiability-good points in the
literal receiver cube. Capping outside the padded interior is harmless
there, and makes the sup globally finite even at zero-mass boundary cells. -/
def gridReceiverSup (s:ℕ→ℝ) (τ:ℝ) (z₀:LatticeIndex d M) (lab:I→X d)
    (Θ:ℕ→LatticeIndex d M→X d) (ν:ℕ→LatticeIndex d M→I)
    (u:I→ℝ) (N k:ℕ) (q:LatticeIndex d M) (j:ℕ):ℝ:=
    sSup (insert 0 ((fun x=>min (rowCap d) (gridExpectedCost s τ z₀ lab Θ ν u j x)) ''
      (receiverCube (s k) q ∩ {x|gridGoodPoint s z₀ N x})))

lemma gridReceiverSup_bound (s:ℕ→ℝ) (τ:ℝ) (z₀:LatticeIndex d M) (lab:I→X d)
    (Θ:ℕ→LatticeIndex d M→X d) (ν:ℕ→LatticeIndex d M→I)
    (u:I→ℝ) (N k:ℕ) (q:LatticeIndex d M) (j:ℕ) {B:ℝ} (hB:0≤ B)
    (h:∀x∈receiverCube (s k) q,gridGoodPoint s z₀ N x→ gridExpectedCost s τ z₀ lab Θ ν u j x≤ B):
    gridReceiverSup s τ z₀ lab Θ ν u N k q j≤ B:=by
  unfold gridReceiverSup
  apply csSup_le (insert_nonempty _ _)
  intro v hv
  rcases mem_insert_iff.mp hv with rfl|h'
  · exact hB
  · obtain ⟨x,hx,rfl⟩:=h'
    exact (min_le_right _ _).trans (h x hx.1 hx.2)

lemma gridReceiverSup_ge (s:ℕ→ℝ) (τ:ℝ) (z₀:LatticeIndex d M) (lab:I→X d)
    (Θ:ℕ→LatticeIndex d M→X d) (ν:ℕ→LatticeIndex d M→I)
    (u:I→ℝ) (N k:ℕ) (q:LatticeIndex d M) (j:ℕ) {x:X d}
    (hx:x∈receiverCube (s k) q) (hd:gridGoodPoint s z₀ N x)
    (hcap:gridExpectedCost s τ z₀ lab Θ ν u j x≤ rowCap d):
    gridExpectedCost s τ z₀ lab Θ ν u j x≤ gridReceiverSup s τ z₀ lab Θ ν u N k q j:=by
  unfold gridReceiverSup
  apply le_csSup
  · refine ⟨rowCap d,?_⟩
    intro t ht
    rcases mem_insert_iff.mp ht with rfl|ht
    · unfold rowCap;positivity
    · obtain ⟨x,hx,rfl⟩:=ht
      exact min_le_left _ _
  · apply Set.mem_insert_of_mem
    exact ⟨x,⟨hx,hd⟩,min_eq_right hcap⟩

def spatialReceiverCharge (s:ℕ→ℝ) (τ:ℝ) (z₀:LatticeIndex d M) (lab:I→X d)
    (Θ:ℕ→LatticeIndex d M→X d) (ν:ℕ→LatticeIndex d M→I)
    (u:I→ℝ) (N k:ℕ) (q:LatticeIndex d M):ℝ:=
  pastDecay (gridReceiverSup s τ z₀ lab Θ ν u N k q) (k+1)

/-- Every actual positive terminal path pays the source double-weight
spatial receiver sup via the geometric pre-birth budget. Constants are
uniform in number of levels, number of grid cells and birth time. -/
theorem path_spatialReceiverCharge {N m:ℕ} (hm:m≤ N)
    (s:ℕ→ℝ) (hs:∀k,0< s k) (hhalf:∀k,s (k+1)=s k/2)
    {τ:ℝ} (hτ:0<τ) (z₀:LatticeIndex d M) (lab:I→X d)
    (a:ℕ→LatticeIndex d M→ℝ) (θ:ℕ→LatticeIndex d M→X d) (hθ:∀k q,‖θ k q‖=1)
    (ν:ℕ→LatticeIndex d M→I) (hν:∀k z,‖lab (ν k z)-preferredDirection (a k) (θ k) z‖≤τ/16)
    (u:I→ℝ) (hu:∀i,0≤ u i) (hum:∑i,u i=1)
    (p:Fin (N+1)→LatticeIndex d M)
    (hp:prefixCoeff (fun l p q=>interpolationCoeff (s l) p.1 q.1) N p≠0)
    (hyin:∀k≤ N,∀i,|gridCenter (s N) (p (Fin.last N)).1 i|< s k*(M:ℝ))
    (hxin:∀k (hk:k≤ N),∀x∈receiverCube (s k) (p ⟨k,by omega⟩),∀l≤ k,∀i,|x i|< s l*(M:ℝ)):
    let Θ:=fun k=>preferredDirection (a k) (θ k)
    let e:=fun k=>spatialDefect (a k) (θ k) (p ⟨min k N,by omega⟩)
    let C:=rowCompareConstant d τ*(1+25*(d:ℝ))
    let K:=C+rowCap d*C
    (∑k∈Finset.Icc m N,spatialReceiverCharge s τ z₀ lab Θ ν u N k (p ⟨min k N,by omega⟩))≤
      K*(52+4*(1+2/(τ/16)^2)*(∑k∈Finset.Icc m N,e k)+8*∑k∈Finset.Icc m N,pathMarkCost p θ (τ/8) k):=by
  let y:=gridCenter (s N) (p (Fin.last N)).1
  let Θ:=fun k=>preferredDirection (a k) (θ k)
  let e:=fun k=>spatialDefect (a k) (θ k) (p ⟨min k N,by omega⟩)
  let Q:=fun k=>gridMixedRow (s k) τ z₀ lab (Θ k) (ν k) k y
  let C:=rowCompareConstant d τ*(1+25*(d:ℝ))
  let K:=C+rowCap d*C
  let c:=fun k=>∑i,marginals Q u k i*(gridMixedRate (s k) τ z₀ lab (Θ k) k y i+e k)
  have hC:0≤ C:=mul_nonneg (rowCompareConstant_nonneg d τ) (by positivity)
  have hK:0≤ K:=add_nonneg hC (mul_nonneg (by unfold rowCap;positivity) hC)
  have hQ:∀k,RowStochastic (Q k):=fun k=>gridMixedRow_stochastic hτ z₀ lab _ _ _ _
  have hc0:∀k,0≤ c k:=fun k=>sum_nonneg (fun i _=>mul_nonneg
    (marginals_nonneg Q u hu hQ k i) (add_nonneg (gridMixedRate_nonneg _ _ _ _ _ _ _ _) (spatialDefect_nonneg _ _ _)))
  have hc5:∀k,c k≤5:=by
    intro k
    unfold c
    calc
      _≤∑i,marginals Q u k i*5:=sum_le_sum fun i _=>mul_le_mul_of_nonneg_left
        (by linarith [gridMixedRate_le_one (s:=s k) hτ z₀ lab (Θ k) k y i,spatialDefect_le_four (a k) (θ k) (hθ k) (p ⟨min k N,by omega⟩)])
        (marginals_nonneg Q u hu hQ k i)
      _=5:=by rw [←sum_mul,marginals_mass _ _ hQ,hum,one_mul]
  have Hlocal:∀k≤ N,spatialReceiverCharge s τ z₀ lab Θ ν u N k (p ⟨min k N,by omega⟩)≤
    K*pastDecay (fun j=>pastDecay c (j+1)) (k+1):=by
    intro k hk
    unfold spatialReceiverCharge
    rw [pastDecay_sum_formula,pastDecay_sum_formula,mul_sum]
    apply sum_le_sum
    intro j hj
    have hjk:j≤ k:=by have H:=mem_range.mp hj;omega
    have he:(p ⟨min k N,by omega⟩)=p ⟨k,by omega⟩:=by congr 1;apply Fin.ext;exact min_eq_left hk
    have Hsup:gridReceiverSup s τ z₀ lab Θ ν u N k (p ⟨min k N,by omega⟩) j≤ K*pastDecay c (j+1):=by
      apply gridReceiverSup_bound _ _ _ _ _ _ _ _ _ _ _ (mul_nonneg hK (pastDecay_nonneg c hc0 _))
      intro x hx hd
      rw [he] at hx
      exact pathNeighborhood_cost s hs hhalf hτ z₀ lab a θ ν u hu p hp hk x hx
        (hxin k hk x hx) (fun l hl=>hyin l (hl.trans hk)) (fun l hl=>hd l (hl.trans hk)) hjk
    have H:=mul_le_mul_of_nonneg_left Hsup (show 0≤(1/2:ℝ)^(k-j) by positivity)
    convert H using 1 <;> ring
  change _≤ K*_
  refine (sum_le_sum (fun k hk=>Hlocal k (Finset.mem_Icc.mp hk).2)).trans ?_
  rw [←mul_sum]
  apply mul_le_mul_of_nonneg_left _ hK
  have H:=double_pastDecay_suffix c hc0 (by norm_num:0≤(5:ℝ)) hc5 m (N+1-m)
  have heq:Finset.Icc m N=Finset.Ico m (N+1):=by ext k;simp only [Finset.mem_Icc,Finset.mem_Ico];omega
  rw [←sum_Ico_eq_sum_range (fun k=>pastDecay (fun j=>pastDecay c (j+1)) (k+1)) m (N+1),
      ←sum_Ico_eq_sum_range c m (N+1),←heq] at H
  have HR:=actualTerminalPath_rates hm s hs hhalf hτ z₀ lab a θ ν hν u hu hum p hp hyin
  change (∑k∈Finset.Icc m N,c k)≤3+(1+2/(τ/16)^2)*(∑k∈Finset.Icc m N,e k)+2*∑k∈Finset.Icc m N,pathMarkCost p θ (τ/8) k at HR
  change _≤52+4*(1+2/(τ/16)^2)*(∑k∈Finset.Icc m N,e k)+8*∑k∈Finset.Icc m N,pathMarkCost p θ (τ/8) k
  linarith only [H,HR]

end
end R17

end

/-! ## R17.GlobalAngularCharge -/

@[expose] public section

namespace R17
open MeasureTheory Set Metric Real Filter Finset
open scoped BigOperators ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1400000
variable {d:ℕ} [Nonempty (Fin d)]

lemma adjacent_mass_telescope (A:ℕ→ℝ) (L:ℕ) :
    ∀N,(∑k∈range N,(A (k+L)-A (k+L+1)))=A L-A (N+L) := by
  intro N
  induction N with
  | zero=>simp
  | succ N ih=>
    rw [sum_range_succ,ih]
    rw [show N+1+L=N+L+1 by omega]
    ring

/-- Sliding defect cost for any finite range at gap L. The sequence
can be extended to coarser grids; there is no artificial initial-level
exception, and the cost is at most L times the total mass bound. -/
lemma sliding_mass_defect_bound (A:ℕ→ℝ) {V:ℝ} (h0:∀k,0≤ A k) (hV:∀k,A k≤ V) (N:ℕ):
    ∀L,(∑k∈range N,(A k-A (k+L)))≤(L:ℝ)*V := by
  intro L
  induction L with
  | zero=>simp
  | succ L ih =>
    have he:∀k,A k-A (k+(L+1))=(A k-A (k+L))+(A (k+L)-A (k+L+1)):=by
      intro k
      rw [show k+(L+1)=k+L+1 by omega]
      ring
    simp_rw [he]
    rw [sum_add_distrib,adjacent_mass_telescope,Nat.cast_succ]
    linarith [h0 (N+L),hV L,ih]

/-- Full global source spatial-angular defect budget for the actual
finite Euclidean grid, with genuine Bochner moments and local max-mass
choices at every level. All coarser grids used for the eleven-level
comparison are legitimate extensions of the same padded box. -/
theorem actual_global_angular_charge {v:X d→X d} (hv:Integrable v volume)
    (e:X d) (he:‖e‖=1) {s₀:ℝ} (hs:0< s₀) {M:ℕ} (hM:0< M)
    (hbox:∀y,v y≠0→ ∀i,|y i|≤ s₀*(M:ℝ)) (N:ℕ):
    (∑k∈range N,∑q:LatticeIndex d M,gridMass (physicalScale s₀ k) q.1 v*
      gridAngularDefect e s₀ M k v q)≤
      (8*(2048^d:ℝ)/(1/3)^d)*11*(∫y,‖v y‖ ∂volume) := by
  let A:=fun k=>totalGridMass s₀ M k v
  let V:=∫y,‖v y‖ ∂volume
  have h0:∀k,0≤ A k:=fun k=>totalGridMass_nonneg _ _ _ _
  have hV:∀k,A k≤ V:=fun k=>gridMass_sum_le hv (physicalScale_pos hs k) M
  refine (sum_le_sum (fun k _=>gridAngularDefect_paid hv e he hs hM hbox k)).trans ?_
  rw [←mul_sum,mul_assoc]
  exact mul_le_mul_of_nonneg_left (sliding_mass_defect_bound A h0 hV N 11) (by positivity)

end
end R17

end

/-! ## R17.GlobalGridReceiver -/

@[expose] public section

namespace R17
open Finset Real MeasureTheory Metric
open scoped BigOperators Classical ENNReal NNReal Topology
noncomputable section
set_option maxHeartbeats 2600000
variable {d M:ℕ} [Nonempty (Fin d)] {I:Type*} [Fintype I] [DecidableEq I]

lemma prefixCoeff_congr_before {J:Type*} [Fintype J] [DecidableEq J]
    (w w':ℕ→J→J→ℝ) (N:ℕ) (h:∀k< N,∀p q,w k p q=w' k p q):
    ∀k≤ N,∀p:Fin (k+1)→J,prefixCoeff w k p=prefixCoeff w' k p:=by
  intro k
  induction k with
  | zero=>intro _ p;rfl
  | succ k ih=>
    intro hk p
    rw [prefixCoeff,prefixCoeff,ih (by omega),h k (by omega)]

lemma terminal_ancestor_label {N:ℕ} (p:Fin (N+1)→LatticeIndex d M)
    (f:ℕ→LatticeIndex d M→ℝ) {k:ℕ} (hk:k≤ N):
    ancestralPullback prefixParent (prefixLabelObservable f k) (N-k) (prefixAt le_rfl p)=
      f k (p ⟨min k N,by omega⟩):=by
  rw [prefixAt_ancestor (prefixLabelObservable f k) (N-k) N (by omega) le_rfl p]
  unfold prefixLabelObservable prefixLabel prefixAt
  congr 1
  apply congrArg p
  apply Fin.ext
  simp only [Fin.val_last]
  omega

lemma terminal_ancestor_mark {N:ℕ} (p:Fin (N+1)→LatticeIndex d M)
    (θ:ℕ→LatticeIndex d M→X d) (ε:ℝ) {k:ℕ} (hk:k≤ N):
    ancestralPullback prefixParent (prefixMarkedObservable θ ε k) (N-k) (prefixAt le_rfl p)=
      pathMarkCost p θ ε k:=by
  rw [prefixAt_ancestor (prefixMarkedObservable θ ε k) (N-k) N (by omega) le_rfl p]
  unfold prefixMarkedObservable pathMarkCost terminalMarked
  simp only [hk,true_and]
  congr 1
  refine prefixMarked_congr θ ε (show N-(N-k)=min k N by omega) _ _ ?_
  intro j
  rfl

/-- The actual global source weighted history estimate (4.6), at the
true finite padded grid. The only remaining spatial premises are the
vector mass conservation and positivity of the actual padding on
positive terminal paths. -/
theorem gridReceiver_global {N:ℕ}
    (s:ℕ→ℝ) (hs:∀k,0< s k) (hhalf:∀k,s (k+1)=s k/2)
    {τ:ℝ} (hτ:0<τ) (z₀:LatticeIndex d M) (lab:I→X d)
    (w:ℕ→LatticeIndex d M→LatticeIndex d M→ℝ)
    (a:ℕ→LatticeIndex d M→ℝ) (θ:ℕ→LatticeIndex d M→X d)
    (hw:∀k p q,0≤ w k p q) (ha:∀k q,0≤ a k q) (hc:∀k q,∑p,w k p q=1)
    (hweights:∀k< N,∀p q,w k p q=interpolationCoeff (s k) p.1 q.1)
    (hθ:∀k q,‖θ k q‖=1)
    (hvec:∀k p,(∑q,(w k p q*a (k+1) q) • θ (k+1) q)=a k p • θ k p)
    (ν:ℕ→LatticeIndex d M→I) (hν:∀k z,‖lab (ν k z)-preferredDirection (a k) (θ k) z‖≤τ/16)
    (u:I→ℝ) (hu:∀i,0≤ u i) (hum:∑i,u i=1)
    (hpad:∀p:Fin (N+1)→LatticeIndex d M,
      prefixCoeff w N p≠0→0< a N (p (Fin.last N))→
      (∀k≤ N,∀i,|gridCenter (s N) (p (Fin.last N)).1 i|< s k*(M:ℝ))∧
      (∀k (hk:k≤ N),∀x∈receiverCube (s k) (p ⟨k,by omega⟩),∀l≤ k,∀i,|x i|< s l*(M:ℝ))):
    let Θ:=fun k=>preferredDirection (a k) (θ k)
    let C:=rowCompareConstant d τ*(1+25*(d:ℝ))
    let K:=C+rowCap d*C
    (∑k∈range (N+1),∑q,a k q*spatialReceiverCharge s τ z₀ lab Θ ν u N k q)≤
      (52*K)*(∑q,a N q)+(4*(1+2/(τ/16)^2)*K)*
        (∑k∈range (N+1),∑q,a k q*spatialDefect (a k) (θ k) q)+
      (8*K)*((∑q,a 0 q)+(2/(τ/8)^2)*(∑q,a N q)):=by
  let Θ:=fun k=>preferredDirection (a k) (θ k)
  let C:=rowCompareConstant d τ*(1+25*(d:ℝ))
  let K:=C+rowCap d*C
  let f:=fun k q=>spatialReceiverCharge s τ z₀ lab Θ ν u N k q
  let e:=fun k q=>spatialDefect (a k) (θ k) q
  have hC:0≤ C:=mul_nonneg (rowCompareConstant_nonneg d τ) (by positivity)
  have hK:0≤ K:=add_nonneg hC (mul_nonneg (by unfold rowCap;positivity) hC)
  have hg:∀k p,a k p≤∑q,w k p q*a (k+1) q:=fun k p=>
    refinement_scalar_le (w k p) (a (k+1)) (θ (k+1)) (a k p) (θ k p)
      (hw k p) (ha (k+1)) (hθ (k+1)) (hθ k p) (hvec k p)
  refine prefixGlobal_receiver w a θ hw ha hc hg hθ hvec (show 0<τ/8 by positivity) N f e
    (52*K) (4*(1+2/(τ/16)^2)*K) (8*K) (mul_nonneg (by norm_num) hK) ?_
  intro m hm q hq
  obtain ⟨p,he,hp⟩:=prefixBirthLaw_positive w a hw ha hg N m q hq
  have hsupport:=terminalBirthMass_positive_support prefixParent (actualPrefixMass w a (N:=N))
    prefixLevel N (fun _ _ h=>prefixParent_level h) (actualPrefixMass_nonneg w a hw ha)
    (fun p q h=>actualPrefixMass_growth w a hw hg p (by
      have H:=prefixParent_level h;have hN:prefixLevel q≤ N:=Nat.le_of_lt_succ q.1.isLt;omega)) m q hq
  rw [he,prefixAt_mass] at hsupport
  have haN:0< a N (p (Fin.last N)):=by
    have H:=hsupport.2
    unfold prefixMass at H
    by_contra! h
    linarith [mul_nonpos_of_nonneg_of_nonpos (prefixCoeff_nonneg w hw N p) h]
  have hpad':=hpad p hp haN
  have hp':prefixCoeff (fun k p q=>interpolationCoeff (s k) p.1 q.1) N p≠0:=by
    rw [←prefixCoeff_congr_before w _ N hweights N le_rfl p]
    exact hp
  rw [he]
  have Hf:(∑k∈Icc m N,ancestralPullback prefixParent (prefixLabelObservable f k) (N-k) (prefixAt le_rfl p))=
      ∑k∈Icc m N,f k (p ⟨min k N,by omega⟩):=sum_congr rfl fun k hk=>terminal_ancestor_label p f (mem_Icc.mp hk).2
  have He:(∑k∈Icc m N,ancestralPullback prefixParent (prefixLabelObservable e k) (N-k) (prefixAt le_rfl p))=
      ∑k∈Icc m N,e k (p ⟨min k N,by omega⟩):=sum_congr rfl fun k hk=>terminal_ancestor_label p e (mem_Icc.mp hk).2
  have Hm:(∑k∈Icc m N,ancestralPullback prefixParent (prefixMarkedObservable θ (τ/8) k) (N-k) (prefixAt le_rfl p))=
      ∑k∈Icc m N,pathMarkCost p θ (τ/8) k:=sum_congr rfl fun k hk=>terminal_ancestor_mark p θ (τ/8) (mem_Icc.mp hk).2
  rw [Hf,He,Hm]
  refine (path_spatialReceiverCharge hm s hs hhalf hτ z₀ lab a θ hθ ν hν u hu hum p hp' hpad'.1 hpad'.2).trans_eq ?_
  change K*(52+4*(1+2/(τ/16)^2)*(∑k∈Icc m N,e k (p ⟨min k N,by omega⟩))+8*∑k∈Icc m N,pathMarkCost p θ (τ/8) k)=_
  ring

end
end R17

end

/-! ## R17.ActualForwardGrid -/

@[expose] public section

namespace R17
open Finset Real Metric MeasureTheory
open scoped BigOperators Classical ENNReal NNReal
noncomputable section
set_option maxHeartbeats 2600000
variable {d M:ℕ} [Nonempty (Fin d)]

def forwardScale (s₀:ℝ) (N k:ℕ):ℝ:=s₀*(2:ℝ)^N/(2:ℝ)^k

lemma forwardScale_pos {s₀:ℝ} (hs:0< s₀) (N k:ℕ):0< forwardScale s₀ N k:=by unfold forwardScale;positivity

lemma forwardScale_half (s₀:ℝ) (N k:ℕ):forwardScale s₀ N (k+1)=forwardScale s₀ N k/2:=by
  unfold forwardScale
  rw [pow_succ]
  ring

lemma forwardScale_physical (s₀:ℝ) {N k:ℕ} (hk:k≤ N):
    forwardScale s₀ N k=physicalScale s₀ (N-k):=by
  unfold forwardScale physicalScale
  have H:(2:ℝ)^N=2^(N-k)*2^k:=(congrArg (fun n:ℕ=>(2:ℝ)^n) (Nat.sub_add_cancel hk).symm).trans (pow_add _ _ _)
  rw [H]
  field_simp [(by positivity : (0:ℝ)<2^k).ne']

def forwardMass (s₀:ℝ) (N:ℕ) (v:X d→X d) (k:ℕ) (q:LatticeIndex d M):ℝ:=
  gridMass (physicalScale s₀ (N-k)) q.1 v

def forwardDirection (e:X d) (s₀:ℝ) (N:ℕ) (v:X d→X d) (k:ℕ) (q:LatticeIndex d M):X d:=
  gridDirection e (physicalScale s₀ (N-k)) q.1 v

/-- Beyond the finite terminal scale use the identity transport,
rather than postulating any fictitious fine cells outside our box.
All actual paths through N have the exact original hat weights. -/
def forwardWeight (s₀:ℝ) (N:ℕ) (k:ℕ) (p q:LatticeIndex d M):ℝ:=
    if k< N then interpolationCoeff (forwardScale s₀ N k) p.1 q.1 else if p=q then 1 else 0

lemma forwardWeight_nonneg (s₀:ℝ) (N k:ℕ) (p q:LatticeIndex d M):
    0≤ forwardWeight s₀ N k p q:=by
  unfold forwardWeight
  split_ifs
  · exact interpolationCoeff_nonneg _ _ _
  · norm_num
  · norm_num

lemma forwardWeight_column {s₀:ℝ} (hs:0< s₀) (hM:0< M) (N k:ℕ) (q:LatticeIndex d M):
    (∑p:LatticeIndex d M,forwardWeight s₀ N k p q)=1:=by
  unfold forwardWeight
  by_cases hk:k< N
  · simp_rw [if_pos hk]
    exact interpolationBox_column (forwardScale_pos hs N k) hM q
  · simp [hk,sum_ite_eq']

theorem forwardGrid_vector {v:X d→X d} (hv:Integrable v volume)
    (e:X d) {s₀:ℝ} (hs:0< s₀) (N k:ℕ)
    (hbox:∀y,v y≠0→∀i,|y i|≤ s₀*(M:ℝ))
    (p:LatticeIndex d M):
    (∑q,(forwardWeight s₀ N k p q*forwardMass s₀ N v (k+1) q) •
      forwardDirection e s₀ N v (k+1) q)=
      forwardMass s₀ N v k p • forwardDirection e s₀ N v k p:=by
  unfold forwardMass forwardDirection
  simp_rw [mul_smul,gridDirection_vector]
  by_cases hk:k< N
  · simp_rw [forwardWeight,if_pos hk,forwardScale_physical s₀ hk.le]
    have he:N-k=N-(k+1)+1:=by omega
    rw [he]
    exact (actual_gridVector_refine hv hs hbox (N-(k+1)) p).symm
  · have h0:N-k=0:=by omega
    have h1:N-(k+1)=0:=by omega
    simp_rw [forwardWeight,if_neg hk,h0,h1,ite_smul,one_smul,zero_smul]
    rw [sum_ite_eq]
    simp

lemma gridMass_positive_support {v:X d→X d} {s:ℝ} {p:Fin d→ℤ}
    (h:0< gridMass s p v):
    ∃y,v y≠0∧tensorHat s p y≠0:=by
  by_contra H
  have H0:∀y,tensorHat s p y • v y=0:=by
    intro y
    by_cases hy:v y=0
    · rw [hy,smul_zero]
    · have hz:tensorHat s p y=0:=by by_contra hn;exact H ⟨y,hy,hn⟩
      rw [hz,zero_smul]
  unfold gridMass gridVector at h
  simp_rw [H0,integral_zero,norm_zero] at h
  exact lt_irrefl _ h

lemma gridMass_centerBound {v:X d→X d} {s s₀:ℝ} (hs:0< s)
    {B:ℕ} (hbox:∀y,v y≠0→∀i,|y i|≤ s₀*(B:ℝ)) {q:Fin d→ℤ}
    (hm:0< gridMass s q v) (i:Fin d):
    |gridCenter s q i|≤ s+s₀*(B:ℝ):=by
  obtain ⟨y,hy,hhat⟩:=gridMass_positive_support hm
  have H:=tensorHat_support_coordinate hs hhat i
  have H':|gridCenter s q i-y i|< s:=by rw [abs_sub_comm];exact H
  have Htri:=abs_add_le (gridCenter s q i-y i) (y i)
  rw [sub_add_cancel] at Htri
  exact Htri.trans (add_le_add H'.le (hbox y hy i))

/-- Genuine padding of every positive terminal path. The endpoint
has positive actual vector mass so its hat meets the true input
support. All earlier ancestors and receiver cubes are then safely
inside the finite box by the exact path-centre drop. -/
theorem actualForward_padding {v:X d→X d} {s₀:ℝ} (hs:0< s₀) (N B:ℕ)
    (hbox:∀y,v y≠0→∀i,|y i|≤ s₀*(B:ℝ))
    (hM:(B:ℝ)+30*(2:ℝ)^N< M)
    (p:Fin (N+1)→LatticeIndex d M)
    (hp:prefixCoeff (forwardWeight s₀ N) N p≠0)
    (hm:0< forwardMass s₀ N v N (p (Fin.last N))):
    let s:=forwardScale s₀ N
    (∀k≤ N,∀i,|gridCenter (s N) (p (Fin.last N)).1 i|< s k*(M:ℝ))∧
    (∀k (hk:k≤ N),∀x∈receiverCube (s k) (p ⟨k,by omega⟩),∀l≤ k,∀i,|x i|< s l*(M:ℝ)):=by
  let s:=forwardScale s₀ N
  have hpos:∀k,0< s k:=forwardScale_pos hs N
  have hhalf:∀k,s (k+1)=s k/2:=forwardScale_half s₀ N
  have hN:s N=s₀:=by change forwardScale s₀ N N=s₀;rw [forwardScale_physical s₀ le_rfl];simp [physicalScale]
  have hsB:∀k,s k≤ s₀*(2:ℝ)^N:=fun k=>by
    have H:=halvingScale_mono s hpos hhalf (Nat.zero_le k)
    simpa [s,forwardScale] using H
  have hs0:∀k≤ N,s₀≤ s k:=fun k hk=>by rw [←hN];exact halvingScale_mono s hpos hhalf hk
  have hM0:0≤(M:ℝ):=Nat.cast_nonneg _
  have hmargin:s₀*(B:ℝ)+30*(s₀*(2:ℝ)^N)< s₀*(M:ℝ):=by
    nlinarith only [mul_lt_mul_of_pos_left hM hs]
  have hp':prefixCoeff (fun l p q=>interpolationCoeff (s l) p.1 q.1) N p≠0:=by
    rw [←prefixCoeff_congr_before (forwardWeight s₀ N) _ N
      (fun l hl p q=>by unfold forwardWeight;rw [if_pos hl]) N le_rfl p]
    exact hp
  have hcenter:∀i,|gridCenter (s N) (p (Fin.last N)).1 i|≤ s₀+s₀*(B:ℝ):=by
    intro i
    unfold forwardMass at hm
    simp only [Nat.sub_self,physicalScale,pow_zero,mul_one] at hm
    rw [hN]
    exact gridMass_centerBound hs hbox hm i
  have hbase:s₀≤ s₀*(2:ℝ)^N:=by
    exact (hs0 0 (Nat.zero_le _)).trans (hsB 0)
  refine ⟨?_,?_⟩
  · intro k hk i
    refine (hcenter i).trans_lt ((show s₀+s₀*(B:ℝ)< s₀*(M:ℝ) by linarith [hbase,hmargin]).trans_le ?_)
    exact mul_le_mul_of_nonneg_right (hs0 k hk) hM0
  · intro k hk x hx l hl i
    have H1:=refinementPath_center_drop s hpos hhalf N p hp' k hk i
    have H2:=abs_add_le (x i-gridCenter (s k) (p ⟨k,by omega⟩).1 i)
      (gridCenter (s k) (p ⟨k,by omega⟩).1 i-gridCenter (s N) (p (Fin.last N)).1 i)
    rw [sub_add_sub_cancel] at H2
    have H3:=abs_add_le (x i-gridCenter (s N) (p (Fin.last N)).1 i)
      (gridCenter (s N) (p (Fin.last N)).1 i)
    rw [sub_add_cancel] at H3
    have H4:|x i-gridCenter (s k) (p ⟨k,by omega⟩).1 i|≤24*s k:=hx i
    have H5:=hcenter i
    have H6:=hsB k
    have H7:=hpos N
    refine (show |x i|< s₀*(M:ℝ) by
      linarith only [H1,H2,H3,H4,H5,H6,H7,hbase,hmargin,hs]).trans_le ?_
    exact mul_le_mul_of_nonneg_right (hs0 l (hl.trans hk)) hM0

lemma sum_reverse_levels (f:ℕ→ℝ) (N:ℕ):
    (∑k∈range (N+1),f (N-k))=∑k∈range (N+1),f k:=by
  refine sum_bij (fun k _=>N-k) ?_ ?_ ?_ ?_
  · intro k hk
    apply mem_range.mpr
    change N-k< N+1
    omega
  · intro k hk l hl he
    have hk':=mem_range.mp hk
    have hl':=mem_range.mp hl
    change N-k=N-l at he
    omega
  · intro k hk
    have hk':=mem_range.mp hk
    exact ⟨N-k,mem_range.mpr (by omega),by change N-(N-k)=k;omega⟩
  · intro k hk;rfl

end
end R17

end

/-! ## R17.GridBadSup -/

@[expose] public section

namespace R17
open Finset Real Metric Set
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 2100000
variable {d M:ℕ} [Nonempty (Fin d)] {I:Type*} [Fintype I] [DecidableEq I]

def gridLabelMarginal (s:ℕ→ℝ) (τ:ℝ) (z₀:LatticeIndex d M) (lab:I→X d)
    (Θ:ℕ→LatticeIndex d M→X d) (ν:ℕ→LatticeIndex d M→I)
    (u:I→ℝ) (k:ℕ) (n:I) (x:X d):ℝ:=
  marginals (fun l=>gridMixedRow (s l) τ z₀ lab (Θ l) (ν l) l x) u (k+1) n

def gridBadLabelSup (s:ℕ→ℝ) (τ:ℝ) (z₀:LatticeIndex d M) (lab:I→X d)
    (Θ:ℕ→LatticeIndex d M→X d) (ν:ℕ→LatticeIndex d M→I)
    (u:I→ℝ) (k:ℕ) (q:LatticeIndex d M) (n:I):ℝ:=
  sSup ((gridLabelMarginal s τ z₀ lab Θ ν u k n) '' receiverCube (s k) q)

lemma receiverCube_nonempty {s:ℝ} (hs:0≤ s) (q:LatticeIndex d M):
    (receiverCube s q).Nonempty:=⟨gridCenter s q.1,fun i=>by simp;positivity⟩

lemma gridLabelMarginal_bounds (s:ℕ→ℝ) {τ:ℝ} (hτ:0<τ) (z₀:LatticeIndex d M) (lab:I→X d)
    (Θ:ℕ→LatticeIndex d M→X d) (ν:ℕ→LatticeIndex d M→I)
    (u:I→ℝ) (hu:∀i,0≤ u i) (hum:∑i,u i=1) (k:ℕ) (n:I) (x:X d):
    0≤ gridLabelMarginal s τ z₀ lab Θ ν u k n x∧gridLabelMarginal s τ z₀ lab Θ ν u k n x≤1:=by
  let P:=fun l=>gridMixedRow (s l) τ z₀ lab (Θ l) (ν l) l x
  have hP:∀k,RowStochastic (P k):=fun k=>gridMixedRow_stochastic hτ z₀ lab _ _ _ _
  have hmn:=marginals_nonneg P u hu hP (k+1)
  exact ⟨hmn n,(single_le_sum (fun j _=>hmn j) (Finset.mem_univ n)).trans_eq
    ((marginals_mass P u hP (k+1)).trans hum)⟩

lemma gridBadLabelSup_ge (s:ℕ→ℝ) {τ:ℝ} (hτ:0<τ) (z₀:LatticeIndex d M) (lab:I→X d)
    (Θ:ℕ→LatticeIndex d M→X d) (ν:ℕ→LatticeIndex d M→I)
    (u:I→ℝ) (hu:∀i,0≤ u i) (hum:∑i,u i=1) (k:ℕ) (q:LatticeIndex d M) (n:I)
    {x:X d} (hx:x∈receiverCube (s k) q):
    gridLabelMarginal s τ z₀ lab Θ ν u k n x≤ gridBadLabelSup s τ z₀ lab Θ ν u k q n:=by
  unfold gridBadLabelSup
  apply le_csSup
  · refine ⟨1,?_⟩
    rintro _ ⟨y,hy,rfl⟩
    exact (gridLabelMarginal_bounds s hτ z₀ lab Θ ν u hu hum k n y).2
  · exact ⟨x,hx,rfl⟩

lemma grid_active_own_near {s:ℝ} (hs:0< s) (q z:LatticeIndex d M)
    {x:X d} (hx:x∈receiverCube s q) (hz:tensorHat s z.1 x≠0):
    z∈gridNeighborhood 80 q:=by
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _,?_⟩
  intro i
  have H:=tensorHat_support_coordinate hs hz i
  have Hu:|x i-gridCenter s q.1 i|≤24*s:=hx i
  have H1:|gridCenter s q.1 i-gridCenter s z.1 i|≤25*s:=by
    refine (abs_sub_le _ (x i) _).trans ?_
    rw [abs_sub_comm (gridCenter s q.1 i) (x i)]
    change |x i-gridCenter s z.1 i|< s at H
    linarith only [Hu,H]
  unfold gridCenter at H1
  rw [←mul_sub,abs_mul,abs_of_pos hs] at H1
  have H2:= (mul_le_mul_iff_of_pos_left hs).mp (show s*|(q.1 i:ℝ)-(z.1 i:ℝ)|≤ s*25 by linarith only [H1])
  have H3:|q.1 i-z.1 i|≤(25:ℤ):=by exact_mod_cast H2
  exact H3.trans (by norm_num)

theorem gridBadLabelSup_charge (s:ℕ→ℝ) (hs:∀k,0< s k) {τ:ℝ} (hτ:0<τ) (hτmax:τ≤1/40)
    (z₀:LatticeIndex d M) (lab:I→X d)
    (a:ℕ→LatticeIndex d M→ℝ) (θ:ℕ→LatticeIndex d M→X d)
    (ν:ℕ→LatticeIndex d M→I) (hν:∀k z,‖lab (ν k z)-preferredDirection (a k) (θ k) z‖≤τ/16)
    (u:I→ℝ) (hu:∀i,0≤ u i) (hum:∑i,u i=1) (k:ℕ) (q:LatticeIndex d M)
    (hpad:∀x∈receiverCube (s k) q,∀i,|x i|< s k*(M:ℝ)):
    let Θ:=fun l=>preferredDirection (a l) (θ l)
    (∑n∈univ.filter (fun n=>1/4<‖lab n-θ k q‖),gridBadLabelSup s τ z₀ lab Θ ν u k q n)≤
      (Fintype.card I:ℝ)*spatialDefect (a k) (θ k) q/(τ/16)^2:=by
  let Θ:=fun l=>preferredDirection (a l) (θ l)
  let Y:=receiverCube (s k) q
  letI:Nonempty Y:=(receiverCube_nonempty (hs k).le q).to_subtype
  let ζ:=fun (x:Y) n=>gridLabelMarginal s τ z₀ lab Θ ν u k n x
  have hζ:∀x n,0≤ζ x n∧ζ x n≤1:=fun x n=>gridLabelMarginal_bounds s hτ z₀ lab Θ ν u hu hum k n x
  have hzero:spatialDefect (a k) (θ k) q≤(τ/16)^2→∀x:Y,∀n,1/4<‖lab n-θ k q‖→ζ x n=0:=by
    intro hE x n hn
    let P:=fun l=>gridMixedRow (s l) τ z₀ lab (Θ l) (ν l) l (x:X d)
    let φ:=fun z=>paddedHat (s k) z₀ z (x:X d)
    have hnear:∀z,φ z≠0→‖Θ k z-θ k q‖≤τ/16:=by
      intro z hz
      have hz':tensorHat (s k) z.1 x≠0:=by
        change paddedHat (s k) z₀ z (x:X d)≠0 at hz
        rwa [paddedHat_eq_interior (hs k) z₀ z (hpad x x.property)] at hz
      have H:=spatialDefect_dominates (a k) (θ k) (grid_active_own_near (hs k) q z x.property hz')
      nlinarith [H.trans hE,norm_nonneg (Θ k z-θ k q)]
    have Hrow:∀j,P k j n=0:=by
      intro j
      unfold P gridMixedRow
      split_ifs
      · exact forcedRow_far_zero hτ hτmax lab (Θ k) (ν k) φ (θ k q) hnear (hν k) j n hn
      · exact replacementRow_far_zero hτ hτmax lab (Θ k) (ν k) φ (θ k q) hnear (hν k) j n hn
    change rowPush (marginals P u k) (P k) n=0
    exact marginal_far_zero_after_row n Hrow
  have H:=badLabel_sup_charge lab (θ k q) ζ hζ (spatialDefect_nonneg _ _ _) hτ hzero
  refine (le_of_eq ?_).trans H
  apply Finset.sum_congr rfl
  intro n _
  unfold gridBadLabelSup
  congr 1
  ext t
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨⟨x,hx⟩,rfl⟩
  · rintro ⟨x,rfl⟩
    exact ⟨x,x.property,rfl⟩

end
end R17

end

/-! ## R17.ActualForwardWeights -/

@[expose] public section

namespace R17
open Finset Real MeasureTheory Metric
open scoped BigOperators Classical ENNReal NNReal Topology
noncomputable section
set_option maxHeartbeats 2600000
variable {d M:ℕ} [Nonempty (Fin d)] {I:Type*} [Fintype I] [DecidableEq I]

def angularGridConstant (d:ℕ):ℝ:=(8*(2048^d:ℝ)/(1/3)^d)*11
def historyGridConstant (d:ℕ) (τ:ℝ):ℝ:=
  let C:=rowCompareConstant d τ*(1+25*(d:ℝ))
  let K:=C+rowCap d*C
  K*(52+4*(1+2/(τ/16)^2)*angularGridConstant d+8*(1+2/(τ/8)^2))

lemma angularGridConstant_nonneg (d:ℕ):0≤ angularGridConstant d:=by unfold angularGridConstant;positivity

/-- Literal complete source (4.5) and (4.6) for the actual finite
grid and smooth-gradient vector moments (indeed arbitrary integrable
vector field). The constants are independent of its support, the
number of scales, and the lattice box. -/
theorem actualForward_weights {v:X d→X d} (hv:Integrable v volume) (e:X d) (he:‖e‖=1)
    {s₀:ℝ} (hs:0< s₀) (N B:ℕ) (hbox:∀y,v y≠0→∀i,|y i|≤ s₀*(B:ℝ))
    (hM:(B:ℝ)+30*(2:ℝ)^N< M)
    {τ:ℝ} (hτ:0<τ) (hτmax:τ≤1/40) (z₀:LatticeIndex d M)
    (lab:I→X d) (u:I→ℝ) (hu:∀i,0≤ u i) (hum:∑i,u i=1)
    (ν:ℕ→LatticeIndex d M→I)
    (hν:∀k z,‖lab (ν k z)-preferredDirection (forwardMass s₀ N v k) (forwardDirection e s₀ N v k) z‖≤τ/16):
    let s:=forwardScale s₀ N
    let a:=forwardMass (M:=M) s₀ N v
    let θ:=forwardDirection (M:=M) e s₀ N v
    let Θ:=fun k=>preferredDirection (a k) (θ k)
    (∑k∈range (N+1),∑q,a k q*spatialReceiverCharge s τ z₀ lab Θ ν u N k q)≤
        historyGridConstant d τ*(∫y,‖v y‖ ∂volume) ∧
    (∑k∈range (N+1),∑q,a k q*(∑n∈univ.filter (fun n=>1/4<‖lab n-θ k q‖),
        gridBadLabelSup s τ z₀ lab Θ ν u k q n))≤
        ((Fintype.card I:ℝ)/(τ/16)^2*angularGridConstant d)*(∫y,‖v y‖ ∂volume):=by
  let s:=forwardScale s₀ N
  let a:=forwardMass (M:=M) s₀ N v
  let θ:=forwardDirection (M:=M) e s₀ N v
  let Θ:=fun k=>preferredDirection (a k) (θ k)
  let w:=forwardWeight (d:=d) (M:=M) s₀ N
  let V:=∫y,‖v y‖ ∂volume
  let C:=rowCompareConstant d τ*(1+25*(d:ℝ))
  let K:=C+rowCap d*C
  have hC:0≤ C:=mul_nonneg (rowCompareConstant_nonneg d τ) (by positivity)
  have hK:0≤ K:=add_nonneg hC (mul_nonneg (by unfold rowCap;positivity) hC)
  have hM0:0< M:=by
    have H:(0:ℝ)<(M:ℝ):=lt_of_le_of_lt (by positivity : 0≤(B:ℝ)+30*(2:ℝ)^N) hM
    exact_mod_cast H
  have hbox':∀y,v y≠0→∀i,|y i|≤ s₀*(M:ℝ):=fun y hy i=>
    (hbox y hy i).trans (mul_le_mul_of_nonneg_left (by linarith [show 0≤30*(2:ℝ)^N by positivity]) hs.le)
  have hA:∀k,∑q,a k q≤ V:=fun k=>gridMass_sum_le hv (physicalScale_pos hs (N-k)) M
  have hA0:∀k q,0≤ a k q:=fun k q=>gridMass_nonneg _ _ _
  have hθ:∀k q,‖θ k q‖=1:=fun k q=>gridDirection_unit e he _ _ _
  have hAng:(∑k∈range (N+1),∑q,a k q*spatialDefect (a k) (θ k) q)≤ angularGridConstant d*V:=by
    have H:=actual_global_angular_charge hv e he hs hM0 hbox' (N+1)
    have Hrev:=sum_reverse_levels (fun k=>∑q:LatticeIndex d M,gridMass (physicalScale s₀ k) q.1 v*
      gridAngularDefect e s₀ M k v q) N
    change _≤ angularGridConstant d*V at H
    change (∑k∈range (N+1),∑q:LatticeIndex d M,gridMass (physicalScale s₀ (N-k)) q.1 v*
      gridAngularDefect e s₀ M (N-k) v q)≤_
    rw [Hrev]
    exact H
  constructor
  · have H:=gridReceiver_global s (forwardScale_pos hs N) (forwardScale_half s₀ N) hτ z₀ lab w a θ
      (forwardWeight_nonneg s₀ N) hA0 (forwardWeight_column hs hM0 N)
      (fun k hk p q=>by unfold w forwardWeight;rw [if_pos hk]) hθ
      (fun k p=>forwardGrid_vector hv e hs N k hbox' p) ν hν u hu hum
      (fun p hp hm=>actualForward_padding hs N B hbox hM p hp hm)
    change _≤ historyGridConstant d τ*V
    refine H.trans ?_
    have H1:=mul_le_mul_of_nonneg_left (hA N) (mul_nonneg (by norm_num : 0≤(52:ℝ)) hK)
    have H2:=mul_le_mul_of_nonneg_left hAng (mul_nonneg (by positivity : 0≤4*(1+2/(τ/16)^2)) hK)
    have H3:=mul_le_mul_of_nonneg_left (add_le_add (hA 0) (mul_le_mul_of_nonneg_left (hA N)
      (by positivity : 0≤2/(τ/8)^2))) (mul_nonneg (by norm_num:0≤(8:ℝ)) hK)
    refine (add_le_add (add_le_add H1 H2) H3).trans_eq ?_
    unfold historyGridConstant K C
    ring
  · have hterm:∀k∈range (N+1),∀q,a k q*(∑n∈univ.filter (fun n=>1/4<‖lab n-θ k q‖),
        gridBadLabelSup s τ z₀ lab Θ ν u k q n)≤
          (Fintype.card I:ℝ)/(τ/16)^2*(a k q*spatialDefect (a k) (θ k) q):=by
      intro k hk q
      have hkN:k≤ N:=by have H:=mem_range.mp hk;omega
      by_cases h:a k q=0
      · simp [h]
      · have hpos:0< a k q:=lt_of_le_of_ne (hA0 k q) (Ne.symm h)
        have hpad:∀x∈receiverCube (s k) q,∀i,|x i|< s k*(M:ℝ):=by
          intro x hx i
          have hs':0< s k:=forwardScale_pos hs N k
          have hsc:s₀≤ s k:=by
            dsimp [s]
            rw [forwardScale_physical s₀ hkN]
            exact by
              simpa [physicalScale] using (physicalScale_mono hs (l:=0) (k:=N-k) (Nat.zero_le _))
          have hsc2:s k≤ s₀*(2:ℝ)^N:=by
            have H:=halvingScale_mono s (forwardScale_pos hs N) (forwardScale_half s₀ N) (Nat.zero_le k)
            simpa [s,forwardScale] using H
          have hcenter:|gridCenter (s k) q.1 i|≤ s k+s₀*(B:ℝ):=by
            have H:0< gridMass (s k) q.1 v:=by dsimp [s];rw [forwardScale_physical s₀ hkN];exact hpos
            exact gridMass_centerBound hs' hbox H i
          have Htri:=abs_add_le (x i-gridCenter (s k) q.1 i) (gridCenter (s k) q.1 i)
          rw [sub_add_cancel] at Htri
          have Hx:|x i-gridCenter (s k) q.1 i|≤24*s k:=hx i
          have Hmargin:=mul_lt_mul_of_pos_left hM hs
          exact (show |x i|< s₀*(M:ℝ) by nlinarith only [Htri,Hx,hcenter,hsc,hsc2,Hmargin,hs']).trans_le
            (mul_le_mul_of_nonneg_right hsc (Nat.cast_nonneg _))
        have H:=gridBadLabelSup_charge s (forwardScale_pos hs N) hτ hτmax z₀ lab a θ ν hν u hu hum k q hpad
        refine (mul_le_mul_of_nonneg_left H hpos.le).trans_eq ?_
        ring
    refine (sum_le_sum (fun k hk=>sum_le_sum (fun q _=>hterm k hk q))).trans ?_
    simp_rw [←mul_sum]
    exact (mul_le_mul_of_nonneg_left hAng (by positivity :0≤(Fintype.card I:ℝ)/(τ/16)^2)).trans_eq (by ring)

end
end R17

end
