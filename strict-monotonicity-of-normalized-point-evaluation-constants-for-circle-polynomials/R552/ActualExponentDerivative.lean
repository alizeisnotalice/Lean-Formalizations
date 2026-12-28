module
public import R552.ActualCircleStrictConvex
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
namespace R552
open Set Filter Topology MeasureTheory
open scoped ENNReal BigOperators NNReal

def powerEntropy (x p : ℝ) : ℝ := x^p*Real.log x

theorem powerEntropy_small_bound {x p t : ℝ} (hx : 0≤x) (hx1 : x≤1) (ht : 0<t) (hp : 2*t≤p) :
    ‖powerEntropy x p‖≤x^t/t := by
  by_cases hz : x=0
  · simp [hz,powerEntropy,ht.ne']
  have hxp : 0<x := lt_of_le_of_ne hx (Ne.symm hz)
  have hpt : t≤p-t := by linarith
  have hpow : x^(p-t)≤x^t := Real.rpow_le_rpow_of_exponent_ge hxp hx1 hpt
  have hbase := (Real.abs_log_mul_self_rpow_lt x t hxp hx1 ht).le
  rw [powerEntropy,Real.norm_eq_abs,←show x^t*x^(p-t)=x^p by rw [←Real.rpow_add hxp]; ring_nf]
  have he : x^t*x^(p-t)*Real.log x=x^(p-t)*(Real.log x*x^t) := by ring
  rw [he,abs_mul,abs_of_nonneg (Real.rpow_nonneg hx _)]
  exact (mul_le_mul hpow hbase (abs_nonneg _) (Real.rpow_nonneg hx _)).trans_eq (by ring)

theorem powerEntropy_joint_continuous :
    Continuous (fun q : ℝ≥0 × PositiveExponent => powerEntropy q.1 q.2) := by
  apply continuous_iff_continuousAt.mpr
  intro q
  by_cases hq : q.1=0
  · let t : ℝ := (q.2:ℝ)/4
    have ht : 0<t := by dsimp [t]; linarith [q.2.property]
    have he : powerEntropy (q.1:ℝ) q.2=0 := by simp [hq,powerEntropy]
    rw [ContinuousAt,he]
    apply squeeze_zero_norm'
    · have h1 : Tendsto (fun v : NNReal × PositiveExponent => (v.1:ℝ)) (𝓝 q) (𝓝 (q.1:ℝ)) :=
        (NNReal.continuous_coe.comp continuous_fst).continuousAt
      have h2 : Tendsto (fun v : NNReal × PositiveExponent => (v.2:ℝ)) (𝓝 q) (𝓝 (q.2:ℝ)) :=
        (continuous_subtype_val.comp continuous_snd).continuousAt
      filter_upwards [h1 (Iio_mem_nhds (show (q.1:ℝ)<1 by simp [hq])),h2 (Ioi_mem_nhds (show 2*t<(q.2:ℝ) by dsimp [t]; linarith [q.2.property]))] with v hv hv' 
      exact powerEntropy_small_bound v.1.property hv.le ht hv'.le
    · have h : Continuous (fun v : NNReal × PositiveExponent => (v.1:ℝ)^t/t) := ((NNReal.continuous_coe.comp continuous_fst).rpow_const (fun _ => Or.inr ht.le)).div_const t
      simpa [hq,ht.ne'] using h.continuousAt (x:=q).tendsto
  · have hx : (q.1:ℝ)≠0 := NNReal.coe_ne_zero.mpr hq
    let g (v : NNReal × PositiveExponent) := ((v.1:ℝ),(v.2:ℝ))
    have hg : Continuous g := (NNReal.continuous_coe.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd)
    have hg1 : Continuous (fun v : NNReal × PositiveExponent => (v.1:ℝ)) := NNReal.continuous_coe.comp continuous_fst
    have hpow : ContinuousAt (fun v : NNReal × PositiveExponent => (v.1:ℝ)^(v.2:ℝ)) q :=
      (Real.continuousAt_rpow_of_ne (g q) hx).comp hg.continuousAt
    have hlog : ContinuousAt (fun v : NNReal × PositiveExponent => Real.log (v.1:ℝ)) q :=
      (Real.continuousAt_log hx).comp' (f:=fun v : NNReal × PositiveExponent => (v.1:ℝ)) (x:=q) hg1.continuousAt
    exact hpow.mul hlog

theorem hasDerivAt_power {x p : ℝ} (hx : 0≤x) (hp : 0<p) :
    HasDerivAt (fun q => x^q) (powerEntropy x p) p := by
  by_cases hz : x=0
  · subst x
    simp only [powerEntropy,Real.log_zero,mul_zero]
    apply (hasDerivAt_const p (0:ℝ)).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hp] with q hq
    exact Real.zero_rpow (ne_of_gt hq)
  · have hxp : 0<x := lt_of_le_of_ne hx (Ne.symm hz)
    simpa [powerEntropy,mul_comm] using (Real.hasStrictDerivAt_const_rpow hxp p).hasDerivAt

def coeffEntropy {n : ℕ} (p : ℝ) (a : CircleCoeff n) : ℝ :=
  ∫ x,powerEntropy ‖coeffBoundary a x‖ p ∂circleProbability

theorem coeffEntropy_joint_continuous {n : ℕ} :
    Continuous (fun q : PositiveExponent × CircleCoeff n => coeffEntropy q.1 q.2) := by
  letI : LocallyCompactSpace PositiveExponent := (isOpen_Ioi (a:=(0:ℝ))).locallyCompactSpace
  let f (q : PositiveExponent × CircleCoeff n) (x : CirclePoint) := powerEntropy ‖coeffBoundary q.2 x‖ q.1
  have h : Continuous (Function.uncurry f) :=
    powerEntropy_joint_continuous.comp
      ((coeffBoundary_continuous.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd)).nnnorm.prodMk
        (continuous_fst.comp continuous_fst))
  simpa [f,coeffEntropy,Measure.restrict_univ] using
    (continuous_parametric_integral_of_continuous (μ:=circleProbability) h (s:=univ) isCompact_univ)

theorem coeffMoment_hasDerivAt {n : ℕ} {p : ℝ} (hp : 0<p) (a : CircleCoeff n) :
    HasDerivAt (fun q => coeffMoment q a) (coeffEntropy p a) p := by
  let J := Icc (p/2) (p+1)
  have hJ : J∈𝓝 p := Icc_mem_nhds (by linarith) (by linarith)
  let B := {q : ℝ // q∈J}
  let toP (q : B) : PositiveExponent := ⟨q.1,by have h:=q.2.1; dsimp [J] at h; linarith⟩
  have htoP : Continuous toP := continuous_subtype_val.subtype_mk _
  have hE : Continuous (fun x : B × CirclePoint => powerEntropy ‖coeffBoundary a x.2‖ (x.1:ℝ)) :=
    powerEntropy_joint_continuous.comp
      ((coeffBoundary_continuous.comp (continuous_const.prodMk continuous_snd)).nnnorm.prodMk
        (htoP.comp continuous_fst))
  letI : CompactSpace B := isCompact_iff_compactSpace.mp (isCompact_Icc : IsCompact J)
  obtain ⟨C,hC⟩ := (isCompact_univ (X:=B × CirclePoint)).bddAbove_image hE.norm.continuousOn
  have hb : ∀ x : CirclePoint,∀ q∈J,‖powerEntropy ‖coeffBoundary a x‖ q‖≤C := by
    intro x q hq
    exact hC ⟨(⟨q,hq⟩,x),mem_univ _,rfl⟩
  have hcont (q : ℝ) (hq : 0<q) : Continuous (fun x : CirclePoint => ‖coeffBoundary a x‖^q) :=
    ((coeffBoundary_continuous.comp (continuous_const.prodMk continuous_id)).norm).rpow_const
      (fun _ => Or.inr hq.le)
  have hecont : Continuous (fun x : CirclePoint => powerEntropy ‖coeffBoundary a x‖ p) :=
    hE.comp ((continuous_const : Continuous (fun _ : CirclePoint => (⟨p,⟨by change p/2≤p; linarith,by change p≤p+1; linarith⟩⟩ : B))).prodMk continuous_id)
  apply (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ:=circleProbability) (bound:=fun _ => C)
    (F:=fun q x => ‖coeffBoundary a x‖^q) (F':=fun q x => powerEntropy ‖coeffBoundary a x‖ q)
    hJ ?_ ?_ hecont.aestronglyMeasurable (ae_of_all _ hb) (integrable_const _) ?_).2
  · filter_upwards [Ioi_mem_nhds hp] with q hq
    exact (hcont q hq).aestronglyMeasurable
  · exact (hcont p hp).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  · exact ae_of_all _ fun x q hq => hasDerivAt_power (norm_nonneg _) (by have h : p/2≤q:=hq.1; linarith)

end R552
