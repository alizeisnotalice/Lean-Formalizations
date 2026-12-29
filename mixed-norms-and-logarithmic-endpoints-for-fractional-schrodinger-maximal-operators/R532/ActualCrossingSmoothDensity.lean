module
public import R532.ActualCrossingFiniteAdjoint
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Normed.Lp.SmoothApprox

@[expose] public section
namespace R532
open Set MeasureTheory Filter Function Metric
open scoped Classical ENNReal NNReal Topology FourierTransform InnerProductSpace ComplexConjugate ContDiff
noncomputable section
set_option maxHeartbeats 3000000

/-- Smooth approximation with a fixed enlarged compact support, in
both L² and any real p≥2. The second convergence is from ordinary
density, the first from actual finite-measure Hölder, not an assumed
simultaneous dense range. -/
theorem actualCrossing_smooth_approx {p:ℝ}(hp:2≤p){r:ℝ}(hr:0<r)(g:ℝ→ℂ)
    (hg:Measurable g)(hgp:MemLp g (ENNReal.ofReal p) volume)
    (hgs:∀x∉closedBall (0:ℝ) r,g x=0):
    ∃C≥0,∀ε>0,∃v:SchwartzMap ℝ ℂ,
      eLpNorm ((v:ℝ→ℂ)-g) (ENNReal.ofReal p) volume≤ENNReal.ofReal ε∧
      eLpNorm ((v:ℝ→ℂ)-g) 2 volume≤ENNReal.ofReal (C*ε):=by
  let φ:ContDiffBump (0:ℝ):=⟨r,r+1,hr,by linarith⟩
  let S:=closedBall (0:ℝ) (r+1)
  have hS:MeasurableSet S:=measurableSet_closedBall
  have hSV:volume S≠⊤:=((isCompact_closedBall (x:=(0:ℝ)) (r:=r+1)).measure_lt_top (μ:=volume)).ne
  have hφ:∀x,‖(φ x:ℂ)‖≤1:=fun x=>by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg φ.nonneg]
    exact φ.le_one
  have hφg:∀x:ℝ,(φ x:ℂ)*g x=g x:=by
    intro x
    by_cases hx:x∈closedBall (0:ℝ) r
    · rw [φ.one_of_mem_closedBall hx,Complex.ofReal_one,one_mul]
    · rw [hgs x hx,mul_zero]
  let C:ℝ:=(volume.real S)^(1/2-1/p)
  refine ⟨C,by dsimp[C];positivity,fun ε hε=>?_⟩
  obtain ⟨w,hwS,hwSmooth,hw⟩:=MemLp.exist_eLpNorm_sub_le ENNReal.ofReal_ne_top
    (by simpa using ENNReal.ofReal_le_ofReal (show 1≤p by linarith)) hgp hε
  let v:SchwartzMap ℝ ℂ:=
    (hwS.mul_left (f:=fun x:ℝ=>(φ x:ℂ))).toSchwartzMap
      ((Complex.ofRealCLM.contDiff.comp φ.contDiff).mul hwSmooth)
  have hV:∀x:ℝ,v x=(φ x:ℂ)*w x:=fun _=>rfl
  have hE:∀x:ℝ,‖v x-g x‖≤‖w x-g x‖:=by
    intro x
    have he:v x-g x=(φ x:ℂ)*(w x-g x):=by rw [hV,mul_sub,hφg]
    rw [he,norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg (w x-g x)) (hφ x)
  have hgp1:eLpNorm ((v:ℝ→ℂ)-g) (ENNReal.ofReal p) volume≤ENNReal.ofReal ε:=by
    have H:=eLpNorm_mono (p:=ENNReal.ofReal p) (f:=((v:ℝ→ℂ)-g)) (g:=w-g) (μ:=volume) ((v.continuous.aestronglyMeasurable).sub hg.aestronglyMeasurable)
      (fun x=>hE x)
    have H':eLpNorm (w-g) (ENNReal.ofReal p) volume=eLpNorm (g-w) (ENNReal.ofReal p) volume:=by
      apply eLpNorm_congr_norm_ae ((hwSmooth.continuous.aestronglyMeasurable).sub hg.aestronglyMeasurable)
        (hg.aestronglyMeasurable.sub hwSmooth.continuous.aestronglyMeasurable)
      exact ae_of_all _ fun x=>norm_sub_rev _ _
    exact H.trans (H'.trans_le hw)
  refine ⟨v,hgp1,?_⟩
  let G:ℝ→ℂ:=(v:ℝ→ℂ)-g
  have hOff:∀x∉S,G x=0:=by
    intro x hx
    have hxr:x∉closedBall (0:ℝ) r:=fun h=>hx (closedBall_subset_closedBall (by linarith) h)
    have hφ0:φ x=0:=by
      by_contra h
      have hx':x∈Function.support φ:=h
      rw [φ.support_eq] at hx'
      exact hx (ball_subset_closedBall hx')
    change v x-g x=0
    rw [hV,hφ0,hgs x hxr,Complex.ofReal_zero,zero_mul,sub_zero]
  have hEq:S.indicator G=G:=by
    funext x
    by_cases hx:x∈S
    · exact indicator_of_mem hx _
    · rw [indicator_of_notMem hx,hOff x hx]
  have hG:Measurable G:=v.continuous.measurable.sub hg
  have H:=eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ:=volume.restrict S) (f:=G)
    (show (2:ℝ≥0∞)≤ENNReal.ofReal p by simpa using ENNReal.ofReal_le_ofReal hp) hG.aestronglyMeasurable
  rw [←eLpNorm_indicator_eq_eLpNorm_restrict hS.nullMeasurableSet,
    ←eLpNorm_indicator_eq_eLpNorm_restrict hS.nullMeasurableSet,hEq] at H
  have HE:volume.restrict S univ=volume S:=by simp
  rw [HE,ENNReal.toReal_ofReal (by linarith : 0≤p),ENNReal.toReal_ofNat] at H
  have hpow:0≤1/2-1/p:=sub_nonneg.mpr (one_div_le_one_div_of_le (by norm_num) hp)
  have hC: (volume S)^(1/2-1/p)=ENNReal.ofReal C:=by
    rw [show volume S=ENNReal.ofReal (volume.real S) from (ENNReal.ofReal_toReal hSV).symm,
      ENNReal.ofReal_rpow_of_nonneg measureReal_nonneg hpow]
  rw [hC] at H
  refine H.trans ?_
  rw [ENNReal.ofReal_mul (show 0≤C by dsimp[C];positivity),mul_comm]
  gcongr

end
end R532
