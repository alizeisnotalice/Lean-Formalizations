module
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set

@[expose] public section
namespace R545.Actual
open MeasureTheory Set Metric
open scoped ENNReal NNReal Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 5000000

theorem actual_min_power_interpolation {x y θ:ℝ}(hx:0≤x)(hy:0≤y)(hθ:0≤θ)(hθ1:θ≤1):
    min x y≤x^θ*y^(1-θ):=by
  have hP:0≤1-θ:=sub_nonneg.mpr hθ1
  calc
    _=(min x y)^(θ+(1-θ)):=by rw[show θ+(1-θ)=1 by ring,Real.rpow_one]
    _=(min x y)^θ*(min x y)^(1-θ):=Real.rpow_add_of_nonneg (le_min hx hy) hθ hP
    _≤_:=mul_le_mul (Real.rpow_le_rpow (le_min hx hy) (min_le_left _ _) hθ)
      (Real.rpow_le_rpow (le_min hx hy) (min_le_right _ _) hP)
      (Real.rpow_nonneg (le_min hx hy) _) (Real.rpow_nonneg hx _)

/-- Two-endpoint interpolation for actual single dyadic-amplitude
bands: the weaker logarithmic loss comes only from summing the finite bands.
No Riesz–Thorin theorem is assumed. -/
theorem actual_dyadic_band_bilinear_scalar {r K a b m n V:ℝ}
    (hr:1<r)(hr2:r<2)(hK:0≤K)(ha:0<a)(hb:0<b)(hm:0≤m)(hn:0≤n)
    (h1:V≤K*(2*a*m)*(2*b*n))
    (h2:V≤(2*a*m^(1/2:ℝ))*(2*b*n^(1/2:ℝ))):
    V≤4*K^(2/r-1)*(a*m^(1/r))*(b*n^(1/r)):=by
  let θ:ℝ:=2/r-1
  have hRp:0<r:=by linarith
  have hθ:0<θ:=by dsimp[θ];exact sub_pos.2 ((lt_div_iff₀ hRp).2 (by linarith))
  have hθ1:θ<1:=by dsimp[θ];apply sub_lt_iff_lt_add.2;exact (div_lt_iff₀ hRp).2 (by linarith)
  have h1θ:0<1-θ:=by linarith
  let A:=2*a*(2*b)
  have hA:0<A:=by unfold A;positivity
  have H:=actual_min_power_interpolation (x:=K*A*(m*n)) (y:=A*(m^(1/2:ℝ)*n^(1/2:ℝ)))
    (θ:=θ) (by positivity) (by positivity) hθ.le hθ1.le
  refine (le_min (h1.trans_eq (by dsimp[A];ring)) (h2.trans_eq (by dsimp[A];ring))).trans (H.trans_eq ?_)
  rw[Real.mul_rpow (by positivity) (by positivity),Real.mul_rpow hK hA.le,
    Real.mul_rpow hm hn,Real.mul_rpow hA.le (by positivity),
    Real.mul_rpow (Real.rpow_nonneg hm _) (Real.rpow_nonneg hn _),
    ←Real.rpow_mul hm,←Real.rpow_mul hn]
  have hE:θ+(1/2:ℝ)*(1-θ)=1/r:=by dsimp[θ];ring
  have hAeq:A^θ*A^(1-θ)=A:=by rw[←Real.rpow_add hA,show θ+(1-θ)=1 by ring,Real.rpow_one]
  rw[show K^θ*A^θ*(m^θ*n^θ)*(A^(1-θ)*(m^((1/2:ℝ)*(1-θ))*n^((1/2:ℝ)*(1-θ))))=
      K^θ*(A^θ*A^(1-θ))*(m^θ*m^((1/2:ℝ)*(1-θ)))*(n^θ*n^((1/2:ℝ)*(1-θ))) by ring,
      hAeq,←Real.rpow_add_of_nonneg hm hθ.le (by positivity),←Real.rpow_add_of_nonneg hn hθ.le (by positivity),hE]
  dsimp[A,θ]
  ring

theorem actual_finite_band_norm_control {X:Type*}[MeasurableSpace X](μ:Measure X)[IsFiniteMeasure μ]
    (g:X→ℂ)(hg:Measurable g)(S:Set X)(hS:MeasurableSet S)
    {r a:ℝ}(hr:1<r)(ha:0<a)(hSupp:∀x∉S,g x=0)
    (hBand:∀x∈S,a≤‖g x‖∧‖g x‖≤2*a):
    (∫x,‖g x‖∂μ)≤2*a*μ.real S ∧
    (∫x,‖g x‖^2∂μ)^(1/2:ℝ)≤2*a*(μ.real S)^(1/2:ℝ) ∧
    a*(μ.real S)^(1/r)≤(∫x,‖g x‖^r∂μ)^(1/r):=by
  have hr0:0<r:=by linarith
  have hB(x:X):‖g x‖≤2*a:=by
    by_cases hx:x∈S
    · exact (hBand x hx).2
    · rw[hSupp x hx,norm_zero];positivity
  have hI (p:ℝ)(hp:0≤p):Integrable (fun x=>‖g x‖^p) μ:=
    (integrable_const ((2*a)^p)).mono (hg.norm.pow_const _).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x=>by
        rw[Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),Real.norm_of_nonneg (by positivity)]
        exact Real.rpow_le_rpow (norm_nonneg _) (hB x) hp)
  have hM(p:ℝ)(hp:0<p):(μ.real S)*a^p≤∫x,‖g x‖^p∂μ ∧
      (∫x,‖g x‖^p∂μ)≤μ.real S*(2*a)^p:=by
    have Hlo:∀x,S.indicator (fun _=>a^p) x≤‖g x‖^p:=by
      intro x
      by_cases hx:x∈S
      · rw[indicator_of_mem hx]
        exact Real.rpow_le_rpow ha.le (hBand x hx).1 hp.le
      · rw[indicator_of_notMem hx];positivity
    have Hhi:∀x,‖g x‖^p≤S.indicator (fun _=>(2*a)^p) x:=by
      intro x
      by_cases hx:x∈S
      · rw[indicator_of_mem hx];exact Real.rpow_le_rpow (norm_nonneg _) (hB x) hp.le
      · rw[indicator_of_notMem hx,hSupp x hx,norm_zero,Real.zero_rpow hp.ne']
    have H1:=integral_mono ((integrable_const _).indicator hS) (hI p hp.le) Hlo
    have H2:=integral_mono (hI p hp.le) ((integrable_const _).indicator hS) Hhi
    rw[integral_indicator hS,integral_const,smul_eq_mul,Measure.real,Measure.restrict_apply MeasurableSet.univ,univ_inter] at H1 H2
    exact ⟨H1,H2⟩
  have hS0:0≤μ.real S:=measureReal_nonneg
  refine ⟨?_,?_,?_⟩
  · simpa [Real.rpow_one,mul_comm] using (hM 1 zero_lt_one).2
  · have H:=Real.rpow_le_rpow (integral_nonneg fun x=>Real.rpow_nonneg (norm_nonneg _) 2) (hM 2 two_pos).2 (by norm_num:0≤(1/2:ℝ))
    rw[Real.mul_rpow hS0 (by positivity),←Real.rpow_mul (by positivity),show (2:ℝ)*(1/2)=1 by norm_num,Real.rpow_one,mul_comm] at H
    simpa only[Real.rpow_two] using H
  · have H:=Real.rpow_le_rpow (by positivity) (hM r hr0).1 (by positivity:0≤1/r)
    rw[Real.mul_rpow hS0 (by positivity),←Real.rpow_mul ha.le,show r*(1/r)=1 by field_simp,Real.rpow_one,mul_comm] at H
    exact H

end
end R545.Actual
