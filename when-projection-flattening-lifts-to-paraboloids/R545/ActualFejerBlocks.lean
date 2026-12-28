module
public import R545.ActualGaussianProductAmplitude
public import R545.ActualGraphCoordinates
public import Mathlib.Analysis.Calculus.BumpFunction.Basic

@[expose] public section
namespace R545.Actual
open MeasureTheory Set Metric R543.Actual R543.GroupedConvolution
open scoped ENNReal NNReal Classical BigOperators Pointwise Topology RealInnerProductSpace FourierTransform
noncomputable section
set_option maxHeartbeats 7000000

def quadraticChirp {d:ℕ}(t:ℝ)(x:EVec d):ℂ:=
  Complex.exp (Complex.ofReal (2*Real.pi*t*‖x‖^2)*Complex.I)

theorem quadraticChirp_norm {d:ℕ}(t:ℝ)(x:EVec d):‖quadraticChirp t x‖=1:=by unfold quadraticChirp;exact Complex.norm_exp_ofReal_mul_I _

theorem quadraticChirp_mul {d:ℕ}(s t:ℝ)(x:EVec d):
    quadraticChirp s x*quadraticChirp t x=quadraticChirp (s+t) x:=by
  unfold quadraticChirp
  rw[←Complex.exp_add]
  congr 1;push_cast;ring

theorem quadraticChirp_conj {d:ℕ}(t:ℝ)(x:EVec d):
    star (quadraticChirp t x)=quadraticChirp (-t) x:=by
  unfold quadraticChirp
  change (starRingEnd ℂ) (Complex.exp (Complex.ofReal (2*Real.pi*t*‖x‖^2)*Complex.I))=_
  rw[←Complex.exp_conj]
  congr 1
  rw[map_mul,Complex.conj_ofReal,Complex.conj_I]
  push_cast
  ring

def fejerQuadratic {d:ℕ}(M:ℕ)(N:ℝ)(x:EVec d):ℝ:=
  ‖∑j:Fin M,quadraticChirp (N*(j:ℝ)) x‖^2/(M:ℝ)

theorem fejerQuadratic_nonneg {d:ℕ}(M:ℕ)(N:ℝ)(x:EVec d):0≤fejerQuadratic M N x:=by
  unfold fejerQuadratic;positivity

theorem fejerQuadratic_continuous {d:ℕ}(M:ℕ)(N:ℝ):
    Continuous (fejerQuadratic (d:=d) M N):=by
  unfold fejerQuadratic quadraticChirp
  fun_prop

theorem fejerQuadratic_bound {d:ℕ}(M:ℕ)(N:ℝ)(x:EVec d):fejerQuadratic M N x≤M:=by
  have h:‖∑j:Fin M,quadraticChirp (N*(j:ℝ)) x‖≤M:=by
    apply (norm_sum_le _ _).trans_eq
    simp[quadraticChirp_norm]
  by_cases he:M=0
  · simp[fejerQuadratic,he]
  · have hM:0<(M:ℝ):=by exact_mod_cast Nat.pos_of_ne_zero he
    apply (div_le_iff₀ hM).mpr
    rw[←pow_two]
    exact pow_le_pow_left₀ (norm_nonneg _) h 2

theorem fejerQuadratic_expand {d:ℕ}(M:ℕ)(N:ℝ)(x:EVec d):
    (fejerQuadratic M N x:ℂ)=
      (∑i:Fin M,∑j:Fin M,quadraticChirp (N*((i:ℝ)-(j:ℝ))) x)/(M:ℂ):=by
  let S:=∑i:Fin M,quadraticChirp (N*(i:ℝ)) x
  change Complex.ofReal (‖S‖^2/(M:ℝ))=_
  have hS: Complex.ofReal (‖S‖^2)=S*(starRingEnd ℂ) S:=by
    rw[←Complex.normSq_eq_norm_sq,Complex.mul_conj]
  rw[Complex.ofReal_div,hS,Complex.ofReal_natCast]
  congr 1
  dsimp[S]
  rw[map_sum,Finset.sum_mul]

  apply Finset.sum_congr rfl
  intro i _
  rw[Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  change quadraticChirp (N*(i:ℝ)) x*star (quadraticChirp (N*(j:ℝ)) x)=_
  rw[quadraticChirp_conj,quadraticChirp_mul]
  congr 1
  ring

def gaussianRealCutoff {d:ℕ}(a:SchwartzMap (EVec d) ℝ)(x:EVec d):ℝ:=
  a x*Real.exp (-Real.pi*‖x‖^2)

def fejerDensity {d:ℕ}(a:SchwartzMap (EVec d) ℝ)(M:ℕ)(N:ℝ)(x:EVec d):ℝ:=
  gaussianRealCutoff a x*fejerQuadratic M N x

def fejerMeasure {d:ℕ}(a:SchwartzMap (EVec d) ℝ)(M:ℕ)(N:ℝ):Measure (EVec d):=
  volume.withDensity (fun x=>ENNReal.ofReal (fejerDensity a M N x))

theorem fejerDensity_continuous {d:ℕ}(a:SchwartzMap (EVec d) ℝ)(M:ℕ)(N:ℝ):
    Continuous (fejerDensity a M N):=by
  unfold fejerDensity gaussianRealCutoff
  exact (a.continuous.mul (Real.continuous_exp.comp (by fun_prop))).mul (fejerQuadratic_continuous M N)

theorem gaussianRealCutoff_integrable {d:ℕ}(a:SchwartzMap (EVec d) ℝ):
    Integrable (gaussianRealCutoff a):=by
  apply a.integrable.mono (by unfold gaussianRealCutoff;fun_prop)
  filter_upwards with x
  unfold gaussianRealCutoff
  rw[norm_mul,Real.norm_of_nonneg (Real.exp_nonneg _)]
  exact mul_le_of_le_one_right (norm_nonneg _) (Real.exp_le_one_iff.mpr (by nlinarith [mul_nonneg Real.pi_pos.le (sq_nonneg ‖x‖)]))

theorem fejerDensity_integrable {d:ℕ}(a:SchwartzMap (EVec d) ℝ)(M:ℕ)(N:ℝ):
    Integrable (fejerDensity a M N):=by
  apply ((gaussianRealCutoff_integrable a).norm.mul_const (M:ℝ)).mono (fejerDensity_continuous a M N).aestronglyMeasurable
  filter_upwards with x
  unfold fejerDensity
  rw[norm_mul,Real.norm_of_nonneg (fejerQuadratic_nonneg M N x),norm_mul,Real.norm_of_nonneg (show 0≤(M:ℝ) by positivity)]
  rw[norm_norm]
  exact mul_le_mul_of_nonneg_left (fejerQuadratic_bound M N x) (norm_nonneg (gaussianRealCutoff a x))

theorem fejerMeasure_finite {d:ℕ}(a:SchwartzMap (EVec d) ℝ)(M:ℕ)(N:ℝ):
    IsFiniteMeasure (fejerMeasure a M N):=by
  constructor
  rw[fejerMeasure,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
  exact (lintegral_mono (fun x=>Real.ofReal_le_eNorm (fejerDensity a M N x))).trans_lt (fejerDensity_integrable a M N).hasFiniteIntegral

theorem fejerMeasure_supported {d:ℕ}(a:SchwartzMap (EVec d) ℝ)(M:ℕ)(N:ℝ)
    (K:Set (EVec d))(hK:MeasurableSet K)(hA:∀x∉K,a x=0):
    fejerMeasure a M N Kᶜ=0:=by
  rw[fejerMeasure,withDensity_apply _ hK.compl]
  apply (lintegral_eq_zero_iff (fejerDensity_continuous a M N).measurable.ennreal_ofReal).mpr
  filter_upwards[ae_restrict_mem hK.compl] with x hx
  simp[fejerDensity,gaussianRealCutoff,hA x hx]

theorem chirpGaussian_factor {d:ℕ}(t:ℝ)(x:EVec d):
    chirpGaussian 1 t x=(Real.exp (-Real.pi*‖x‖^2):ℂ)*quadraticChirp t x:=by
  unfold chirpGaussian chirpDamp quadraticChirp
  rw[Complex.ofReal_exp,←Complex.exp_add]
  congr 1
  push_cast
  ring

end
end R545.Actual
