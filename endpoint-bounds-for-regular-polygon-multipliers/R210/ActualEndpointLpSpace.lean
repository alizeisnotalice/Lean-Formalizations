module

public import R210.ActualUpperComplete
public import R210.ActualPairExpansion
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Integrals.Log
public import R210.ActualTranslateSchwartz

/-! ## R210.ActualDualityTools -/

@[expose] public section
namespace R210.Actual
open MeasureTheory Set Filter Finset Complex Metric
open scoped ENNReal Classical Topology RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 2600000

def dualVector (p:ℝ) (z:ℂ):ℂ:=(↑(‖z‖^(p-2:ℝ)):ℂ)*z

lemma dualVector_norm {p:ℝ} (hp:1< p) (z:ℂ):‖dualVector p z‖=‖z‖^(p-1:ℝ):=by
  by_cases hz:z=0
  · simp [hz,dualVector,Real.zero_rpow (sub_ne_zero.mpr hp.ne')]
  have hzn:0<‖z‖:=norm_pos_iff.mpr hz
  unfold dualVector
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg hzn.le _)]
  calc
    _=‖z‖^(p-2:ℝ)*‖z‖^(1:ℝ):=by rw [Real.rpow_one]
    _=_:=by rw [←Real.rpow_add hzn];congr 1;ring

lemma dualVector_pair {p:ℝ} (hp:1< p) (z:ℂ):dualVector p z*star z=(↑(‖z‖^p):ℂ):=by
  by_cases hz:z=0
  · simp [hz,dualVector,Real.zero_rpow (show p≠0 by linarith)]
  have hzn:0<‖z‖:=norm_pos_iff.mpr hz
  unfold dualVector
  have H:z*star z=↑(‖z‖^2):=by rw [Complex.ofReal_pow];exact Complex.mul_conj' z
  rw [mul_assoc,H,←Complex.ofReal_mul]
  congr 1
  rw [←Real.rpow_natCast _ 2,←Real.rpow_add hzn]
  norm_num

lemma dualVector_measurable (p:ℝ):Measurable (dualVector p):=by
  unfold dualVector
  exact (Complex.continuous_ofReal.measurable.comp (continuous_norm.measurable.pow_const _)).mul measurable_id

def dualTest (p:ℝ) (y:Plane→ℂ) (n:ℕ):Plane→ℂ:=spatialTrunc (fun x=>dualVector p (y x)) n

lemma dualTest_norm {p:ℝ} (hp:1< p) (y:Plane→ℂ) (n:ℕ) (x:Plane):
    ‖dualTest p y n x‖=‖spatialTrunc y n x‖^(p-1:ℝ):=by
  unfold dualTest spatialTrunc
  by_cases h:x∈closedBall (0:Plane) (n:ℝ)
  · simp only [indicator_of_mem h];exact dualVector_norm hp _
  · simp [indicator_of_notMem h,Real.zero_rpow (sub_ne_zero.mpr hp.ne')]

lemma dualTest_pair {p:ℝ} (hp:1< p) (y:Plane→ℂ) (n:ℕ) (x:Plane):
    dualTest p y n x*star (y x)=(↑(‖spatialTrunc y n x‖^p):ℂ):=by
  unfold dualTest spatialTrunc
  by_cases h:x∈closedBall (0:Plane) (n:ℝ)
  · simp only [indicator_of_mem h];exact dualVector_pair hp _
  · simp [indicator_of_notMem h,Real.zero_rpow (show p≠0 by linarith)]

lemma bounded_spatialTrunc_mem {f:Plane→ℂ} (hf:Measurable f) {B:ℝ} (hB:∀ x,‖f x‖≤ B)
    (p:ℝ≥0∞) (n:ℕ):MemLp (spatialTrunc f n) p volume:=by
  unfold spatialTrunc
  rw [memLp_indicator_iff_restrict measurableSet_closedBall.nullMeasurableSet]
  letI:IsFiniteMeasure (volume.restrict (closedBall (0:Plane) (n:ℝ))) :=
    ⟨by simpa using (isCompact_closedBall (0:Plane) (n:ℝ)).measure_lt_top (μ:=(volume:Measure Plane))⟩
  exact MemLp.of_bound hf.aestronglyMeasurable B (Eventually.of_forall hB)

lemma dualTest_mem {p:ℝ} (hp:1< p) {y:Plane→ℂ} (hy:Measurable y) {B:ℝ} (hB:∀ x,‖y x‖≤ B)
    (q:ℝ≥0∞) (n:ℕ):MemLp (dualTest p y n) q volume:=by
  exact bounded_spatialTrunc_mem ((dualVector_measurable p).comp hy) (B:=B^(p-1:ℝ))
    (fun x=>by change ‖dualVector p (y x)‖≤_; rw [dualVector_norm hp]; exact Real.rpow_le_rpow (norm_nonneg _) (hB x) (by linarith)) q n

lemma dualTest_norm_rpow {p q:ℝ} (hpq:p.HolderConjugate q) (y:Plane→ℂ) (n:ℕ) (x:Plane):
    ‖dualTest p y n x‖^q=‖spatialTrunc y n x‖^p:=by
  rw [dualTest_norm hpq.lt,←Real.rpow_mul (norm_nonneg _),hpq.sub_one_mul_conj]

lemma spatialTrunc_p_integrable {p:ℝ} (hp:0< p) {y:Plane→ℂ} (hy:Measurable y) {B:ℝ} (hB:∀ x,‖y x‖≤ B) (n:ℕ):
    Integrable (fun x=>‖spatialTrunc y n x‖^p):=by
  have H:=bounded_spatialTrunc_mem hy hB (ENNReal.ofReal p) n
  have h':=(H.integrable_norm_rpow (ENNReal.ofReal_ne_zero_iff.mpr hp) ENNReal.ofReal_ne_top)
  simpa [ENNReal.toReal_ofReal hp.le] using h'

lemma norm_pair_bound {p q:ℝ} (hpq:p.HolderConjugate q) (f g:L2)
    (hf:MemLp f (ENNReal.ofReal p) volume) (hg:MemLp g (ENNReal.ofReal q) volume):
    ‖inner ℂ f g‖≤(eLpNorm f (ENNReal.ofReal p) volume).toReal*(eLpNorm g (ENNReal.ofReal q) volume).toReal:=by
  rw [realLpNorm_eq hpq.pos hf,realLpNorm_eq hpq.symm.pos hg,L2.inner_def]
  have H:=norm_integral_le_integral_norm (μ:=(volume:Measure Plane)) (fun x=>inner ℂ (f x) (g x))
  have H':(∫ x,‖inner ℂ (f x) (g x)‖)=∫ x,‖f x‖*‖g x‖:=by
    apply integral_congr_ae
    filter_upwards with x
    rw [RCLike.inner_apply,norm_mul]
    change ‖g x‖*‖star (f x)‖=‖f x‖*‖g x‖
    rw [norm_star,mul_comm]
  rw [H'] at H
  exact H.trans (integral_mul_norm_le_Lp_mul_Lq hpq hf hg)

lemma dual_energy_divide {p q E A:ℝ} (hpq:p.HolderConjugate q) (hE:0≤ E) (hA:0≤ A)
    (H:E≤ A*E^(1/q)):E^(1/p)≤ A:=by
  by_cases h:E=0
  · rw [h,Real.zero_rpow (one_div_pos.mpr hpq.pos).ne'];exact hA
  have hpos:0< E:=lt_of_le_of_ne hE (Ne.symm h)
  have hpow:0< E^(1/q):=Real.rpow_pos_of_pos hpos _
  apply (mul_le_mul_iff_of_pos_right hpow).mp
  rw [←Real.rpow_add hpos,one_div,one_div,hpq.inv_add_inv_eq_one,Real.rpow_one]
  simpa [one_div] using H

end
end R210.Actual

end

/-! ## R210.ActualEndpointDuality -/

@[expose] public section
namespace R210.Actual
open MeasureTheory Set Filter Finset Complex Metric
open scoped ENNReal Classical Topology RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 2700000

/-- Genuine conjugate-exponent transfer on the physical L² Fourier
multiplier, with no duality principle assumed for an unspecified space.
The finite-ball dual tests are actual measurable L²∩Lq functions. -/
theorem actual_endpoint_dual_transfer (m:Symbol) (hm:CompactFrequency m)
    (hReal:∀ ξ,star (m ξ)=m ξ) {p q K:ℝ}
    (hpq:p.HolderConjugate q) (hK:0≤ K)
    (H:EndpointBound m q (ENNReal.ofReal K)):
    EndpointBound m p (ENNReal.ofReal K):=by
  intro f hf
  let y:=pointwiseT m f
  let yN:=spatialTrunc y
  have hY:Measurable y:=(pointwiseT_continuous m hm f).measurable
  let B:=∫ ξ,‖m ξ*F f ξ‖
  have hB:∀ x,‖y x‖≤ B:=pointwiseT_bound m hm f
  have hYn:∀ n,MemLp (yN n) (ENNReal.ofReal p) volume:=fun n=>bounded_spatialTrunc_mem hY hB _ n
  have hAE:y=ᵐ[volume] T m f:=pointwiseT_ae m hm f
  have hLim:∀ᵐ x ∂(volume:Measure Plane),Tendsto (fun n=>yN n x) atTop (𝓝 (y x)):=Eventually.of_forall fun x=>
    tendsto_const_nhds.congr' (by filter_upwards [spatialTrunc_pointwise y x] with n hn;exact hn.symm)
  have hBound:∀ n,eLpNorm (yN n) (ENNReal.ofReal p) volume≤ ENNReal.ofReal K*eLpNorm f (ENNReal.ofReal p) volume:=by
    intro n
    let v:=dualTest p y n
    have hv2:MemLp v 2 volume:=dualTest_mem hpq.lt hY hB 2 n
    have hvq:MemLp v (ENNReal.ofReal q) volume:=dualTest_mem hpq.lt hY hB _ n
    let g:L2:=hv2.toLp v
    have hgq:MemLp g (ENNReal.ofReal q) volume:=hvq.ae_eq hv2.coeFn_toLp.symm
    have hTg:=H g hgq
    have hTgfinite:eLpNorm (T m g) (ENNReal.ofReal q) volume≠⊤:=ne_top_of_le_ne_top
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hgq.eLpNorm_ne_top) hTg
    have hTgq:MemLp (T m g) (ENNReal.ofReal q) volume:=by
      rw [memLp_iff_eLpNorm_of_ne_zero (ENNReal.ofReal_ne_zero_iff.mpr hpq.symm.pos)]
      exact lt_top_iff_ne_top.mpr hTgfinite
    let E:ℝ:=∫ x,‖yN n x‖^p
    have hE:0≤ E:=integral_nonneg fun x=>Real.rpow_nonneg (norm_nonneg _) _
    have HNorm:(eLpNorm g (ENNReal.ofReal q) volume).toReal=E^(1/q):=by
      rw [eLpNorm_congr_ae hv2.coeFn_toLp,realLpNorm_eq hpq.symm.pos hvq]
      unfold E v yN
      simp_rw [dualTest_norm_rpow hpq]
    have Hpair:inner ℂ (T m f) g=↑E:=by
      rw [L2.inner_def]
      have hh:(fun x=>inner ℂ (T m f x) (g x))=ᵐ[volume] fun x=>↑(‖yN n x‖^p):=by
        filter_upwards [hAE,hv2.coeFn_toLp] with x hx hx'
        rw [←hx,hx',RCLike.inner_apply]
        exact dualTest_pair hpq.lt y n x
      rw [integral_congr_ae hh]
      exact integral_ofReal (𝕜:=ℂ) (f:=fun x:Plane=>‖yN n x‖^p) (μ:=volume)
    rw [T_real_self_adjoint m hReal] at Hpair
    have HH:=norm_pair_bound hpq f (T m g) hf hTgq
    rw [Hpair,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hE] at HH
    have Hnorm:(eLpNorm (T m g) (ENNReal.ofReal q) volume).toReal≤ K*(eLpNorm g (ENNReal.ofReal q) volume).toReal:=by
      have HH:=ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hgq.eLpNorm_ne_top) hTg
      rwa [ENNReal.toReal_mul,ENNReal.toReal_ofReal hK] at HH
    rw [HNorm] at Hnorm
    let A:=K*(eLpNorm f (ENNReal.ofReal p) volume).toReal
    have hA:0≤ A:=mul_nonneg hK ENNReal.toReal_nonneg
    have Hfin:E≤ A*E^(1/q):=HH.trans ((mul_le_mul_of_nonneg_left Hnorm ENNReal.toReal_nonneg).trans_eq (by unfold A;ring))
    have Hfin':(eLpNorm (yN n) (ENNReal.ofReal p) volume).toReal≤ A:=by
      rw [realLpNorm_eq hpq.pos (hYn n)]
      exact dual_energy_divide hpq hE hA Hfin
    have Hfin'' := ENNReal.ofReal_le_ofReal Hfin'
    rw [ENNReal.ofReal_toReal (hYn n).eLpNorm_ne_top] at Hfin''
    unfold A at Hfin''
    rw [ENNReal.ofReal_mul hK,ENNReal.ofReal_toReal hf.eLpNorm_ne_top] at Hfin''
    exact Hfin''
  have Hfatou:=Lp.eLpNorm_lim_le_liminf_eLpNorm (p:=ENNReal.ofReal p) (fun n=>(hYn n).aestronglyMeasurable) y hY.aestronglyMeasurable hLim
  rw [←eLpNorm_congr_ae hAE]
  exact Hfatou.trans (liminf_le_of_frequently_le' (Eventually.of_forall hBound).frequently)

lemma polygon_symbol_real (N:ℕ) (α:ℝ) (ξ:Plane):star (polygonSymbol N α ξ)=polygonSymbol N α ξ:=by
  by_cases h:ξ∈polygon N α <;> simp [polygonSymbol,h]

theorem actual_polygon_endpoint_duality {N:ℕ} (hN:3≤ N) (α:ℝ) {K:ℝ} (hK:0≤ K):
    EndpointBound (polygonSymbol N α) 4 (ENNReal.ofReal K)↔
      EndpointBound (polygonSymbol N α) (4/3) (ENNReal.ofReal K):=by
  have hpq:(4:ℝ).HolderConjugate (4/3):=Real.holderConjugate_iff.mpr ⟨by norm_num,by norm_num⟩
  exact ⟨actual_endpoint_dual_transfer _ (polygonSymbol_compact hN α) (polygon_symbol_real N α) hpq.symm hK,
    actual_endpoint_dual_transfer _ (polygonSymbol_compact hN α) (polygon_symbol_real N α) hpq hK⟩

end
end R210.Actual

end

/-! ## R210.RadialBesselODE -/

@[expose] public section
namespace R210.Actual
open MeasureTheory Set Filter Metric Real
open scoped ENNReal Classical Topology
noncomputable section
set_option maxHeartbeats 2000000

def bk:ℝ:=2*Real.pi
lemma bk_pos:0< bk:=by unfold bk;positivity
lemma bk_one:1≤ bk:=by unfold bk;linarith [Real.pi_gt_three]

def bessel0 (s:ℝ):ℝ:=(∫θ in -Real.pi..Real.pi,Real.cos (bk*s*Real.cos θ))/bk
def bessel1 (s:ℝ):ℝ:=(∫θ in -Real.pi..Real.pi,Real.cos θ*Real.sin (bk*s*Real.cos θ))/bk
def besselCos2 (s:ℝ):ℝ:=(∫θ in -Real.pi..Real.pi,(Real.cos θ)^2*Real.cos (bk*s*Real.cos θ))/bk
def besselSin2 (s:ℝ):ℝ:=(∫θ in -Real.pi..Real.pi,(Real.sin θ)^2*Real.cos (bk*s*Real.cos θ))/bk

lemma bessel0_deriv (s:ℝ):HasDerivAt bessel0 (-bk*bessel1 s) s:=by
  have H:=intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (a:=-Real.pi) (b:=Real.pi) (μ:=volume) (x₀:=s)
    (F:=fun u θ=>Real.cos (bk*u*Real.cos θ))
    (F':=fun u θ=> -bk*(Real.cos θ*Real.sin (bk*u*Real.cos θ)))
    (bound:=fun _=>bk) (s:=Set.univ) Filter.univ_mem
    (Eventually.of_forall fun _=>(by fun_prop))
    (by apply Continuous.intervalIntegrable;fun_prop)
    (by fun_prop)
    (Eventually.of_forall fun θ _ u _=>by
      rw [Real.norm_eq_abs,abs_mul,abs_neg,abs_of_pos bk_pos,abs_mul]
      have h1:=Real.abs_cos_le_one θ
      have h2:=Real.abs_sin_le_one (bk*u*Real.cos θ)
      calc
        _≤ bk*(1*1):=mul_le_mul_of_nonneg_left (mul_le_mul h1 h2 (abs_nonneg _) zero_le_one) bk_pos.le
        _=_:=by ring)
    (by exact continuous_const.intervalIntegrable _ _)
    (Eventually.of_forall fun θ _ u _=>by
      have H:HasDerivAt (fun u:ℝ=>bk*u*Real.cos θ) (bk*Real.cos θ) u:=by
        simpa only [id_eq,mul_one] using ((hasDerivAt_id u).const_mul bk).mul_const (Real.cos θ)
      convert H.cos using 1 <;> first | rfl | ring)
  have hD:=H.2.div_const bk
  change HasDerivAt bessel0 ((∫θ in -Real.pi..Real.pi,-bk*(Real.cos θ*Real.sin (bk*s*Real.cos θ)))/bk) s at hD
  rw [intervalIntegral.integral_const_mul] at hD
  convert hD using 1
  unfold bessel1
  ring

lemma bessel1_deriv (s:ℝ):HasDerivAt bessel1 (bk*besselCos2 s) s:=by
  have H:=intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (a:=-Real.pi) (b:=Real.pi) (μ:=volume) (x₀:=s)
    (F:=fun u θ=>Real.cos θ*Real.sin (bk*u*Real.cos θ))
    (F':=fun u θ=>bk*((Real.cos θ)^2*Real.cos (bk*u*Real.cos θ)))
    (bound:=fun _=>bk) (s:=Set.univ) Filter.univ_mem
    (Eventually.of_forall fun _=>(by fun_prop))
    (by apply Continuous.intervalIntegrable;fun_prop)
    (by fun_prop)
    (Eventually.of_forall fun θ _ u _=>by
      rw [Real.norm_eq_abs,abs_mul,abs_of_pos bk_pos,abs_mul,abs_pow]
      have h1:=pow_le_pow_left₀ (abs_nonneg (Real.cos θ)) (Real.abs_cos_le_one θ) 2
      have h2:=Real.abs_cos_le_one (bk*u*Real.cos θ)
      calc
        _≤ bk*(1^2*1):=mul_le_mul_of_nonneg_left (mul_le_mul h1 h2 (abs_nonneg _) (by norm_num)) bk_pos.le
        _=_:=by ring)
    (by exact continuous_const.intervalIntegrable _ _)
    (Eventually.of_forall fun θ _ u _=>by
      have H:HasDerivAt (fun u:ℝ=>bk*u*Real.cos θ) (bk*Real.cos θ) u:=by
        simpa only [id_eq,mul_one] using ((hasDerivAt_id u).const_mul bk).mul_const (Real.cos θ)
      convert H.sin.const_mul (Real.cos θ) using 1 <;> first | rfl | ring)
  have hD:=H.2.div_const bk
  change HasDerivAt bessel1 ((∫θ in -Real.pi..Real.pi,bk*((Real.cos θ)^2*Real.cos (bk*s*Real.cos θ)))/bk) s at hD
  rw [intervalIntegral.integral_const_mul] at hD
  convert hD using 1
  unfold besselCos2
  ring

lemma bessel0_continuous:Continuous bessel0:=continuous_iff_continuousAt.mpr fun s=>(bessel0_deriv s).continuousAt
lemma bessel1_continuous:Continuous bessel1:=continuous_iff_continuousAt.mpr fun s=>(bessel1_deriv s).continuousAt
lemma bessel0_zero:bessel0 0=1:=by
  unfold bessel0 bk
  simp only [mul_zero,zero_mul,Real.cos_zero,intervalIntegral.integral_const,smul_eq_mul,mul_one]
  field_simp [Real.pi_ne_zero]
  ring

lemma besselCos2_add_sin2 (s:ℝ):besselCos2 s+besselSin2 s=bessel0 s:=by
  unfold besselCos2 besselSin2 bessel0
  rw [←add_div,←intervalIntegral.integral_add (by apply Continuous.intervalIntegrable;fun_prop) (by apply Continuous.intervalIntegrable;fun_prop)]
  congr 1
  apply intervalIntegral.integral_congr
  intro θ _
  change Real.cos θ ^ 2*Real.cos (bk*s*Real.cos θ)+Real.sin θ ^ 2*Real.cos (bk*s*Real.cos θ)=Real.cos (bk*s*Real.cos θ)
  rw [←add_mul,Real.cos_sq_add_sin_sq,one_mul]

lemma bessel1_sin2 (s:ℝ):bessel1 s=bk*s*besselSin2 s:=by
  let F:=fun θ:ℝ=>Real.sin θ*Real.sin (bk*s*Real.cos θ)
  let D:=fun θ:ℝ=>Real.cos θ*Real.sin (bk*s*Real.cos θ)-bk*s*((Real.sin θ)^2*Real.cos (bk*s*Real.cos θ))
  have hD:∀θ:ℝ,HasDerivAt F (D θ) θ:=by
    intro θ
    have H:HasDerivAt (fun θ:ℝ=>bk*s*Real.cos θ) (bk*s*(-Real.sin θ)) θ:=(Real.hasDerivAt_cos θ).const_mul (bk*s)
    convert (Real.hasDerivAt_sin θ).mul H.sin using 1 <;> simp only [D,F] <;> ring
  have H:=intervalIntegral.integral_eq_sub_of_hasDerivAt (a:= -Real.pi) (b:=Real.pi)
    (fun θ _=>hD θ) (by apply Continuous.intervalIntegrable;unfold D;fun_prop)
  have hZ:F Real.pi-F (-Real.pi)=0:=by simp [F,Real.sin_pi]
  rw [hZ] at H
  unfold D at H
  rw [intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable;fun_prop) (by apply Continuous.intervalIntegrable;fun_prop),intervalIntegral.integral_const_mul] at H
  unfold bessel1 besselSin2
  rw [mul_div]
  congr 1
  linarith

lemma bessel1_deriv_ode {s:ℝ}(hs:0< s):HasDerivAt bessel1 (bk*bessel0 s-bessel1 s/s) s:=by
  have h:=bessel1_deriv s
  convert h using 1
  have H:=besselCos2_add_sin2 s
  have H1:=bessel1_sin2 s
  rw [H1,show bk*s*besselSin2 s/s=bk*besselSin2 s by field_simp <;> ring]
  rw [←H]
  ring

end
end R210.Actual

end

/-! ## R210.RadialPolar -/

@[expose] public section
namespace R210.Actual
open MeasureTheory Set Filter Metric Real Complex
open scoped ENNReal Classical FourierTransform RealInnerProductSpace Topology
noncomputable section
set_option maxHeartbeats 2300000

def polarPlane (s θ:ℝ):Plane:=Complex.orthonormalBasisOneI.repr (Complex.polarCoord.symm (s,θ))
lemma polarPlane_coord0 (s θ:ℝ):polarPlane s θ 0=s*Real.cos θ:=by simp [polarPlane,Complex.polarCoord_symm_apply,Complex.cos_ofReal_re,Complex.sin_ofReal_re]
lemma polarPlane_coord1 (s θ:ℝ):polarPlane s θ 1=s*Real.sin θ:=by simp [polarPlane,Complex.polarCoord_symm_apply,Complex.cos_ofReal_re,Complex.sin_ofReal_re]
lemma polarPlane_norm (s θ:ℝ):‖polarPlane s θ‖=|s|:=by
  unfold polarPlane
  rw [LinearIsometryEquiv.norm_map,Complex.norm_polarCoord_symm]
lemma polarPlane_cont:Continuous (fun p:ℝ×ℝ=>polarPlane p.1 p.2):=by
  have he:(fun p:ℝ×ℝ=>polarPlane p.1 p.2)=fun p=>Complex.orthonormalBasisOneI.repr
    ((p.1:ℂ)*(Real.cos p.2+Real.sin p.2*Complex.I)):=by
    funext p
    simp [polarPlane,Complex.polarCoord_symm_apply,Complex.cos_ofReal_re,Complex.sin_ofReal_re]
  rw [he]
  fun_prop

lemma plane_integral_polar {E:Type*}[NormedAddCommGroup E][NormedSpace ℝ E]
    (f:Plane→E):
    (∫p in Ioi (0:ℝ) ×ˢ Ioo (-Real.pi) Real.pi,p.1 • f (polarPlane p.1 p.2))=∫x,f x:=by
  rw [←Complex.polarCoord_target,←(Complex.orthonormalBasisOneI.repr.measurePreserving.integral_comp
    Complex.orthonormalBasisOneI.repr.toHomeomorph.measurableEmbedding f),←Complex.integral_comp_polarCoord_symm]
  rfl

lemma plane_lintegral_polar (f:Plane→ℝ≥0∞):
    (∫⁻p in Ioi (0:ℝ) ×ˢ Ioo (-Real.pi) Real.pi,ENNReal.ofReal p.1*f (polarPlane p.1 p.2))=∫⁻x,f x:=by
  rw [←Complex.polarCoord_target,←(Complex.orthonormalBasisOneI.repr.measurePreserving.lintegral_comp_emb
    Complex.orthonormalBasisOneI.repr.toHomeomorph.measurableEmbedding f),←Complex.lintegral_comp_polarCoord_symm]
  rfl

lemma radial_lintegral (f:ℝ→ℝ≥0∞)(hf:Measurable f):
    (∫⁻x:Plane,f ‖x‖)=ENNReal.ofReal bk*(∫⁻s in Ioi (0:ℝ),ENNReal.ofReal s*f s):=by
  rw [←plane_lintegral_polar]
  have hM:MeasurableSet (Ioi (0:ℝ) ×ˢ Ioo (-Real.pi) Real.pi):=measurableSet_Ioi.prod measurableSet_Ioo
  have hEq:∀ᵐp:ℝ×ℝ∂volume,p∈Ioi (0:ℝ) ×ˢ Ioo (-Real.pi) Real.pi→
      ENNReal.ofReal p.1*f ‖polarPlane p.1 p.2‖=ENNReal.ofReal p.1*f p.1:=
    Eventually.of_forall fun p hp=>by rw [polarPlane_norm,abs_of_pos (show 0< p.1 from hp.1)]
  rw [setLIntegral_congr_fun_ae hM hEq]
  change (∫⁻p in Ioi (0:ℝ) ×ˢ Ioo (-Real.pi) Real.pi,ENNReal.ofReal p.1*f p.1 ∂((volume:Measure ℝ).prod volume))=_
  rw [←Measure.prod_restrict,lintegral_prod _ (by fun_prop)]
  simp only [lintegral_const,Measure.restrict_apply_univ,Real.volume_Ioo,sub_neg_eq_add]
  rw [show Real.pi+Real.pi=bk by unfold bk;ring]
  rw [lintegral_mul_const _ (by fun_prop),mul_comm]

lemma radial_integral (f:ℝ→ℝ):
    (∫x:Plane,f ‖x‖)=bk*(∫s in Ioi (0:ℝ),s*f s):=by
  rw [←plane_integral_polar]
  rw [setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) (fun p hp=>by
    change p.1*f ‖polarPlane p.1 p.2‖=(p.1*f p.1)*1
    rw [polarPlane_norm,abs_of_pos (show 0< p.1 from hp.1),mul_one]:
    EqOn (fun p:ℝ×ℝ=>p.1 • f ‖polarPlane p.1 p.2‖) (fun p=> (p.1*f p.1)*(1:ℝ)) _)]
  change (∫p in Ioi (0:ℝ) ×ˢ Ioo (-Real.pi) Real.pi,(p.1*f p.1)*(1:ℝ) ∂((volume:Measure ℝ).prod volume))=_
  rw [show (∫p in Ioi (0:ℝ) ×ˢ Ioo (-Real.pi) Real.pi,(p.1*f p.1)*(1:ℝ) ∂((volume:Measure ℝ).prod volume))=(∫s in Ioi (0:ℝ),s*f s)*(∫_θ in Ioo (-Real.pi) Real.pi,(1:ℝ)) from setIntegral_prod_mul (fun s:ℝ=>s*f s) (fun _:ℝ=>1) _ _]
  simp only [setIntegral_const,Measure.real_def,smul_eq_mul,mul_one,Real.volume_Ioo,sub_neg_eq_add]
  rw [show Real.pi+Real.pi=bk by unfold bk;ring,ENNReal.toReal_ofReal bk_pos.le,mul_comm]

lemma polarPlane_inner (s θ:ℝ)(x:Plane):
    inner ℝ (polarPlane s θ) x=s*‖x‖*Real.cos (θ-Complex.arg (Complex.orthonormalBasisOneI.repr.symm x)):=by
  let z:=Complex.orthonormalBasisOneI.repr.symm x
  have hZ:Complex.orthonormalBasisOneI.repr z=x:=LinearIsometryEquiv.apply_symm_apply _ _
  have hNorm:‖z‖=‖x‖:=LinearIsometryEquiv.norm_map _ _
  have hre:z.re=x 0:=by
    have H:=congrArg (fun y:Plane=>y 0) hZ
    exact H
  have him:z.im=x 1:=by
    have H:=congrArg (fun y:Plane=>y 1) hZ
    exact H
  have h0:x 0=‖x‖*Real.cos (Complex.arg z):=by rw [←hNorm,Complex.norm_mul_cos_arg,hre]
  have h1:x 1=‖x‖*Real.sin (Complex.arg z):=by rw [←hNorm,Complex.norm_mul_sin_arg,him]
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct,Fin.sum_univ_two]
  simp only [star_trivial,Real.cos_sub]
  change x 0*polarPlane s θ 0+x 1*polarPlane s θ 1=s*‖x‖*(Real.cos θ*Real.cos z.arg+Real.sin θ*Real.sin z.arg)
  rw [polarPlane_coord0,polarPlane_coord1]
  conv_lhs => rw [h0,h1]
  ring

def angularExp (s θ:ℝ):ℂ:=Complex.exp ((↑(bk*s*Real.cos θ):ℂ)*Complex.I)
lemma angularExp_periodic (s:ℝ):Function.Periodic (angularExp s) bk:=by
  intro θ
  simp [angularExp,bk,Real.cos_add_two_pi]
lemma angularExp_cont (s:ℝ):Continuous (angularExp s):=by unfold angularExp;fun_prop
lemma angular_sin_zero (s:ℝ):(∫θ in -Real.pi..Real.pi,Real.sin (bk*s*Real.cos θ))=0:=by
  let f:=fun θ:ℝ=>Real.sin (bk*s*Real.cos θ)
  have hp:Function.Periodic f bk:=by intro θ; simp [f,bk,Real.cos_add_two_pi]
  have H:=hp.intervalIntegral_add_eq (-Real.pi+Real.pi) (-Real.pi)
  have H1:(∫θ in -Real.pi..Real.pi,f (θ+Real.pi))=∫θ in -Real.pi..Real.pi,f θ:=by
    rw [intervalIntegral.integral_comp_add_right]
    rw [show -Real.pi+Real.pi+bk=Real.pi+Real.pi by unfold bk;ring,show -Real.pi+bk=Real.pi by unfold bk;ring] at H
    exact H
  have hneg:∀θ:ℝ,f (θ+Real.pi)= -f θ:=by intro θ;simp [f,Real.cos_add_pi,mul_neg]
  simp_rw [hneg,intervalIntegral.integral_neg] at H1
  change (∫θ in -Real.pi..Real.pi,f θ)=0
  linarith
lemma angular_integral (s:ℝ):
    (∫θ in -Real.pi..Real.pi,angularExp s θ)=↑(bk*bessel0 s):=by
  have hC:(∫θ in -Real.pi..Real.pi,angularExp s θ)=
      ↑(∫θ in -Real.pi..Real.pi,Real.cos (bk*s*Real.cos θ))+
      ↑(∫θ in -Real.pi..Real.pi,Real.sin (bk*s*Real.cos θ))*Complex.I:=by
    simp_rw [angularExp,Complex.exp_mul_I,←Complex.ofReal_cos,←Complex.ofReal_sin]
    rw [intervalIntegral.integral_add (by apply Continuous.intervalIntegrable;fun_prop) (by apply Continuous.intervalIntegrable;fun_prop),
      intervalIntegral.integral_mul_const,intervalIntegral.integral_ofReal,intervalIntegral.integral_ofReal]
  rw [hC,angular_sin_zero,Complex.ofReal_zero,zero_mul,add_zero]
  congr 1
  unfold bessel0
  field_simp [bk_pos.ne']
lemma bessel0_even (s:ℝ):bessel0 (-s)=bessel0 s:=by
  unfold bessel0
  simp only [mul_neg,neg_mul,Real.cos_neg]
lemma angular_shift_integral (s β:ℝ):
    (∫θ in Ioo (-Real.pi) Real.pi,angularExp s (θ-β))=↑(bk*bessel0 s):=by
  rw [←integral_Ioc_eq_integral_Ioo,←intervalIntegral.integral_of_le (by linarith [Real.pi_pos]:-Real.pi≤ Real.pi)]
  simp only [sub_eq_add_neg]
  rw [intervalIntegral.integral_comp_add_right]
  have H:=(angularExp_periodic s).intervalIntegral_add_eq (-Real.pi-β) (-Real.pi)
  have he:(-Real.pi-β)+bk=Real.pi-β:=by unfold bk;ring
  have he':-Real.pi+bk=Real.pi:=by unfold bk;ring
  rw [he,he'] at H
  simpa [sub_eq_add_neg] using H.trans (angular_integral s)

end
end R210.Actual

end

/-! ## R210.RadialFourier -/

@[expose] public section
namespace R210.Actual
open MeasureTheory Set Filter Metric Real Complex
open scoped ENNReal Classical FourierTransform RealInnerProductSpace Topology
noncomputable section
set_option maxHeartbeats 2500000

lemma radial_inverse_formula (u:ℝ→ℂ)(hu:Measurable u)(hI:Integrable (fun x:Plane=>u ‖x‖))(x:Plane):
    𝓕⁻ (fun y:Plane=>u ‖y‖) x=(bk:ℂ)*(∫s in Ioi (0:ℝ),(s:ℂ)*u s*bessel0 (s*‖x‖)):=by
  let β:=Complex.arg (Complex.orthonormalBasisOneI.repr.symm x)
  let f:=fun y:Plane=>Complex.exp ((↑(bk*inner ℝ y x):ℂ)*Complex.I)*u ‖y‖
  let g:=fun p:ℝ×ℝ=>(p.1:ℂ)*u p.1*angularExp (p.1*‖x‖) (p.2-β)
  let D:=Ioi (0:ℝ) ×ˢ Ioo (-Real.pi) Real.pi
  have hD:MeasurableSet D:=measurableSet_Ioi.prod measurableSet_Ioo
  have hg:Measurable g:=by unfold g angularExp;fun_prop
  have hEq:EqOn (fun p:ℝ×ℝ=>p.1 • f (polarPlane p.1 p.2)) g D:=by
    intro p hp
    have hP:0< p.1:=hp.1
    change p.1 • f (polarPlane p.1 p.2)=g p
    unfold f g angularExp
    rw [polarPlane_norm,abs_of_pos hP,polarPlane_inner,Complex.real_smul]
    change (↑p.1:ℂ)*(Complex.exp (↑(bk*(p.1*‖x‖*Real.cos (p.2-β)))*Complex.I)*u p.1)=_
    rw [show bk*(p.1*‖x‖*Real.cos (p.2-β))=bk*(p.1*‖x‖)*Real.cos (p.2-β) by ring]
    ring
  have hgi:IntegrableOn g D volume:=by
    refine ⟨hg.aestronglyMeasurable,?_⟩
    rw [hasFiniteIntegral_iff_norm]
    have he:∀ᵐp:ℝ×ℝ∂volume,p∈D→ENNReal.ofReal ‖g p‖=
      ENNReal.ofReal p.1*ENNReal.ofReal ‖u ‖polarPlane p.1 p.2‖‖:=Eventually.of_forall (fun p hp=>by
      have hP:0< p.1:=hp.1
      unfold g angularExp
      rw [norm_mul,norm_mul,Complex.norm_exp_ofReal_mul_I, mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hP,
        polarPlane_norm,abs_of_pos hP,ENNReal.ofReal_mul hP.le])
    rw [setLIntegral_congr_fun_ae hD he]
    unfold D
    rw [plane_lintegral_polar (fun z:Plane=>ENNReal.ofReal ‖u ‖z‖‖)]
    exact (hasFiniteIntegral_iff_norm _).mp hI.hasFiniteIntegral
  have hInv:𝓕⁻ (fun y:Plane=>u ‖y‖) x=∫y,f y:=by
    rw [Real.fourierInv_eq']
    rfl
  rw [hInv,←plane_integral_polar f]
  change (∫p in D,p.1 • f (polarPlane p.1 p.2))=_
  rw [setIntegral_congr_fun hD hEq]
  change (∫p in Ioi (0:ℝ) ×ˢ Ioo (-Real.pi) Real.pi,g p ∂((volume:Measure ℝ).prod volume))=_
  rw [setIntegral_prod g hgi]
  have he(s:ℝ):(∫θ in Ioo (-Real.pi) Real.pi,g (s,θ))=(bk:ℂ)*((s:ℂ)*u s*bessel0 (s*‖x‖)):=by
    change (∫θ in Ioo (-Real.pi) Real.pi,(s:ℂ)*u s*angularExp (s*‖x‖) (θ-β))=_
    rw [integral_const_mul,angular_shift_integral,Complex.ofReal_mul]
    ring
  simp_rw [he,integral_const_mul]

lemma radial_forward_formula (u:ℝ→ℂ)(hu:Measurable u)(hI:Integrable (fun x:Plane=>u ‖x‖))(x:Plane):
    𝓕 (fun y:Plane=>u ‖y‖) x=(bk:ℂ)*(∫s in Ioi (0:ℝ),(s:ℂ)*u s*bessel0 (s*‖x‖)):=by
  rw [←neg_neg x,←Real.fourierInv_eq_fourier_neg,radial_inverse_formula u hu hI,norm_neg]
  simp

/-- Actual finite-radius radial disc kernel from the proved angular
ODE and the Wronskian, with no abstract Hankel-operator assumption. -/
theorem radial_disk_Wronskian {r s:ℝ}(hr:0< r)(hs:0< s)(hrs:r< s):
    bk^2*(∫t in (0:ℝ)..1,bessel0 (r*t)*bessel0 (s*t)*t)=
      bk*(s*bessel1 s*bessel0 r-r*bessel1 r*bessel0 s)/(s^2-r^2):=by
  let u:=fun t:ℝ=>bessel0 (r*t)
  let v:=fun t:ℝ=>bessel0 (s*t)
  let up:=fun t:ℝ=> -bk*r*bessel1 (r*t)
  let vp:=fun t:ℝ=> -bk*s*bessel1 (s*t)
  let W:=fun t:ℝ=>t*(up t*v t-u t*vp t)
  have hD:∀t∈Ioo (0:ℝ) 1,HasDerivAt W (bk^2*(s^2-r^2)*(u t*v t*t)) t:=by
    intro t ht
    have ht0:0< t:=ht.1
    have hu:HasDerivAt u (up t) t:=by
      have H:=(bessel0_deriv (r*t)).comp t ((hasDerivAt_id t).const_mul r)
      convert H using 1 <;> simp only [u,up,Function.comp_def,id_eq,mul_one] <;> ring
    have hv:HasDerivAt v (vp t) t:=by
      have H:=(bessel0_deriv (s*t)).comp t ((hasDerivAt_id t).const_mul s)
      convert H using 1 <;> simp only [v,vp,Function.comp_def,id_eq,mul_one] <;> ring
    have hup:HasDerivAt up (-(bk*r)^2*u t-up t/t) t:=by
      have H:=((bessel1_deriv_ode (mul_pos hr ht0)).comp t ((hasDerivAt_id t).const_mul r)).const_mul (-bk*r)
      convert H using 1
      · rfl
      · unfold u up
        field_simp [hr.ne',ht0.ne'] <;> ring
    have hvp:HasDerivAt vp (-(bk*s)^2*v t-vp t/t) t:=by
      have H:=((bessel1_deriv_ode (mul_pos hs ht0)).comp t ((hasDerivAt_id t).const_mul s)).const_mul (-bk*s)
      convert H using 1
      · rfl
      · unfold v vp
        field_simp [hs.ne',ht0.ne'] <;> ring
    convert (hasDerivAt_id t).mul ((hup.mul hv).sub (hu.mul hvp)) using 1
    · rfl
    · simp only [id_eq,one_mul,Pi.sub_apply,Pi.mul_apply]
      field_simp [ht0.ne'] <;> ring
  have huC:Continuous u:=bessel0_continuous.comp (continuous_const.mul continuous_id)
  have hvC:Continuous v:=bessel0_continuous.comp (continuous_const.mul continuous_id)
  have hupC:Continuous up:=continuous_const.mul (bessel1_continuous.comp (continuous_const.mul continuous_id))
  have hvpC:Continuous vp:=continuous_const.mul (bessel1_continuous.comp (continuous_const.mul continuous_id))
  have hW:Continuous W:=continuous_id.mul ((hupC.mul hvC).sub (huC.mul hvpC))
  have hI:IntervalIntegrable (fun t=>bk^2*(s^2-r^2)*(u t*v t*t)) volume 0 1:=
    (continuous_const.mul ((huC.mul hvC).mul continuous_id)).intervalIntegrable _ _
  have H:=intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num:0≤(1:ℝ)) hW.continuousOn hD hI
  rw [intervalIntegral.integral_const_mul] at H
  have h0:W 0=0:=by simp [W]
  have h1:W 1=bk*(s*bessel1 s*bessel0 r-r*bessel1 r*bessel0 s):=by unfold W u v up vp;simp;ring
  rw [h0,h1,sub_zero] at H
  apply (eq_div_iff (by nlinarith [mul_pos (show 0< s-r by linarith) (show 0< s+r by positivity)]:s^2-r^2≠0)).mpr
  change bk^2*(∫t in (0:ℝ)..1,u t*v t*t)*(s^2-r^2)=_
  rw [mul_right_comm]
  exact H
end
end R210.Actual

end

/-! ## R210.RadialBesselEnergy -/

@[expose] public section
namespace R210.Actual
open MeasureTheory Set Filter Metric Real
open scoped ENNReal Classical Topology
noncomputable section
set_option maxHeartbeats 2000000

def by0(s:ℝ):ℝ:=Real.sqrt s*bessel0 s
def bp0(s:ℝ):ℝ:=bessel0 s/(2*Real.sqrt s)-bk*(Real.sqrt s*bessel1 s)
def bEnergy(s:ℝ):ℝ:=(bp0 s)^2+bk^2*(by0 s)^2
def bFlux(s:ℝ):ℝ:=by0 s*bp0 s

lemma by0_deriv {s:ℝ}(hs:0< s):HasDerivAt by0 (bp0 s) s:=by
  convert (Real.hasDerivAt_sqrt hs.ne').mul (bessel0_deriv s) using 1
  · rfl
  · unfold bp0
    ring

lemma bp0_deriv {s:ℝ}(hs:0< s):HasDerivAt bp0 (-(bk^2+1/(4*s^2))*by0 s) s:=by
  have hS:=Real.hasDerivAt_sqrt hs.ne'
  have hS0:Real.sqrt s≠0:=(Real.sqrt_pos.mpr hs).ne'
  have H1:HasDerivAt (fun x:ℝ=>bessel0 x/(2*Real.sqrt x))
      (((-bk*bessel1 s)*(2*Real.sqrt s)-bessel0 s*(2*(1/(2*Real.sqrt s))))/(2*Real.sqrt s)^2) s:=
    (bessel0_deriv s).div (hS.const_mul 2) (by positivity)
  have H2:HasDerivAt (fun x:ℝ=>bk*(Real.sqrt x*bessel1 x))
      (bk*((1/(2*Real.sqrt s))*bessel1 s+Real.sqrt s*(bk*bessel0 s-bessel1 s/s))) s:=
    (hS.mul (bessel1_deriv_ode hs)).const_mul bk
  convert H1.sub H2 using 1
  · rfl
  · unfold by0
    field_simp [hs.ne',hS0]
    ring_nf
    rw [show (Real.sqrt s)^4=s^2 by rw [show (4:ℕ)=2*2 by norm_num,pow_mul,Real.sq_sqrt hs.le],
      Real.sq_sqrt hs.le]
    ring

lemma bEnergy_deriv {s:ℝ}(hs:0< s):HasDerivAt bEnergy (-(by0 s*bp0 s)/(2*s^2)) s:=by
  have H:HasDerivAt (fun x=>bp0 x^2+bk^2*by0 x^2)
      (2*bp0 s*(-(bk^2+1/(4*s^2))*by0 s)+bk^2*(2*by0 s*bp0 s)) s:=by
    convert ((bp0_deriv hs).pow 2).add (((by0_deriv hs).pow 2).const_mul (bk^2)) using 1 <;> ring
  convert H using 1
  · rfl
  · field_simp [hs.ne'] <;> ring

lemma bFlux_deriv {s:ℝ}(hs:0< s):HasDerivAt bFlux ((bp0 s)^2-(bk^2+1/(4*s^2))*(by0 s)^2) s:=by
  convert (by0_deriv hs).mul (bp0_deriv hs) using 1
  · rfl
  · ring

lemma bEnergy_nonneg(s:ℝ):0≤ bEnergy s:=by unfold bEnergy;positivity
lemma bFlux_bound(s:ℝ):|bFlux s|≤ bEnergy s:=by
  unfold bEnergy bFlux
  rw [abs_mul]
  have hk:1≤ bk^2:=one_le_pow₀ bk_one
  have H:|by0 s| * |bp0 s|≤((by0 s)^2+(bp0 s)^2)/2:=by
    nlinarith [sq_nonneg (|by0 s| - |bp0 s|),sq_abs (by0 s),sq_abs (bp0 s)]
  have H1:=mul_le_mul_of_nonneg_right hk (sq_nonneg (by0 s))
  nlinarith [sq_nonneg (bp0 s),sq_nonneg (by0 s)]

lemma bEnergy_deriv_two_sided {s:ℝ}(hs:0< s):
    -(bEnergy s/s^2)≤-(by0 s*bp0 s)/(2*s^2)∧
      -(by0 s*bp0 s)/(2*s^2)≤ bEnergy s/s^2:=by
  have H:=bFlux_bound s
  have h1:=abs_le.mp H
  change -bEnergy s≤ by0 s*bp0 s ∧ by0 s*bp0 s≤ bEnergy s at h1
  constructor
  · apply (le_div_iff₀ (by positivity:0<2*s^2)).mpr
    have he:-(bEnergy s/s^2)*(2*s^2)= -2*bEnergy s:=by field_simp <;> ring
    rw [he]
    linarith [h1.2,bEnergy_nonneg s]
  · apply (div_le_iff₀ (by positivity:0<2*s^2)).mpr
    have he:bEnergy s/s^2*(2*s^2)=2*bEnergy s:=by field_simp <;> ring
    rw [he]
    linarith [h1.1,bEnergy_nonneg s]

lemma bEnergy_positive_some:∃s:ℝ,0< s∧s<1∧0< bEnergy s:=by
  have H:ContinuousAt bessel0 0:=bessel0_continuous.continuousAt
  have hT:Tendsto bessel0 (𝓝[>] (0:ℝ)) (𝓝 1):=by rw [←bessel0_zero];exact H.tendsto.mono_left nhdsWithin_le_nhds
  have hV:=hT.eventually (Ioi_mem_nhds (by norm_num:0<(1:ℝ)))
  have hU:Ioo (0:ℝ) 1∈𝓝[>] 0:=by
    rw [show Ioo (0:ℝ) 1=Iio 1∩Ioi 0 by ext x;simp [and_comm]]
    exact inter_mem (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num:0<(1:ℝ)))) self_mem_nhdsWithin
  obtain ⟨s,hS,hU⟩:=(hV.and hU).exists
  have hs:0< s:=hU.1
  have hPos:0< bessel0 s:=hS
  refine ⟨s,hs,hU.2,?_⟩
  unfold bEnergy by0
  exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos (sq_pos_of_pos bk_pos) (sq_pos_of_pos (mul_pos (Real.sqrt_pos.mpr hs) hPos)))

lemma bEnergy_uniform:
    ∃m M:ℝ,0< m∧0< M∧∀s:ℝ,1≤ s→m≤ bEnergy s∧bEnergy s≤ M:=by
  obtain ⟨s₀,hs₀,hs₀1,hE₀⟩:=bEnergy_positive_some
  let lo:=fun s:ℝ=>Real.exp (-s⁻¹)*bEnergy s
  let hi:=fun s:ℝ=>Real.exp s⁻¹*bEnergy s
  have loD:∀s:ℝ,0< s→HasDerivAt lo (Real.exp (-s⁻¹)*(bEnergy s/s^2-(by0 s*bp0 s)/(2*s^2))) s:=by
    intro s hs
    have H:HasDerivAt (fun s:ℝ=> -s⁻¹) ((s^2)⁻¹) s:=by
      have he : (fun y : ℝ => -y⁻¹) = -(fun y : ℝ => y⁻¹) := rfl
      rw [he]
      simpa only [neg_neg,one_div] using (hasDerivAt_inv hs.ne').neg
    convert H.exp.mul (bEnergy_deriv hs) using 1 <;> simp only [lo,div_eq_mul_inv] <;> ring
  have hiD:∀s:ℝ,0< s→HasDerivAt hi (Real.exp s⁻¹*(-bEnergy s/s^2-(by0 s*bp0 s)/(2*s^2))) s:=by
    intro s hs
    convert (hasDerivAt_inv hs.ne').exp.mul (bEnergy_deriv hs) using 1 <;> simp only [hi,div_eq_mul_inv] <;> ring
  have hlo:MonotoneOn lo (Ioi 0):=by
    apply monotoneOn_of_deriv_nonneg (convex_Ioi 0)
    · exact (fun s hs=>(loD s hs).continuousAt.continuousWithinAt)
    · intro s hs
      exact (loD s (interior_subset hs)).differentiableAt.differentiableWithinAt
    · intro s hs
      have hsp:0< s:=interior_subset hs
      rw [(loD s hsp).deriv]
      exact mul_nonneg (Real.exp_pos _).le (by
        have H:=(bEnergy_deriv_two_sided hsp).1
        simp only [neg_div] at H
        linarith)
  have hhi:AntitoneOn hi (Ioi 0):=by
    apply antitoneOn_of_deriv_nonpos (convex_Ioi 0)
    · exact (fun s hs=>(hiD s hs).continuousAt.continuousWithinAt)
    · intro s hs
      exact (hiD s (interior_subset hs)).differentiableAt.differentiableWithinAt
    · intro s hs
      have hsp:0< s:=interior_subset hs
      rw [(hiD s hsp).deriv]
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by
        have H:=(bEnergy_deriv_two_sided hsp).2
        simp only [neg_div] at H
        rw [neg_div]
        linarith)
  refine ⟨lo s₀,hi s₀,by unfold lo;positivity,by unfold hi;positivity,?_⟩
  intro s hs
  have hp:0< s:=lt_of_lt_of_le zero_lt_one hs
  have h1:=hlo hs₀ hp (hs₀1.le.trans hs)
  have h2:=hhi hs₀ hp (hs₀1.le.trans hs)
  have he1:Real.exp (-s⁻¹)≤1:=Real.exp_le_one_iff.mpr (neg_nonpos.mpr (inv_nonneg.mpr hp.le))
  have he2:1≤ Real.exp s⁻¹:=Real.one_le_exp_iff.mpr (inv_nonneg.mpr hp.le)
  constructor
  · apply h1.trans
    unfold lo
    simpa using mul_le_mul_of_nonneg_right he1 (bEnergy_nonneg s)
  · apply le_trans _ h2
    unfold hi
    simpa using mul_le_mul_of_nonneg_right he2 (bEnergy_nonneg s)

end
end R210.Actual

end

/-! ## R210.RadialBesselMoments -/

@[expose] public section
namespace R210.Actual
open MeasureTheory Set Filter Metric Real
open scoped ENNReal Classical Topology
noncomputable section
set_option maxHeartbeats 2500000

lemma by0_cont:ContinuousOn by0 (Ioi 0):=(Real.continuous_sqrt.mul bessel0_continuous).continuousOn
lemma bp0_cont:ContinuousOn bp0 (Ioi 0):=by
  unfold bp0
  apply ContinuousOn.sub
  · exact bessel0_continuous.continuousOn.div (by fun_prop) (fun s hs=>mul_ne_zero (by norm_num) (Real.sqrt_pos.mpr hs).ne')
  · exact continuousOn_const.mul (Real.continuous_sqrt.mul bessel1_continuous).continuousOn
lemma bFlux_cont:ContinuousOn bFlux (Ioi 0):=by unfold bFlux;exact by0_cont.mul bp0_cont
lemma pos_interval_integrable {f:ℝ→ℝ}(hf:ContinuousOn f (Ioi 0)){a b:ℝ}(ha:0< a)(hab:a≤ b):
    IntervalIntegrable f volume a b:=by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le hab]
  exact hf.mono fun _ hs=>ha.trans_le hs.1

lemma pos_cont_inv:ContinuousOn (fun s:ℝ=>s⁻¹) (Ioi 0):=continuousOn_id.inv₀ (fun s hs=>(show 0< s from hs).ne')
lemma pos_cont_inv_sq:ContinuousOn (fun s:ℝ=>1/s^2) (Ioi 0):=
  continuousOn_const.div (continuousOn_id.pow 2) (fun s hs=>pow_ne_zero _ (show 0< s from hs).ne')

lemma bEnergy_components {M:ℝ}(hM:0≤ M)(s:ℝ)(hs:bEnergy s≤ M):
    by0 s^2≤ M∧bp0 s^2≤ M∧|bFlux s|≤ M:=by
  have hk:1≤ bk^2:=one_le_pow₀ bk_one
  have H:=mul_le_mul_of_nonneg_right hk (sq_nonneg (by0 s))
  unfold bEnergy at hs
  refine ⟨by nlinarith [sq_nonneg (bp0 s)],by nlinarith [mul_nonneg (sq_nonneg bk) (sq_nonneg (by0 s))],(bFlux_bound s).trans hs⟩

lemma invsq_integral_le_one {a b:ℝ}(ha:1≤ a)(hab:a≤ b):
    (∫s in a..b,1/s^2)≤1:=by
  have ha0:0< a:=zero_lt_one.trans_le ha
  have hb0:0< b:=ha0.trans_le hab
  have hD:∀s∈uIcc a b,HasDerivAt (fun s:ℝ=> -s⁻¹) (1/s^2) s:=by
    intro s hs
    rw [uIcc_of_le hab] at hs
    have h:= (hasDerivAt_inv (ha0.trans_le hs.1).ne').neg
    have he : (fun y : ℝ => -y⁻¹) = -(fun y : ℝ => y⁻¹) := rfl
    rw [he]
    simpa only [neg_neg,one_div] using h
  have H:=intervalIntegral.integral_eq_sub_of_hasDerivAt hD (pos_interval_integrable pos_cont_inv_sq ha0 hab)
  rw [H]
  have H1:a⁻¹≤1:=(inv_le_one₀ ha0).mpr ha
  linarith [inv_nonneg.mpr hb0.le]

def bW(s:ℝ):ℝ:=(bp0 s^2-(bk^2+1/(4*s^2))*by0 s^2)/s
lemma bW_cont:ContinuousOn bW (Ioi 0):=by
  unfold bW
  refine ContinuousOn.div ?_ (continuousOn_id (s:=Ioi (0:ℝ))) (fun s hs=>(show 0< s from hs).ne')
  have C:ContinuousOn (fun s:ℝ=>bk^2+1/(4*s^2)) (Ioi 0):=continuousOn_const.add
    (continuousOn_const.div (continuousOn_const.mul (continuousOn_id.pow 2))
      (fun s hs=>mul_ne_zero (by norm_num) (pow_ne_zero _ (show 0< s from hs).ne')))
  exact (bp0_cont.pow 2).sub (C.mul (by0_cont.pow 2))

lemma bWeighted_flux_identity {a b:ℝ}(ha:1≤ a)(hab:a≤ b):
    (∫s in a..b,bW s)=bFlux b/b-bFlux a/a+∫s in a..b,bFlux s/s^2:=by
  have ha0:0< a:=zero_lt_one.trans_le ha
  have hD:∀s∈uIcc a b,HasDerivAt (fun s=>bFlux s/s) (bW s-bFlux s/s^2) s:=by
    intro s hs
    rw [uIcc_of_le hab] at hs
    have hp:=ha0.trans_le hs.1
    convert (bFlux_deriv hp).div (hasDerivAt_id s) hp.ne' using 1
    · rfl
    · unfold bW
      simp only [id_eq]
      field_simp [hp.ne'] <;> ring
  have hQ:ContinuousOn (fun s=>bFlux s/s^2) (Ioi 0):=
    bFlux_cont.div (continuousOn_id.pow 2) (fun s hs=>pow_ne_zero _ (show 0< s from hs).ne')
  have H:=intervalIntegral.integral_eq_sub_of_hasDerivAt hD (pos_interval_integrable (bW_cont.sub hQ) ha0 hab)
  rw [intervalIntegral.integral_sub (pos_interval_integrable bW_cont ha0 hab) (pos_interval_integrable hQ ha0 hab)] at H
  linarith

lemma bWeighted_flux_bound {M:ℝ}(hM:0≤ M)(hE:∀s:ℝ,1≤ s→bEnergy s≤ M)
    {a b:ℝ}(ha:1≤ a)(hab:a≤ b):
    |∫s in a..b,bW s|≤3*M:=by
  have ha0:0< a:=zero_lt_one.trans_le ha
  have hb0:0< b:=ha0.trans_le hab
  have hBounds:∀s:ℝ,1≤ s→|bFlux s|≤ M:=fun s hs=>(bFlux_bound s).trans (hE s hs)
  have hA:|bFlux a/a|≤ M:=by rw [abs_div,abs_of_pos ha0];exact (div_le_iff₀ ha0).mpr ((hBounds _ ha).trans (by nlinarith))
  have hB:|bFlux b/b|≤ M:=by rw [abs_div,abs_of_pos hb0];exact (div_le_iff₀ hb0).mpr ((hBounds _ (ha.trans hab)).trans (by nlinarith [mul_le_mul_of_nonneg_left (ha.trans hab) hM]))
  have hQ:ContinuousOn (fun s:ℝ=>bFlux s/s^2) (Ioi 0):=
    bFlux_cont.div (continuousOn_id.pow 2) (fun s hs=>pow_ne_zero _ (show 0< s from hs).ne')
  have hAbs:|∫s in a..b,bFlux s/s^2|≤ M:=by
    have hh:=intervalIntegral.norm_integral_le_integral_norm (f:=fun s:ℝ=>bFlux s/s^2) (μ:=volume) hab
    rw [Real.norm_eq_abs] at hh
    refine hh.trans ?_
    have hI:=intervalIntegral.integral_mono_on hab (pos_interval_integrable hQ.norm ha0 hab)
      (pos_interval_integrable (continuousOn_const.mul pos_cont_inv_sq) ha0 hab) (fun s hs=>by
        simp only [Real.norm_eq_abs,abs_div,abs_pow,abs_of_pos (ha0.trans_le hs.1)]
        have H:=hBounds s (ha.trans hs.1)
        simp only [Pi.mul_apply]
        rw [mul_one_div]
        exact div_le_div_of_nonneg_right H (by positivity))
    refine hI.trans ?_
    simp only [Pi.mul_apply]
    rw [intervalIntegral.integral_const_mul]
    simpa using mul_le_mul_of_nonneg_left (invsq_integral_le_one ha hab) hM
  rw [bWeighted_flux_identity ha hab]
  exact (abs_add_le _ _).trans ((add_le_add (abs_sub _ _ |>.trans (add_le_add hB hA)) hAbs).trans_eq (by ring))

lemma bWeighted_virial {m M:ℝ}(hm:0< m)(hM:0< M)(hE:∀s:ℝ,1≤ s→m≤ bEnergy s∧bEnergy s≤ M)
    {a b:ℝ}(ha:1≤ a)(hab:a≤ b):
    m*Real.log (b/a)-3*M≤(2*bk^2+1/4)*(∫s in a..b,by0 s^2/s) ∧
    m*Real.log (b/a)-3*M≤2*(∫s in a..b,bp0 s^2/s):=by
  have ha0:0< a:=zero_lt_one.trans_le ha
  have hb0:0< b:=ha0.trans_le hab
  have hy:ContinuousOn (fun s:ℝ=>by0 s^2/s) (Ioi 0):=(by0_cont.pow 2).div continuousOn_id (fun s hs=>(show 0< s from hs).ne')
  have hp:ContinuousOn (fun s:ℝ=>bp0 s^2/s) (Ioi 0):=(bp0_cont.pow 2).div continuousOn_id (fun s hs=>(show 0< s from hs).ne')
  have hmi:IntervalIntegrable (fun s:ℝ=>m*s⁻¹) volume a b:=pos_interval_integrable (continuousOn_const.mul pos_cont_inv) ha0 hab
  have hml:(∫s in a..b,m*s⁻¹)=m*Real.log (b/a):=by rw [intervalIntegral.integral_const_mul,integral_inv_of_pos ha0 hb0]
  have hWi:=pos_interval_integrable bW_cont ha0 hab
  have hyi:IntervalIntegrable (fun s:ℝ=>(2*bk^2+1/4)*(by0 s^2/s)) volume a b:=pos_interval_integrable (continuousOn_const.mul hy) ha0 hab
  have hpi:IntervalIntegrable (fun s:ℝ=>2*(bp0 s^2/s)) volume a b:=pos_interval_integrable (continuousOn_const.mul hp) ha0 hab
  have hF:=abs_le.mp (bWeighted_flux_bound hM.le (fun s hs=>(hE s hs).2) ha hab)
  have H1:=intervalIntegral.integral_mono_on hab hmi (hWi.add hyi) (fun s hs=>by
    have hS:0< s:=ha0.trans_le hs.1
    have hs1:=ha.trans hs.1
    have H:1/(4*s^2)≤1/4:=by
      apply (div_le_div_iff₀ (by positivity) (by norm_num)).mpr
      nlinarith [one_le_pow₀ (n:=2) hs1]
    have hE1:= (hE s hs1).1
    change m*s⁻¹≤ bW s+(2*bk^2+1/4)*(by0 s^2/s)
    have h1:m/s≤ bEnergy s/s:=div_le_div_of_nonneg_right hE1 hS.le
    have he:bW s+(2*bk^2+1/(4*s^2))*(by0 s^2/s)=bEnergy s/s:=by unfold bW bEnergy;ring
    change m/s≤ bW s+(2*bk^2+1/4)*(by0 s^2/s)
    rw [←he] at h1
    refine h1.trans (add_le_add_right (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) _))
  have H2:=intervalIntegral.integral_mono_on hab hmi (hpi.sub hWi) (fun s hs=>by
    have hS:0< s:=ha0.trans_le hs.1
    have h1:m/s≤ bEnergy s/s:=div_le_div_of_nonneg_right (hE s (ha.trans hs.1)).1 hS.le
    change m*s⁻¹≤2*(bp0 s^2/s)-bW s
    change m/s≤2*(bp0 s^2/s)-bW s
    refine h1.trans ?_
    rw [show 2*(bp0 s^2/s)-bW s=bEnergy s/s+(1/(4*s^2))*by0 s^2/s by unfold bW bEnergy;ring]
    exact le_add_of_nonneg_right (by positivity))
  rw [hml,intervalIntegral.integral_add hWi hyi,intervalIntegral.integral_const_mul] at H1
  rw [hml,intervalIntegral.integral_sub hpi hWi,intervalIntegral.integral_const_mul] at H2
  constructor <;> linarith [hF.1,hF.2]

end
end R210.Actual

end

/-! ## R210.RadialBesselLogBounds -/

@[expose] public section
namespace R210.Actual
open MeasureTheory Set Filter Metric Real
open scoped ENNReal Classical Topology
noncomputable section
set_option maxHeartbeats 2500000

lemma by0_sq_eq {s:ℝ}(hs:0< s):by0 s^2=s*bessel0 s^2:=by unfold by0;rw [mul_pow,Real.sq_sqrt hs.le]
lemma bp0_bessel1_identity {s:ℝ}(hs:0< s):
    bp0 s+bk*Real.sqrt s*bessel1 s=by0 s/(2*s):=by
  unfold bp0 by0
  have hS:Real.sqrt s≠0:=(Real.sqrt_pos.mpr hs).ne'
  field_simp [hs.ne',hS]
  ring_nf
  rw [Real.sq_sqrt hs.le]

lemma bessel1_scaled_sq {s:ℝ}(hs:0< s):
    bk^2*s*bessel1 s^2≤2*(bp0 s^2)+by0 s^2/(2*s^2):=by
  have H:=bp0_bessel1_identity hs
  have hE:bk*Real.sqrt s*bessel1 s=by0 s/(2*s)-bp0 s:=by linarith
  have hsq: (bk*Real.sqrt s*bessel1 s)^2≤2*(bp0 s^2)+2*(by0 s/(2*s))^2:=by rw [hE];nlinarith [sq_nonneg (by0 s/(2*s)+bp0 s)]
  rw [mul_pow,mul_pow,Real.sq_sqrt hs.le] at hsq
  have he:2*(by0 s/(2*s))^2=by0 s^2/(2*s^2):=by field_simp [hs.ne'] <;> ring
  rwa [he] at hsq

lemma bp0_weighted_sq {s:ℝ}(hs:0< s):
    bp0 s^2/s≤2*bk^2*bessel1 s^2+by0 s^2/(2*s^3):=by
  have H:=bp0_bessel1_identity hs
  have hE:bp0 s=by0 s/(2*s)-bk*Real.sqrt s*bessel1 s:=by linarith
  have hsq: bp0 s^2≤2*(bk*Real.sqrt s*bessel1 s)^2+2*(by0 s/(2*s))^2:=by
    rw [hE];nlinarith [sq_nonneg (by0 s/(2*s)+bk*Real.sqrt s*bessel1 s)]
  apply (div_le_iff₀ hs).mpr
  rw [mul_pow,mul_pow,Real.sq_sqrt hs.le] at hsq
  refine hsq.trans_eq ?_
  field_simp [hs.ne'] <;> ring

lemma bessel_bounds_from_energy {M:ℝ}(hM:0< M)(hE:∀s:ℝ,1≤ s→bEnergy s≤ M):
    ∀s:ℝ,1≤ s→bessel0 s^2≤3*M/s∧bessel1 s^2≤3*M/s:=by
  intro s hs
  have hsp:0< s:=zero_lt_one.trans_le hs
  obtain ⟨hy,hp,_⟩:=bEnergy_components hM.le s (hE s hs)
  constructor
  · apply (le_div_iff₀ hsp).mpr
    rw [mul_comm,←by0_sq_eq hsp]
    linarith
  · apply (le_div_iff₀ hsp).mpr
    have h1:=bessel1_scaled_sq hsp
    have h2:by0 s^2/(2*s^2)≤ M:=by
      apply (div_le_iff₀ (by positivity:0<2*s^2)).mpr
      have H:1≤2*s^2:=by nlinarith [one_le_pow₀ (n:=2) hs]
      exact hy.trans (by simpa using mul_le_mul_of_nonneg_left H hM.le)
    have h3:1≤ bk^2:=one_le_pow₀ bk_one
    have h4:=mul_le_mul_of_nonneg_right h3 (mul_nonneg hsp.le (sq_nonneg (bessel1 s)))
    nlinarith

/-- The actual Bessel functions have the exact decay order needed in
the radial test; logarithmic moment lower bounds are obtained without
importing an unformalized oscillatory asymptotic expansion. -/
theorem actual_bessel_log_bounds:
    ∃K c C:ℝ,0< K∧0< c∧0< C∧
      (∀s:ℝ,1≤ s→bessel0 s^2≤ K/s∧bessel1 s^2≤ K/s)∧
      ∀a b:ℝ,1≤ a→a≤ b→
        c*Real.log (b/a)-C≤(∫s in a..b,bessel1 s^2)∧
        c*Real.log (b/a)-C≤(∫s in a..b,bessel0 s^4*s):=by
  obtain ⟨m,M,hm,hM,hE⟩:=bEnergy_uniform
  have hk:=bk_pos
  let Q:=2*bk^2+1/4
  have hQ:0< Q:=by unfold Q;positivity
  let u:=m/Q
  have hu:0< u:=by unfold u;positivity
  let c:=min (m/(4*bk^2)) (u^2)
  have hc:0< c:=by unfold c;positivity
  let C:=max (M/bk^2) (6*u*M/Q)+1
  have hC:0< C:=by unfold C;positivity
  refine ⟨3*M,c,C,by positivity,hc,hC,bessel_bounds_from_energy hM (fun s hs=>(hE s hs).2),?_⟩
  intro a b ha hab
  have ha0:0< a:=zero_lt_one.trans_le ha
  have hb0:0< b:=ha0.trans_le hab
  have hLog:0≤ Real.log (b/a):=Real.log_nonneg ((one_le_div₀ ha0).mpr hab)
  have hV:=bWeighted_virial hm hM hE ha hab
  have hp:ContinuousOn (fun s:ℝ=>bp0 s^2/s) (Ioi 0):=(bp0_cont.pow 2).div continuousOn_id (fun s hs=>(show 0< s from hs).ne')
  have hy:ContinuousOn (fun s:ℝ=>by0 s^2/s) (Ioi 0):=(by0_cont.pow 2).div continuousOn_id (fun s hs=>(show 0< s from hs).ne')
  have hy4:ContinuousOn (fun s:ℝ=>by0 s^4/s) (Ioi 0):=(by0_cont.pow 4).div continuousOn_id (fun s hs=>(show 0< s from hs).ne')
  have hI1:IntervalIntegrable (fun s:ℝ=>2*bk^2*bessel1 s^2) volume a b:=
    pos_interval_integrable (continuousOn_const.mul (bessel1_continuous.pow 2).continuousOn) ha0 hab
  have hI2:IntervalIntegrable (fun s:ℝ=>(M/2)*(1/s^2)) volume a b:=
    pos_interval_integrable (continuousOn_const.mul pos_cont_inv_sq) ha0 hab
  have H1:=intervalIntegral.integral_mono_on hab (pos_interval_integrable hp ha0 hab) (hI1.add hI2) (fun s hs=>by
    have hS:0< s:=ha0.trans_le hs.1
    have hs1:=ha.trans hs.1
    change bp0 s^2/s≤2*bk^2*bessel1 s^2+(M/2)*(1/s^2)
    refine (bp0_weighted_sq hS).trans (add_le_add_right ?_ _)
    have H:by0 s^2≤ M:=(bEnergy_components hM.le s (hE s hs1).2).1
    apply (div_le_iff₀ (by positivity:0<2*s^3)).mpr
    have he:M/2*(1/s^2)*(2*s^3)=M*s:=by field_simp [hS.ne'] <;> ring
    rw [he]
    exact H.trans (by simpa using mul_le_mul_of_nonneg_left hs1 hM.le))
  rw [intervalIntegral.integral_add hI1 hI2,intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul] at H1
  have H2:=mul_le_mul_of_nonneg_left (invsq_integral_le_one ha hab) (show 0≤ M/2 by positivity)
  have hJ1:m/(4*bk^2)*Real.log (b/a)-M/bk^2≤(∫s in a..b,bessel1 s^2):=by
    have H:(m*Real.log (b/a)-4*M)/(4*bk^2)≤∫s in a..b,bessel1 s^2:=by
      apply (div_le_iff₀ (by positivity:0<4*bk^2)).mpr
      nlinarith [hV.2,H1,H2]
    convert H using 1 <;> field_simp [bk_pos.ne'] <;> ring
  have hI3:IntervalIntegrable (fun s:ℝ=>2*u*(by0 s^2/s)) volume a b:=
    pos_interval_integrable (continuousOn_const.mul hy) ha0 hab
  have hI4:IntervalIntegrable (fun s:ℝ=>u^2*s⁻¹) volume a b:=
    pos_interval_integrable (continuousOn_const.mul pos_cont_inv) ha0 hab
  have H4:=intervalIntegral.integral_mono_on hab (hI3.sub hI4) (pos_interval_integrable hy4 ha0 hab) (fun s hs=>by
    have hS:=ha0.trans_le hs.1
    change 2*u*(by0 s^2/s)-u^2*s⁻¹≤ by0 s^4/s
    apply (le_div_iff₀ hS).mpr
    field_simp [hS.ne']
    nlinarith [sq_nonneg (by0 s^2-u)])
  rw [intervalIntegral.integral_sub hI3 hI4,intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,integral_inv_of_pos ha0 hb0] at H4
  have H5:(∫s in a..b,by0 s^4/s)=(∫s in a..b,bessel0 s^4*s):=by
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le hab] at hs
    have hp:=ha0.trans_le hs.1
    change by0 s^4/s=bessel0 s^4*s
    rw [show by0 s^4=(by0 s^2)^2 by ring,by0_sq_eq hp]
    field_simp [hp.ne'] <;> ring
  rw [H5] at H4
  have HH:(m*Real.log (b/a)-3*M)/Q≤(∫s in a..b,by0 s^2/s):=by
    apply (div_le_iff₀ hQ).mpr
    simpa [Q,mul_comm] using hV.1
  have HH':=mul_le_mul_of_nonneg_left HH (show 0≤2*u by positivity)
  have hJ0:u^2*Real.log (b/a)-6*u*M/Q≤∫s in a..b,bessel0 s^4*s:=by
    have he:2*u*((m*Real.log (b/a)-3*M)/Q)-u^2*Real.log (b/a)=u^2*Real.log (b/a)-6*u*M/Q:=by
      unfold u;field_simp [hQ.ne'];ring
    rw [←he]
    linarith
  have hc1:c≤ m/(4*bk^2):=min_le_left _ _
  have hc0:c≤ u^2:=min_le_right _ _
  have hC1:M/bk^2≤ C:=(le_max_left _ _).trans (by unfold C;linarith)
  have hC0:6*u*M/Q≤ C:=(le_max_right _ _).trans (by unfold C;linarith)
  exact ⟨(sub_le_sub (mul_le_mul_of_nonneg_right hc1 hLog) hC1).trans hJ1,
    (sub_le_sub (mul_le_mul_of_nonneg_right hc0 hLog) hC0).trans hJ0⟩
end
end R210.Actual

end

/-! ## R210.RadialTestInput -/

@[expose] public section
namespace R210.Actual
open MeasureTheory Set Filter Metric Real Complex
open scoped ENNReal Classical FourierTransform RealInnerProductSpace Topology
noncomputable section
set_option maxHeartbeats 2400000

lemma bessel1_abs_le_one (s:ℝ):|bessel1 s|≤1:=by
  unfold bessel1
  rw [abs_div,abs_of_pos bk_pos]
  apply (div_le_iff₀ bk_pos).mpr
  rw [one_mul]
  have H:=intervalIntegral.norm_integral_le_integral_norm (f:=fun θ=>Real.cos θ*Real.sin (bk*s*Real.cos θ)) (μ:=volume)
    (by linarith [Real.pi_pos]:-Real.pi≤ Real.pi)
  rw [Real.norm_eq_abs] at H
  refine H.trans ?_
  have HH:=intervalIntegral.integral_mono_on (by linarith [Real.pi_pos]:-Real.pi≤ Real.pi)
    (by apply Continuous.intervalIntegrable;fun_prop:IntervalIntegrable (fun θ=>‖Real.cos θ*Real.sin (bk*s*Real.cos θ)‖) volume (-Real.pi) Real.pi)
    (continuous_const.intervalIntegrable _ _) (fun θ _=>by
      rw [Real.norm_eq_abs,abs_mul]
      exact (mul_le_mul (Real.abs_cos_le_one θ) (Real.abs_sin_le_one _) (abs_nonneg _) zero_le_one).trans_eq (one_mul _))
  refine HH.trans_eq ?_
  simp [intervalIntegral.integral_const,bk]
  ring

def radialProfile (L:ℝ):ℝ→ℂ:=(Ioc (Real.sqrt L) L).indicator fun s=>↑(bessel1 s)
def radialInput (L:ℝ)(x:Plane):ℂ:=radialProfile L ‖x‖
def radialHat (L t:ℝ):ℝ:=bk*(∫s in Real.sqrt L..L,s*bessel1 s*bessel0 (s*t))

lemma radialProfile_measurable(L:ℝ):Measurable (radialProfile L):=
  (Complex.continuous_ofReal.comp bessel1_continuous).measurable.indicator measurableSet_Ioc
lemma radialInput_measurable(L:ℝ):Measurable (radialInput L):=(radialProfile_measurable L).comp continuous_norm.measurable
lemma radialInput_memLp (L:ℝ)(p:ℝ≥0∞):MemLp (radialInput L) p volume:=by
  let S:Set Plane:={x|Real.sqrt L<‖x‖∧‖x‖≤ L}
  have hS:MeasurableSet S:=(measurableSet_lt measurable_const continuous_norm.measurable).inter
    (measurableSet_le continuous_norm.measurable measurable_const)
  have hSub:S⊆closedBall (0:Plane) L:=fun x hx=>by simpa using hx.2
  haveI:IsFiniteMeasure (volume.restrict S):=⟨by rw [Measure.restrict_apply_univ];exact (measure_mono hSub).trans_lt measure_closedBall_lt_top⟩
  let g:=fun x:Plane=>(bessel1 ‖x‖:ℂ)
  have hG:Measurable g:=(Complex.continuous_ofReal.comp (bessel1_continuous.comp continuous_norm)).measurable
  have hG1:∀x:Plane,‖g x‖≤1:=fun x=>by simpa [g,Complex.norm_real,Real.norm_eq_abs] using bessel1_abs_le_one ‖x‖
  have HM:MemLp g p (volume.restrict S):=MemLp.of_bound hG.aestronglyMeasurable 1 (Eventually.of_forall hG1)
  have he:radialInput L=S.indicator g:=by
    funext x
    by_cases h:x∈S
    · simp [radialInput,radialProfile,S,g,h,show ‖x‖∈Ioc (Real.sqrt L) L from h]
    · rw [indicator_of_notMem h]
      change radialProfile L ‖x‖=0
      unfold radialProfile
      rw [indicator_of_notMem (show ‖x‖∉Ioc (Real.sqrt L) L from h)]
  rw [he,memLp_indicator_iff_restrict hS.nullMeasurableSet]
  exact HM
lemma radialInput_integrable (L:ℝ):Integrable (radialInput L) volume:=memLp_one_iff_integrable.mp (radialInput_memLp L 1)
lemma radialInput_fourier (L:ℝ)(hL:1≤ L)(x:Plane):
    𝓕 (radialInput L) x=↑(radialHat L ‖x‖):=by
  have hL0:0< L:=zero_lt_one.trans_le hL
  have hs:0< Real.sqrt L:=Real.sqrt_pos.mpr hL0
  have hSL:Real.sqrt L≤ L:=Real.sqrt_le_iff.mpr ⟨hL0.le,by nlinarith⟩
  rw [show radialInput L=fun x:Plane=>radialProfile L ‖x‖ from rfl,
    radial_forward_formula (radialProfile L) (radialProfile_measurable L) (radialInput_integrable L) x]
  have hI:EqOn (fun s:ℝ=>(s:ℂ)*radialProfile L s*bessel0 (s*‖x‖))
      ((Ioc (Real.sqrt L) L).indicator fun s:ℝ=>(s:ℂ)*bessel1 s*bessel0 (s*‖x‖)) (Ioi 0):=by
    intro s hs
    by_cases h:s∈Ioc (Real.sqrt L) L <;> simp [radialProfile,h]
  rw [setIntegral_congr_fun measurableSet_Ioi hI,integral_indicator measurableSet_Ioc,Measure.restrict_restrict measurableSet_Ioc,
    inter_eq_left.mpr (show Ioc (Real.sqrt L) L⊆Ioi 0 from fun s h=>hs.trans h.1),←intervalIntegral.integral_of_le hSL]
  unfold radialHat
  push_cast
  congr 1
  have he:(fun s:ℝ=>(s:ℂ)*bessel1 s*bessel0 (s*‖x‖))=fun s=>((s*bessel1 s*bessel0 (s*‖x‖):ℝ):ℂ):=by funext s;push_cast;rfl
  rw [he,intervalIntegral.integral_ofReal]

lemma radialHat_even (L t:ℝ):radialHat L (-t)=radialHat L t:=by simp [radialHat,mul_neg,bessel0_even]

def radialAxis(t:ℝ):Plane:=!₂[t,0]
lemma radialAxis_norm(t:ℝ):‖radialAxis t‖=|t|:=by
  have H:‖radialAxis t‖^2=t^2:=by rw [PiLp.norm_sq_eq_of_L2,Fin.sum_univ_two];simp [radialAxis,Real.norm_eq_abs,sq_abs]
  have he:‖radialAxis t‖^2=|t|^2:=H.trans (sq_abs t).symm
  exact (sq_eq_sq_iff_eq_or_eq_neg.mp he).elim id (fun h=>by linarith [norm_nonneg (radialAxis t),abs_nonneg t])
lemma radialAxis_cont:Continuous radialAxis:=by
  have he:radialAxis=fun t=>polarPlane t 0:=by
    funext t
    apply PiLp.ext;intro i;fin_cases i
    · simp [radialAxis,polarPlane_coord0]
    · simp [radialAxis,polarPlane_coord1]
  rw [he]
  have H:Continuous (fun t:ℝ=>(t,(0:ℝ))):=continuous_id.prodMk continuous_const
  change Continuous ((fun p:ℝ×ℝ=>polarPlane p.1 p.2) ∘ (fun t:ℝ=>(t,(0:ℝ))))
  exact Continuous.comp polarPlane_cont H
lemma radialHat_continuous (L:ℝ)(hL:1≤ L):Continuous (radialHat L):=by
  have hF:Continuous (𝓕 (radialInput L)):=VectorFourier.fourierIntegral_continuous (L:=innerₗ Plane)
    Real.continuous_fourierChar continuous_inner (radialInput_integrable L)
  have he:radialHat L=fun t=>(𝓕 (radialInput L) (radialAxis t)).re:=by
    funext t
    rw [radialInput_fourier L hL,Complex.ofReal_re,radialAxis_norm]
    rcases le_or_gt 0 t with ht|ht
    · rw [abs_of_nonneg ht]
    · rw [abs_of_neg ht,radialHat_even]
  rw [he]
  exact Complex.continuous_re.comp (hF.comp radialAxis_cont)

lemma radial_input_moment (L:ℝ)(hL:1≤ L)(k:ℕ)(hk:0< k):
    (∫x:Plane,‖radialInput L x‖^k)=bk*(∫s in Real.sqrt L..L,s* |bessel1 s|^k):=by
  have hL0:0< L:=zero_lt_one.trans_le hL
  have hs:0< Real.sqrt L:=Real.sqrt_pos.mpr hL0
  have hSL:Real.sqrt L≤ L:=Real.sqrt_le_iff.mpr ⟨hL0.le,by nlinarith⟩
  change (∫x:Plane,‖radialProfile L ‖x‖‖^k)=_
  rw [radial_integral (fun s=>‖radialProfile L s‖^k)]
  congr 1
  have hEq:EqOn (fun s:ℝ=>s*‖radialProfile L s‖^k)
      ((Ioc (Real.sqrt L) L).indicator fun s=>s* |bessel1 s|^k) (Ioi 0):=by
    intro s hs'
    by_cases h:s∈Ioc (Real.sqrt L) L <;> simp [radialProfile,h,Complex.norm_real,Real.norm_eq_abs,hk.ne']
  rw [setIntegral_congr_fun measurableSet_Ioi hEq,integral_indicator measurableSet_Ioc,Measure.restrict_restrict measurableSet_Ioc,
    inter_eq_left.mpr (show Ioc (Real.sqrt L) L⊆Ioi 0 from fun s h=>hs.trans h.1),←intervalIntegral.integral_of_le hSL]

end
end R210.Actual

end

/-! ## R210.RadialDiskKernel -/

@[expose] public section
namespace R210.Actual
open MeasureTheory Set Filter Metric Real Complex
open scoped ENNReal Classical FourierTransform RealInnerProductSpace Topology
noncomputable section
set_option maxHeartbeats 2500000

def radialDiskProfile(L:ℝ):ℝ→ℂ:=(Iic 1).indicator fun t=>↑(radialHat L t)
def radialDiskValue(L r:ℝ):ℝ:=bk*(∫t in (0:ℝ)..1,t*radialHat L t*bessel0 (t*r))
lemma radialDiskProfile_measurable {L:ℝ}(hL:1≤ L):Measurable (radialDiskProfile L):=
  (Complex.continuous_ofReal.comp (radialHat_continuous L hL)).measurable.indicator measurableSet_Iic
lemma diskSymbol_compact:CompactFrequency diskSymbol:=⟨1,fun x hx=>by
  change (closedBall (0:Plane) 1).indicator (fun _=>(1:ℂ)) x=0
  rw [indicator_of_notMem hx]⟩

lemma actual_radial_disk_value (L:ℝ)(hL:1≤ L)(x:Plane):
    pointwiseT diskSymbol ((radialInput_memLp L 2).toLp (radialInput L)) x=↑(radialDiskValue L ‖x‖):=by
  let f:=radialInput L
  let hf2:=radialInput_memLp L 2
  have hF:=R248.Actual.actualFourier_forward_ae (radialInput_integrable L) hf2
  have hEq: (fun ξ:Plane=>diskSymbol ξ*F (hf2.toLp f) ξ)=ᵐ[volume] fun ξ:Plane=>radialDiskProfile L ‖ξ‖:=by
    filter_upwards [hF] with ξ hx
    rw [←hx,radialInput_fourier L hL]
    by_cases h:‖ξ‖≤1
    · have hB:ξ∈closedBall (0:Plane) 1:=by simpa using h
      simp [diskSymbol,radialDiskProfile,hB,h]
    · have hB:ξ∉closedBall (0:Plane) 1:=by simpa using h
      simp [diskSymbol,radialDiskProfile,hB,h]
  have hI:Integrable (fun ξ:Plane=>radialDiskProfile L ‖ξ‖):=
    (compact_frequency_integrable diskSymbol diskSymbol_compact (hf2.toLp f)).congr hEq
  unfold pointwiseT
  have he:𝓕⁻ (fun ξ=>diskSymbol ξ*F (hf2.toLp f) ξ) x=𝓕⁻ (fun ξ:Plane=>radialDiskProfile L ‖ξ‖) x:=by
    rw [Real.fourierInv_eq',Real.fourierInv_eq']
    exact integral_congr_ae (hEq.mono fun ξ h=>congrArg (fun z:ℂ=>Complex.exp (↑(2*Real.pi*inner ℝ ξ x)*Complex.I) • z) h)
  change 𝓕⁻ (fun ξ=>diskSymbol ξ*F (hf2.toLp f) ξ) x=_
  rw [he,radial_inverse_formula _ (radialDiskProfile_measurable hL) hI]
  have hD:EqOn (fun s:ℝ=>(s:ℂ)*radialDiskProfile L s*bessel0 (s*‖x‖))
      ((Iic 1).indicator fun s:ℝ=>(s:ℂ)*radialHat L s*bessel0 (s*‖x‖)) (Ioi 0):=by
    intro s hs
    by_cases H:s∈Iic (1:ℝ) <;> simp [radialDiskProfile,H]
  rw [setIntegral_congr_fun measurableSet_Ioi hD,integral_indicator measurableSet_Iic,
    Measure.restrict_restrict measurableSet_Iic,show Iic (1:ℝ)∩Ioi 0=Ioc 0 1 by ext y;simp [and_comm],
    ←intervalIntegral.integral_of_le (by norm_num:0≤(1:ℝ))]
  unfold radialDiskValue
  push_cast
  congr 1
  have HH:(fun s:ℝ=>(s:ℂ)*radialHat L s*bessel0 (s*‖x‖))=
      fun s=>((s*radialHat L s*bessel0 (s*‖x‖):ℝ):ℂ):=by funext s;push_cast;rfl
  rw [HH,intervalIntegral.integral_ofReal]

lemma radialDiskValue_fubini {L:ℝ}(hL:1≤ L)(r:ℝ):
    radialDiskValue L r=∫s in Real.sqrt L..L,s*bessel1 s*
      (bk^2*(∫t in (0:ℝ)..1,bessel0 (r*t)*bessel0 (s*t)*t)):=by
  have ha:Real.sqrt L≤ L:=Real.sqrt_le_iff.mpr ⟨(zero_le_one.trans hL),by nlinarith⟩
  let g:ℝ×ℝ→ℝ:=fun p=> bk^2*p.1*bessel1 p.1*bessel0 (p.1*p.2)*p.2*bessel0 (p.2*r)
  have hg:Continuous g:=by
    unfold g
    have H1:Continuous (fun p:ℝ×ℝ=>bessel1 p.1):=bessel1_continuous.comp continuous_fst
    have H2:Continuous (fun p:ℝ×ℝ=>bessel0 (p.1*p.2)):=bessel0_continuous.comp (continuous_fst.mul continuous_snd)
    have H3:Continuous (fun p:ℝ×ℝ=>bessel0 (p.2*r)):=bessel0_continuous.comp (continuous_snd.mul continuous_const)
    fun_prop
  have hInt:IntegrableOn g (Ioc (Real.sqrt L) L ×ˢ Ioc (0:ℝ) 1) ((volume:Measure ℝ).prod volume):=
    (hg.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  have hs1:(∫s in Real.sqrt L..L,∫t in (0:ℝ)..1,g (s,t))=
      ∫p in Ioc (Real.sqrt L) L ×ˢ Ioc (0:ℝ) 1,g p ∂((volume:Measure ℝ).prod volume):=by
    rw [intervalIntegral.integral_of_le ha]
    simp_rw [intervalIntegral.integral_of_le (by norm_num:0≤(1:ℝ))]
    exact (setIntegral_prod g hInt).symm
  have hs2:(∫t in (0:ℝ)..1,∫s in Real.sqrt L..L,g (s,t))=
      ∫p in Ioc (Real.sqrt L) L ×ˢ Ioc (0:ℝ) 1,g p ∂((volume:Measure ℝ).prod volume):=by
    rw [intervalIntegral.integral_of_le (by norm_num:0≤(1:ℝ))]
    simp_rw [intervalIntegral.integral_of_le ha]
    rw [←setIntegral_prod_swap]
    have hI:IntegrableOn (fun p:ℝ×ℝ=>g p.swap) (Ioc (0:ℝ) 1 ×ˢ Ioc (Real.sqrt L) L) ((volume:Measure ℝ).prod volume):=by
      simp only [IntegrableOn,←Measure.prod_restrict] at hInt ⊢
      exact hInt.swap
    exact (setIntegral_prod _ hI).symm
  have he1:(∫s in Real.sqrt L..L,∫t in (0:ℝ)..1,g (s,t))=
      ∫s in Real.sqrt L..L,s*bessel1 s*(bk^2*(∫t in (0:ℝ)..1,bessel0 (r*t)*bessel0 (s*t)*t)):=by
    apply intervalIntegral.integral_congr
    intro s _
    have he:(fun t:ℝ=>g (s,t))=fun t=> (s*bessel1 s*bk^2)*(bessel0 (r*t)*bessel0 (s*t)*t):=by
      funext t
      unfold g
      simp only [show t*r=r*t by ring]
      ring
    change (∫t in (0:ℝ)..1,g (s,t))=s*bessel1 s*(bk^2*(∫t in (0:ℝ)..1,bessel0 (r*t)*bessel0 (s*t)*t))
    rw [he,intervalIntegral.integral_const_mul]
    ring
  have he2:(∫t in (0:ℝ)..1,∫s in Real.sqrt L..L,g (s,t))=radialDiskValue L r:=by
    unfold radialDiskValue radialHat
    rw [←intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t _
    have he:(fun s:ℝ=>g (s,t))=fun s=> (bk^2*t*bessel0 (t*r))*(s*bessel1 s*bessel0 (s*t)):=by
      funext s;unfold g;ring
    change (∫s in Real.sqrt L..L,g (s,t))=bk*(t*(bk*(∫s in Real.sqrt L..L,s*bessel1 s*bessel0 (s*t)))*bessel0 (t*r))
    rw [he,intervalIntegral.integral_const_mul]
    ring
  rw [←he1,←he2,hs1,hs2]

def radialMainIntegral (L r:ℝ):ℝ:=∫s in Real.sqrt L..L,s^2*bessel1 s^2/(s^2-r^2)
def radialErrorIntegral (L r:ℝ):ℝ:=∫s in Real.sqrt L..L,s*bessel0 s*bessel1 s/(s^2-r^2)

lemma radial_den_pos {L r s:ℝ}(hr:0< r)(hrs:r< Real.sqrt L)(hs:Real.sqrt L≤ s):0< s^2-r^2:=by nlinarith [mul_pos (show 0< s-r by linarith) (show 0< s+r by linarith)]

lemma radial_main_error_integrable {L r:ℝ}(hL:1≤ L)(hr:0< r)(hrs:r< Real.sqrt L):
    IntervalIntegrable (fun s=>s^2*bessel1 s^2/(s^2-r^2)) volume (Real.sqrt L) L ∧
    IntervalIntegrable (fun s=>s*bessel0 s*bessel1 s/(s^2-r^2)) volume (Real.sqrt L) L:=by
  have hSL:Real.sqrt L≤ L:=Real.sqrt_le_iff.mpr ⟨zero_le_one.trans hL,by nlinarith⟩
  have hD:∀s∈Icc (Real.sqrt L) L,s^2-r^2≠0:=fun s hs=>(radial_den_pos hr hrs hs.1).ne'
  constructor <;> (apply ContinuousOn.intervalIntegrable;rw [uIcc_of_le hSL];refine ContinuousOn.div ?_ (by fun_prop) hD)
  · exact ((continuous_id.pow 2).mul (bessel1_continuous.pow 2)).continuousOn
  · exact ((continuous_id.mul bessel0_continuous).mul bessel1_continuous).continuousOn

theorem radial_disk_two_terms {L r:ℝ}(hL:1≤ L)(hr:0< r)(hrs:r< Real.sqrt L):
    radialDiskValue L r=bk*bessel0 r*radialMainIntegral L r-bk*r*bessel1 r*radialErrorIntegral L r:=by
  have hSL:Real.sqrt L≤ L:=Real.sqrt_le_iff.mpr ⟨zero_le_one.trans hL,by nlinarith⟩
  obtain ⟨hI,hJ⟩:=radial_main_error_integrable hL hr hrs
  rw [radialDiskValue_fubini hL]
  unfold radialMainIntegral radialErrorIntegral
  rw [←intervalIntegral.integral_const_mul,←intervalIntegral.integral_const_mul,←intervalIntegral.integral_sub (hI.const_mul _) (hJ.const_mul _)]
  apply intervalIntegral.integral_congr
  intro s hs
  rw [uIcc_of_le hSL] at hs
  have hs0:0< s:=hr.trans (hrs.trans_le hs.1)
  have hLr:r< s:=hrs.trans_le hs.1
  change s*bessel1 s*(bk^2*(∫t in (0:ℝ)..1,bessel0 (r*t)*bessel0 (s*t)*t))=bk*bessel0 r*(s^2*bessel1 s^2/(s^2-r^2))-bk*r*bessel1 r*(s*bessel0 s*bessel1 s/(s^2-r^2))
  rw [radial_disk_Wronskian hr hs0 hLr]
  field_simp [(radial_den_pos hr hrs hs.1).ne'] <;> ring
end
end R210.Actual

end

/-! ## R210.RadialLowerEstimates -/

@[expose] public section
namespace R210.Actual
open MeasureTheory Set Filter Metric Real Complex
open scoped ENNReal Classical FourierTransform RealInnerProductSpace Topology
noncomputable section
set_option maxHeartbeats 2500000

def fourthRoot(L:ℝ):ℝ:=Real.sqrt (Real.sqrt L)
lemma fourthRoot_sq {L:ℝ}(hL:0≤ L):fourthRoot L^2=Real.sqrt L:=Real.sq_sqrt (Real.sqrt_nonneg L)
lemma fourthRoot_four {L:ℝ}(hL:0≤ L):fourthRoot L^4=L:=by
  rw [show (4:ℕ)=2*2 by norm_num,pow_mul,fourthRoot_sq hL,Real.sq_sqrt hL]
lemma fourthRoot_pos {L:ℝ}(hL:0< L):0< fourthRoot L:=Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hL)
lemma fourthRoot_ge_two {L:ℝ}(hL:16≤ L):2≤ fourthRoot L:=by
  have h4:=fourthRoot_four (by linarith:0≤ L)
  by_contra! h
  have H:=pow_lt_pow_left₀ h (Real.sqrt_nonneg _) (by norm_num:4≠0)
  norm_num at H
  linarith
lemma fourthRoot_log {L:ℝ}(hL:0< L):Real.log (fourthRoot L)=Real.log L/4:=by
  have h:=Real.log_pow (fourthRoot L) 4
  rw [fourthRoot_four hL.le] at h
  norm_num at h
  linarith

lemma radial_input_bounds {K:ℝ}(hK:0< K)
    (hB:∀s:ℝ,1≤ s→bessel1 s^2≤ K/s) {L:ℝ}(hL:1≤ L):
    (∫x:Plane,‖radialInput L x‖)≤ bk*Real.sqrt K*L*Real.sqrt L∧
    (∫x:Plane,‖radialInput L x‖^4)≤ bk*K^2*Real.log L:=by
  have hbkp:=bk_pos
  have hL0:0< L:=zero_lt_one.trans_le hL
  have hSL:Real.sqrt L≤ L:=Real.sqrt_le_iff.mpr ⟨hL0.le,by nlinarith⟩
  have hs1:1≤ Real.sqrt L:=Real.one_le_sqrt.mpr hL
  have hs0:0< Real.sqrt L:=Real.sqrt_pos.mpr hL0
  have hLog:Real.log (L/Real.sqrt L)=Real.log L/2:=by rw [Real.log_div hL0.ne' hs0.ne',Real.log_sqrt hL0.le];ring
  have hI1:IntervalIntegrable (fun s:ℝ=>s* |bessel1 s|) volume (Real.sqrt L) L:=
    (continuous_id.mul bessel1_continuous.abs).intervalIntegrable _ _
  have hI4:IntervalIntegrable (fun s:ℝ=>s* |bessel1 s|^4) volume (Real.sqrt L) L:=
    (continuous_id.mul (bessel1_continuous.abs.pow 4)).intervalIntegrable _ _
  have HH1:=intervalIntegral.integral_mono_on hSL hI1 (continuous_const.intervalIntegrable _ _) (fun s hs=>by
    have hS:0< s:=hs0.trans_le hs.1
    have H:=hB s (hs1.trans hs.1)
    have H1:s*bessel1 s^2≤ K:=by simpa [mul_comm] using (le_div_iff₀ hS).mp H
    have H2:(s* |bessel1 s|)^2≤ K*L:=by
      rw [mul_pow,sq_abs,pow_two]
      nlinarith [mul_le_mul_of_nonneg_left H1 hS.le,mul_le_mul_of_nonneg_left hs.2 hK.le]
    have HH:s* |bessel1 s|≤ Real.sqrt (K*L):=(Real.le_sqrt (by positivity) (by positivity)).2 H2
    rw [Real.sqrt_mul hK.le] at HH
    exact HH)
  have HH4:=intervalIntegral.integral_mono_on hSL hI4
    (pos_interval_integrable (continuousOn_const.mul pos_cont_inv) hs0 hSL) (fun s hs=>by
      have hS:0< s:=hs0.trans_le hs.1
      have H:=hB s (hs1.trans hs.1)
      have H1:=pow_le_pow_left₀ (sq_nonneg (bessel1 s)) H 2
      rw [div_pow,show (bessel1 s^2)^2=|bessel1 s|^4 by rw [show (4:ℕ)=2*2 by norm_num,pow_mul,sq_abs]] at H1
      change s* |bessel1 s|^4≤ K^2*s⁻¹
      rw [←div_eq_mul_inv]
      apply (le_div_iff₀ hS).mpr
      nlinarith [(le_div_iff₀ (pow_pos hS 2)).mp H1])
  rw [intervalIntegral.integral_const,smul_eq_mul] at HH1
  simp only [Pi.mul_apply] at HH4
  rw [intervalIntegral.integral_const_mul,integral_inv_of_pos hs0 hL0,hLog] at HH4
  constructor
  · have Hm:=radial_input_moment L hL 1 (by norm_num)
    simp only [pow_one] at Hm
    rw [Hm]
    calc
      _≤ bk*((L-Real.sqrt L)*(Real.sqrt K*Real.sqrt L)):=mul_le_mul_of_nonneg_left HH1 bk_pos.le
      _≤ bk*(L*(Real.sqrt K*Real.sqrt L)):=mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith [Real.sqrt_nonneg L]) (by positivity)) bk_pos.le
      _=_:=by ring
  · rw [radial_input_moment L hL 4 (by norm_num)]
    exact (mul_le_mul_of_nonneg_left HH4 bk_pos.le).trans (by
      have H:=Real.log_nonneg hL
      nlinarith [mul_nonneg (show 0≤ bk*K^2 by positivity) H])

lemma radial_main_lower {c C:ℝ}(hMoment:∀a b:ℝ,1≤ a→a≤ b→c*Real.log (b/a)-C≤∫s in a..b,bessel1 s^2)
    {L r:ℝ}(hL:1≤ L)(hr:0< r)(hrs:r< Real.sqrt L):
    c*Real.log L/2-C≤ radialMainIntegral L r:=by
  have hL0:0< L:=zero_lt_one.trans_le hL
  have hSL:Real.sqrt L≤ L:=Real.sqrt_le_iff.mpr ⟨hL0.le,by nlinarith⟩
  have hs1:1≤ Real.sqrt L:=Real.one_le_sqrt.mpr hL
  have hs0:0< Real.sqrt L:=Real.sqrt_pos.mpr hL0
  have hLog:Real.log (L/Real.sqrt L)=Real.log L/2:=by rw [Real.log_div hL0.ne' hs0.ne',Real.log_sqrt hL0.le];ring
  have H:=hMoment (Real.sqrt L) L hs1 hSL
  rw [hLog] at H
  unfold radialMainIntegral
  have HH:c*Real.log L/2-C≤∫s in Real.sqrt L..L,bessel1 s^2:=by convert H using 1 <;> ring
  refine HH.trans ?_
  exact intervalIntegral.integral_mono_on hSL ((bessel1_continuous.pow 2).intervalIntegrable _ _)
    (radial_main_error_integrable hL hr hrs).1 (fun s hs=>by
      have hDen:=radial_den_pos hr hrs hs.1
      apply (le_div_iff₀ hDen).mpr
      nlinarith [mul_nonneg (sq_nonneg r) (sq_nonneg (bessel1 s))])

lemma invsq_integral_exact {a b:ℝ}(ha:0< a)(hab:a≤ b):
    (∫s in a..b,1/s^2)=a⁻¹-b⁻¹:=by
  have hD:∀s∈uIcc a b,HasDerivAt (fun s:ℝ=> -s⁻¹) (1/s^2) s:=by
    intro s hs
    rw [uIcc_of_le hab] at hs
    have he : (fun y : ℝ => -y⁻¹) = -(fun y : ℝ => y⁻¹) := rfl
    rw [he]
    simpa only [neg_neg,one_div] using (hasDerivAt_inv (ha.trans_le hs.1).ne').neg
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hD (pos_interval_integrable pos_cont_inv_sq ha hab)]
  ring

lemma radial_error_upper {K:ℝ}(hK:0< K)
    (hB:∀s:ℝ,1≤ s→bessel0 s^2≤ K/s∧bessel1 s^2≤ K/s)
    {L r:ℝ}(hL:16≤ L)(hr:0< r)(hrT:r≤ fourthRoot L):
    |radialErrorIntegral L r|≤2*K/Real.sqrt L:=by
  have hL1:1≤ L:=by linarith
  have hL0:0< L:=by linarith
  have hT2:=fourthRoot_sq hL0.le
  have hT:=fourthRoot_ge_two hL
  have hs0:0< Real.sqrt L:=Real.sqrt_pos.mpr hL0
  have hs1:1≤ Real.sqrt L:=Real.one_le_sqrt.mpr hL1
  have hSL:Real.sqrt L≤ L:=Real.sqrt_le_iff.mpr ⟨hL0.le,by nlinarith⟩
  have hrs:r< Real.sqrt L:=by nlinarith [hT2]
  have hInt:IntervalIntegrable (fun s=>s*bessel0 s*bessel1 s/(s^2-r^2)) volume (Real.sqrt L) L:=
    (radial_main_error_integrable hL1 hr hrs).2
  have HH:=intervalIntegral.norm_integral_le_integral_norm (f:=fun s=>s*bessel0 s*bessel1 s/(s^2-r^2)) (μ:=volume) hSL
  rw [Real.norm_eq_abs] at HH
  unfold radialErrorIntegral
  refine HH.trans ?_
  have H:=intervalIntegral.integral_mono_on hSL hInt.norm
    (pos_interval_integrable (continuousOn_const.mul pos_cont_inv_sq) hs0 hSL) (fun s hs=>by
      have hS:0< s:=hs0.trans_le hs.1
      have hB1:=hB s (hs1.trans hs.1)
      have hDen:=radial_den_pos hr hrs hs.1
      have hD:s^2/2≤ s^2-r^2:=by
        have H1:r^2≤ fourthRoot L^2:=pow_le_pow_left₀ hr.le hrT 2
        have H2:fourthRoot L^2≤ s^2/2:=by
          have h3:=pow_le_pow_left₀ hs0.le hs.1 2
          rw [Real.sq_sqrt hL0.le] at h3
          nlinarith [hT2,fourthRoot_four hL0.le]
        linarith
      have hProd:|bessel0 s| * |bessel1 s|≤ K/s:=by
        nlinarith [sq_nonneg (|bessel0 s| - |bessel1 s|),sq_abs (bessel0 s),sq_abs (bessel1 s),hB1.1,hB1.2]
      change ‖s*bessel0 s*bessel1 s/(s^2-r^2)‖≤2*K*(1/s^2)
      rw [Real.norm_eq_abs,abs_div,abs_of_pos hDen,abs_mul,abs_mul,abs_of_pos hS]
      have hNum:s* |bessel0 s| * |bessel1 s|≤ K:=by
        rw [mul_assoc]
        exact (mul_le_mul_of_nonneg_left hProd hS.le).trans_eq (by field_simp [hS.ne'])
      refine (div_le_div_of_nonneg_right hNum hDen.le).trans ?_
      have HH:=div_le_div_of_nonneg_left hK.le (by positivity:0< s^2/2) hD
      convert HH using 1 <;> field_simp [hS.ne'] <;> ring)
  refine H.trans ?_
  simp only [Pi.mul_apply]
  rw [intervalIntegral.integral_const_mul,invsq_integral_exact hs0 hSL]
  have h:=inv_nonneg.mpr hL0.le
  rw [div_eq_mul_inv]
  nlinarith [mul_nonneg (show 0≤2*K by positivity) h]
end
end R210.Actual

end

/-! ## R210.RadialPolygonLarge -/

@[expose] public section
namespace R210.Actual
open MeasureTheory Set Filter Metric Real Complex
open scoped ENNReal Classical FourierTransform RealInnerProductSpace Topology
noncomputable section
set_option maxHeartbeats 3000000

lemma bessel0_annular_moment {R:ℝ}(hR:1≤ R):
    (∫x in {x:Plane|1<‖x‖∧‖x‖≤ R},bessel0 ‖x‖^4)=
      bk*(∫r in (1:ℝ)..R,bessel0 r^4*r):=by
  let E:Set Plane:={x|1<‖x‖∧‖x‖≤ R}
  have hE:MeasurableSet E:=(measurableSet_lt measurable_const continuous_norm.measurable).inter
    (measurableSet_le continuous_norm.measurable measurable_const)
  rw [←integral_indicator hE]
  have he:E.indicator (fun x=>bessel0 ‖x‖^4)=fun x:Plane=>((Ioc (1:ℝ) R).indicator fun r=>bessel0 r^4) ‖x‖:=by
    funext x
    by_cases h:x∈E
    · rw [indicator_of_mem h,indicator_of_mem (show ‖x‖∈Ioc (1:ℝ) R from h)]
    · rw [indicator_of_notMem h,indicator_of_notMem (show ‖x‖∉Ioc (1:ℝ) R from h)]
  rw [he,radial_integral]
  congr 1
  have hEq:EqOn (fun r:ℝ=>r*((Ioc (1:ℝ) R).indicator fun r=>bessel0 r^4) r)
      ((Ioc (1:ℝ) R).indicator fun r=>bessel0 r^4*r) (Ioi 0):=by
    intro r _
    by_cases h:r∈Ioc (1:ℝ) R <;> simp [h,mul_comm]
  rw [setIntegral_congr_fun measurableSet_Ioi hEq,integral_indicator measurableSet_Ioc,Measure.restrict_restrict measurableSet_Ioc,
    inter_eq_left.mpr (show Ioc (1:ℝ) R⊆Ioi 0 from fun r h=>zero_lt_one.trans h.1),←intervalIntegral.integral_of_le hR]

lemma fourth_power_add_le {a b:ℝ}(ha:0≤ a)(hb:0≤ b):(a+b)^4≤8*(a^4+b^4):=by
  have H:(a+b)^2≤2*(a^2+b^2):=by nlinarith [sq_nonneg (a-b)]
  have H1:=pow_le_pow_left₀ (sq_nonneg (a+b)) H 2
  have H2:(a^2+b^2)^2≤2*(a^4+b^4):=by nlinarith [sq_nonneg (a^2-b^2)]
  nlinarith

def radialPoly (N:ℕ)(α:ℝ):Plane→ℂ:=pointwiseT (polygonSymbol N α)
    ((radialInput_memLp (N:ℝ) 2).toLp (radialInput (N:ℝ)))
def radialLargeD(K:ℝ):ℝ:=2*bk*K+Real.pi^3*bk*Real.sqrt K
def radialLargeA(c:ℝ):ℝ:=(bk*c/4)^4*bk*(c/8)

lemma actual_radial_polygon_pointwise {K c C:ℝ}(hK:0< K)(hc:0< c)(hC:0< C)
    (hB:∀s:ℝ,1≤ s→bessel0 s^2≤ K/s∧bessel1 s^2≤ K/s)
    (hMom:∀a b:ℝ,1≤ a→a≤ b→c*Real.log (b/a)-C≤∫s in a..b,bessel1 s^2)
    {N:ℕ}(hN:16≤ N)(hLog:C≤ c*Real.log (N:ℝ)/4)(α:ℝ)(x:Plane)
    (hx:1<‖x‖∧‖x‖≤ fourthRoot (N:ℝ)):
    (bk*c/4)*Real.log (N:ℝ)* |bessel0 ‖x‖|≤‖radialPoly N α x‖+radialLargeD K/fourthRoot (N:ℝ):=by
  have hbkp:=bk_pos
  let L:ℝ:=N
  let R:=fourthRoot L
  let r:=‖x‖
  have hL:16≤ L:=by unfold L;exact_mod_cast hN
  have hL0:0< L:=by linarith
  have hL1:1≤ L:=by linarith
  have hRp:0< R:=fourthRoot_pos hL0
  have hR2:2≤ R:=fourthRoot_ge_two hL
  have hRs:Real.sqrt L=R^2:=(fourthRoot_sq hL0.le).symm
  have hR4:R^4=L:=fourthRoot_four hL0.le
  have hr0:0< r:=zero_lt_one.trans hx.1
  have hrR:r≤ R:=hx.2
  have hrs:r< Real.sqrt L:=by rw [hRs];nlinarith
  have hM:=radial_main_lower hMom hL1 hr0 hrs
  have hEp:=radial_error_upper hK hB hL hr0 hrR
  have hlog0:0≤ Real.log L:=Real.log_nonneg hL1
  have hmain:c*Real.log L/4≤ radialMainIntegral L r:=by change C≤ c*Real.log L/4 at hLog;linarith
  have hmain0:0≤ radialMainIntegral L r:=(by positivity:0≤ c*Real.log L/4).trans hmain
  have hmain1:(bk*c/4)*Real.log L* |bessel0 r|≤|bk*bessel0 r*radialMainIntegral L r|:=by
    rw [abs_mul,abs_mul,abs_of_pos bk_pos,abs_of_nonneg hmain0]
    have H:=mul_le_mul_of_nonneg_left hmain (mul_nonneg bk_pos.le (abs_nonneg (bessel0 r)))
    convert H using 1 <;> ring
  have hD:=radial_disk_two_terms hL1 hr0 hrs
  have hCmp:|bk*bessel0 r*radialMainIntegral L r|≤|radialDiskValue L r|+
      |bk*r*bessel1 r*radialErrorIntegral L r|:=by
    rw [hD]
    have H:=abs_add_le (bk*bessel0 r*radialMainIntegral L r-bk*r*bessel1 r*radialErrorIntegral L r)
      (bk*r*bessel1 r*radialErrorIntegral L r)
    rwa [sub_add_cancel] at H
  have hErr1:|bk*r*bessel1 r*radialErrorIntegral L r|≤2*bk*K/R:=by
    rw [abs_mul,abs_mul,abs_mul,abs_of_pos bk_pos,abs_of_pos hr0]
    have hB1:=bessel1_abs_le_one r
    calc
      _≤ bk*r*1*(2*K/Real.sqrt L):=mul_le_mul (mul_le_mul_of_nonneg_left hB1 (by positivity)) hEp (abs_nonneg _) (by positivity)
      _≤ bk*R*1*(2*K/Real.sqrt L):=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrR bk_pos.le) zero_le_one) (by positivity)
      _=2*bk*K/R:=by rw [hRs];field_simp [hRp.ne'] <;> ring
  let D:=pointwiseT diskSymbol ((radialInput_memLp L 2).toLp (radialInput L))
  have hDval:‖D x‖=|radialDiskValue L r|:=by unfold D r;rw [actual_radial_disk_value L hL1,Complex.norm_real,Real.norm_eq_abs]
  have hDiff:=actual_disk_polygon_error (show 3≤ N by omega) α (radialInput L) (radialInput_integrable L) (radialInput_memLp L 2) x
  have hInput:=radial_input_bounds hK (fun s hs=>(hB s hs).2) hL1
  have hErr2:‖D x-radialPoly N α x‖≤ Real.pi^3*bk*Real.sqrt K/R:=by
    change ‖D x-radialPoly N α x‖≤ Real.pi^3/L^2*(∫y,‖radialInput L y‖) at hDiff
    refine hDiff.trans ((mul_le_mul_of_nonneg_left hInput.1 (by positivity)).trans ?_)
    rw [hRs,←hR4]
    have he:Real.pi^3/(R^4)^2*(bk*Real.sqrt K*R^4*R^2)=Real.pi^3*bk*Real.sqrt K/R^2:=by field_simp [hRp.ne'] <;> ring
    rw [he]
    apply div_le_div_of_nonneg_left (by positivity) hRp
    nlinarith
  have hDN:‖D x‖≤‖radialPoly N α x‖+‖D x-radialPoly N α x‖:=by
    have H:=norm_add_le (radialPoly N α x) (D x-radialPoly N α x)
    rw [add_comm (radialPoly N α x),sub_add_cancel] at H
    exact H
  calc
    _≤|bk*bessel0 r*radialMainIntegral L r|:=hmain1
    _≤|radialDiskValue L r|+|bk*r*bessel1 r*radialErrorIntegral L r|:=hCmp
    _≤‖radialPoly N α x‖+‖D x-radialPoly N α x‖+2*bk*K/R:=by rw [←hDval];exact add_le_add hDN hErr1
    _≤‖radialPoly N α x‖+Real.pi^3*bk*Real.sqrt K/R+2*bk*K/R:=add_le_add_left (add_le_add_right hErr2 _) _
    _=_:=by unfold radialLargeD R L;ring

theorem actual_radial_polygon_large_energy {K c C:ℝ}(hK:0< K)(hc:0< c)(hC:0< C)
    (hB:∀s:ℝ,1≤ s→bessel0 s^2≤ K/s∧bessel1 s^2≤ K/s)
    (hMom:∀a b:ℝ,1≤ a→a≤ b→c*Real.log (b/a)-C≤(∫s in a..b,bessel1 s^2)∧
       c*Real.log (b/a)-C≤(∫s in a..b,bessel0 s^4*s))
    {N:ℕ}(hN:16≤ N)(hLog:8*C/c≤ Real.log (N:ℝ))(ht:1≤ Real.log (N:ℝ))
    (hBig:16*Real.pi*(radialLargeD K)^4/radialLargeA c≤ Real.log (N:ℝ))
    (α:ℝ):
    radialLargeA c/16*(Real.log (N:ℝ))^5≤∫x,‖radialPoly N α x‖^4:=by
  let L:ℝ:=N
  let R:=fourthRoot L
  let t:=Real.log L
  let D:=radialLargeD K
  let A:=radialLargeA c
  let E:Set Plane:={x|1<‖x‖∧‖x‖≤ R}
  let P:=radialPoly N α
  let k:=bk*c/4*t
  have hbk:=bk_pos
  have hL:16≤ L:=by unfold L;exact_mod_cast hN
  have hL0:0< L:=by linarith
  have hRp:0< R:=fourthRoot_pos hL0
  have hR2:2≤ R:=fourthRoot_ge_two hL
  have hR1:1≤ R:=by linarith
  have hD:0< D:=by unfold D radialLargeD;positivity
  have hA:0< A:=by unfold A radialLargeA;positivity
  have ht0:0< t:=zero_lt_one.trans_le ht
  have hk:0< k:=by unfold k;positivity
  have hLog1:C≤ c*t/8:=by
    have H:=(div_le_iff₀ hc).mp hLog
    change 8*C≤ t*c at H
    nlinarith
  have hE:MeasurableSet E:=(measurableSet_lt measurable_const continuous_norm.measurable).inter
    (measurableSet_le continuous_norm.measurable measurable_const)
  have hES:E⊆closedBall (0:Plane) R:=fun x hx=>by simpa using hx.2
  have hEt:volume E≠⊤:=ne_top_of_le_ne_top measure_closedBall_lt_top.ne (measure_mono hES)
  have hPi:=pointwiseT_Lp4 (polygonSymbol N α) (polygonSymbol_compact (by omega:3≤ N) α)
    ((radialInput_memLp L 2).toLp (radialInput L))
  have hPI:Integrable (fun x=>‖P x‖^4):=square_norm_integrable hPi
  have hB0i:IntegrableOn (fun x:Plane=>bessel0 ‖x‖^4) E volume:=
    (((bessel0_continuous.comp continuous_norm).pow 4).continuousOn.integrableOn_compact (isCompact_closedBall (0:Plane) R)).mono_set hES
  have hPoint:∀x∈E,k* |bessel0 ‖x‖|≤‖P x‖+D/R:=by
    intro x hx
    exact actual_radial_polygon_pointwise hK hc hC hB (fun a b ha hb=>(hMom a b ha hb).1)
      hN (by linarith) α x hx
  have hPoint4:∀x∈E,k^4*bessel0 ‖x‖^4≤8*(‖P x‖^4+(D/R)^4):=by
    intro x hx
    have HH:=pow_le_pow_left₀ (mul_nonneg hk.le (abs_nonneg _)) (hPoint x hx) 4
    rw [mul_pow,show |bessel0 ‖x‖|^4=bessel0 ‖x‖^4 by simp only [show (4:ℕ)=2*2 by norm_num,pow_mul,sq_abs]] at HH
    exact HH.trans (fourth_power_add_le (norm_nonneg _) (div_nonneg hD.le hRp.le))
  have hIntC:IntegrableOn (fun _:Plane=>(D/R)^4) E volume:=integrableOn_const hEt
  have H:=setIntegral_mono_on (hB0i.const_mul (k^4)) ((hPI.integrableOn.add hIntC).const_mul 8) hE hPoint4
  rw [integral_const_mul,integral_const_mul] at H
  change k^4*(∫x in E,bessel0 ‖x‖^4)≤8*(∫x in E,‖P x‖^4+(D/R)^4) at H
  rw [integral_add hPI.integrableOn hIntC,setIntegral_const,Measure.real_def,smul_eq_mul] at H
  have hV:(volume E).toReal≤ Real.pi*R^2:=by
    have HH:=ENNReal.toReal_mono (measure_closedBall_lt_top (μ:=(volume:Measure Plane)) (x:=(0:Plane)) (r:=R)).ne (measure_mono hES)
    rw [EuclideanSpace.volume_closedBall_fin_two,←ENNReal.ofReal_pow hRp.le,←ENNReal.ofReal_mul (sq_nonneg R),
      ENNReal.toReal_ofReal (by positivity)] at HH
    simpa only [mul_comm] using HH
  have hErr:(volume E).toReal*(D/R)^4≤ Real.pi*D^4:=by
    refine (mul_le_mul_of_nonneg_right hV (by positivity)).trans ?_
    rw [div_pow]
    have he:Real.pi*R^2*(D^4/R^4)=Real.pi*D^4/R^2:=by field_simp [hRp.ne'] <;> ring
    rw [he]
    apply (div_le_iff₀ (by positivity:0< R^2)).mpr
    have H:1≤ R^2:=one_le_pow₀ hR1
    simpa using mul_le_mul_of_nonneg_left H (show 0≤ Real.pi*D^4 by positivity)
  have hJ:= (hMom 1 R le_rfl hR1).2
  rw [div_one] at hJ
  change c*Real.log (fourthRoot L)-C≤_ at hJ
  rw [fourthRoot_log hL0] at hJ
  have hM:bk*(c*t/8)≤∫x in E,bessel0 ‖x‖^4:=by
    rw [bessel0_annular_moment hR1]
    apply mul_le_mul_of_nonneg_left _ hbk.le
    change c*(t/4)-C≤_ at hJ
    linarith
  have hM4:=mul_le_mul_of_nonneg_left hM (show 0≤ k^4 by positivity)
  have hO: (∫x in E,‖P x‖^4)≤∫x,‖P x‖^4:=setIntegral_le_integral hPI (Eventually.of_forall fun _=>by positivity)
  have hLower:A*t^5≤8*((∫x,‖P x‖^4)+Real.pi*D^4):=by
    have he:k^4*(bk*(c*t/8))=A*t^5:=by unfold k A radialLargeA;ring
    rw [he] at hM4
    exact hM4.trans (H.trans (mul_le_mul_of_nonneg_left (add_le_add hO hErr) (by norm_num)))
  have hBig':16*Real.pi*D^4≤ A*t^5:=by
    have H:16*Real.pi*D^4≤ t*A:=(div_le_iff₀ hA).mp hBig
    have Ht:t≤ t^5:=by nlinarith [one_le_pow₀ (n:=4) ht,mul_le_mul_of_nonneg_left (one_le_pow₀ (n:=4) ht) ht0.le]
    exact H.trans (by simpa [mul_comm] using mul_le_mul_of_nonneg_left Ht hA.le)
  change A/16*t^5≤∫x,‖P x‖^4
  nlinarith
end
end R210.Actual

end

/-! ## R210.RadialPolygonIdentityTest -/

@[expose] public section
namespace R210.Actual
open MeasureTheory Set Filter Metric Real Complex
open scoped ENNReal Classical FourierTransform RealInnerProductSpace Topology
noncomputable section
set_option maxHeartbeats 2600000

theorem actual_polygon_identity_test {N:ℕ}(hN:3≤ N)(α:ℝ):
    ∃(f:Plane→ℂ)(hf2:MemLp f 2 volume),MemLp f 4 volume∧
      0<(∫x,‖f x‖^4)∧pointwiseT (polygonSymbol N α) (hf2.toLp f)=f:=by
  let K:=closedBall (0:Plane) (apothem N)
  have hK:MeasurableSet K:=measurableSet_closedBall
  have hKt:volume K≠⊤:=measure_closedBall_lt_top.ne
  have hKp:0< volume K:=(measure_ball_pos volume _ (apothem_pos hN)).trans_le (measure_mono ball_subset_closedBall)
  let s:Spectrum:=⟨K.indicator fun _=>(1:ℂ),measurable_const.indicator hK,
    (integrableOn_const (C:=(1:ℂ)) hKt).integrable_indicator hK,⟨1,fun x=>by by_cases h:x∈K <;> simp [h]⟩⟩
  let f:=s.inverse
  let hf2:=s.inverse_mem2
  have hF:s.l2=hf2.toLp f:=Lp.ext (s.inverse_ae.symm.trans hf2.coeFn_toLp.symm)
  have hN0:f 0≠0:=by
    unfold f Spectrum.inverse
    rw [Real.fourierInv_eq']
    have he:(fun v:Plane=>Complex.exp ((↑(2*Real.pi*inner ℝ v (0:Plane)):ℂ)*Complex.I) • s.fn v)=s.fn:=by
      funext v
      simp
    rw [he]
    change (∫x,K.indicator (fun _=>(1:ℂ)) x)≠0
    rw [integral_indicator hK,setIntegral_const,Measure.real_def]
    have hp:0<(volume K).toReal:=ENNReal.toReal_pos hKp.ne' hKt
    exact smul_ne_zero hp.ne' (by norm_num)
  have hPos:0<(∫x,‖f x‖^4):=
    integral_pos_of_integrable_nonneg_nonzero (x:=(0:Plane)) (s.inverse_continuous.norm.pow 4)
      (square_norm_integrable s.inverse_mem4) (fun _=>by positivity) (pow_ne_zero _ (norm_ne_zero_iff.mpr hN0))
  have hId:∀ξ:Plane,polygonSymbol N α ξ*s.fn ξ=s.fn ξ:=by
    intro ξ
    change polygonSymbol N α ξ*K.indicator (fun _=>(1:ℂ)) ξ=K.indicator (fun _=>(1:ℂ)) ξ
    by_cases h:ξ∈K
    · have hh:ξ∈polygon N α:=inner_disk_subset N α h
      rw [indicator_of_mem h]
      simp [polygonSymbol,hh]
    · rw [indicator_of_notMem h,mul_zero]
  refine ⟨f,hf2,s.inverse_mem4,hPos,?_⟩
  rw [←hF]
  funext x
  unfold pointwiseT
  change 𝓕⁻ (fun ξ=>polygonSymbol N α ξ*F s.l2 ξ) x=𝓕⁻ s.fn x
  have hFreq:F s.l2=s.mem2.toLp s.fn:=F.apply_symm_apply _
  rw [hFreq,Real.fourierInv_eq',Real.fourierInv_eq']
  apply integral_congr_ae
  filter_upwards [s.mem2.coeFn_toLp] with ξ hξ
  change Complex.exp (↑(2*Real.pi*inner ℝ ξ x)*Complex.I) • (polygonSymbol N α ξ*(s.mem2.toLp s.fn) ξ)=
      Complex.exp (↑(2*Real.pi*inner ℝ ξ x)*Complex.I) • s.fn ξ
  rw [hξ,hId]

lemma positive_polygon_output_forces_input {f:Plane→ℂ}(hf2:MemLp f 2 volume)(hf4:MemLp f 4 volume)
    {m:Symbol}(hOut:0<(∫x,‖pointwiseT m (hf2.toLp f) x‖^4)):
    0<(∫x,‖f x‖^4):=by
  apply lt_of_le_of_ne (integral_nonneg (fun _=>by positivity))
  intro hz
  have hz':(∫x,‖f x‖^4)=0:=hz.symm
  have hA:∀ᵐx:Plane∂volume,‖f x‖^4=0:=(integral_eq_zero_iff_of_nonneg (fun _=>by positivity) (square_norm_integrable hf4)).mp hz'
  have hZ:hf2.toLp f=0:=by
    apply Lp.ext
    filter_upwards [hA,hf2.coeFn_toLp,Lp.coeFn_zero (p:=2) (μ:=(volume:Measure Plane)) (E:=ℂ)] with x hx hfx hzero
    have he:f x=0:=norm_eq_zero.mp (by by_contra hn; exact pow_ne_zero 4 hn hx)
    rw [hfx,he,hzero]
    rfl
  have hPt:pointwiseT m (0:L2)=ᵐ[volume] fun _=>0:=by
    -- The zero L2 representative is zero a.e in actual Fourier space.
    have H:F (0:L2)=0:=map_zero F
    unfold pointwiseT
    rw [H]
    refine Eventually.of_forall fun x=>?_
    change 𝓕⁻ (fun ξ:Plane=>m ξ*(0:L2) ξ) x=0
    rw [Real.fourierInv_eq']
    have hI:∀ᵐξ:Plane∂volume,Complex.exp (↑(2*Real.pi*inner ℝ ξ x)*Complex.I) • (m ξ*(0:L2) ξ)=0:=by
      filter_upwards [Lp.coeFn_zero (p:=2) (μ:=(volume:Measure Plane)) (E:=ℂ)] with ξ hξ
      rw [hξ,Pi.zero_apply,mul_zero,smul_zero]
    rw [integral_congr_ae hI,integral_zero]
  rw [hZ] at hOut
  have h0:(∫x,‖pointwiseT m (0:L2) x‖^4)=0:=by
    have he:∀ᵐx:Plane∂volume,‖pointwiseT m (0:L2) x‖^4=0:=hPt.mono fun x hx=>by simp [hx]
    rw [integral_congr_ae he,integral_zero]
  rw [h0] at hOut
  exact (lt_irrefl _ hOut).elim
end
end R210.Actual

end

/-! ## R210.ActualRadialPolygonLower -/

@[expose] public section
namespace R210.Actual
open MeasureTheory Set Filter Metric Real Complex
open scoped ENNReal Classical FourierTransform RealInnerProductSpace Topology
noncomputable section
set_option maxHeartbeats 2700000

lemma log_two_add_le_double {N:ℕ}(hN:2≤ N):
    Real.log (2+(N:ℝ))≤2*Real.log (N:ℝ):=by
  have hn:2≤(N:ℝ):=by exact_mod_cast hN
  have H:2+(N:ℝ)≤(N:ℝ)^2:=by nlinarith
  calc
    _≤ Real.log ((N:ℝ)^2):=Real.log_le_log (by positivity) H
    _=_:=by rw [Real.log_pow];norm_num

/-- Full unconditional lower half of the endpoint theorem, every
integer N≥3 and every rotation. The actual radial Bessel test is
used for large N; a genuine low-frequency fixed-vector test covers
all bounded N. The output is the actual L²-multiplier representative. -/
theorem actual_polygon_lower_fourth:
    ∃ c:ℝ,0< c∧∀N:ℕ,3≤ N→∀α:ℝ,∃(f:Plane→ℂ)(hf2:MemLp f 2 volume),
      MemLp f 4 volume∧0<(∫x,‖f x‖^4)∧
      c^4*(Real.log (2+(N:ℝ)))^4*(∫x,‖f x‖^4)≤
        ∫x,‖pointwiseT (polygonSymbol N α) (hf2.toLp f) x‖^4:=by
  obtain ⟨K,c,C,hK,hc,hC,hB,hMom⟩:=actual_bessel_log_bounds
  let D:=radialLargeD K
  let A:=radialLargeA c
  let B:=bk*K^2
  have hbk:=bk_pos
  have hA:0< A:=by unfold A radialLargeA;positivity
  have hBpos:0< B:=by unfold B;positivity
  let T:ℝ:=max (8*C/c) (max 1 (16*Real.pi*D^4/A))
  have hT:Tendsto (fun n:ℕ=>Real.log (n:ℝ)) atTop atTop:=Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨n₀,hn₀⟩:=eventually_atTop.1 (hT.eventually (eventually_ge_atTop T))
  let N₀:=max n₀ 16
  let z:=min 1 (min (A/(512*(B+1))) (1/(Real.log (2+(N₀:ℝ))+1)))
  have hlogN₀:0≤ Real.log (2+(N₀:ℝ)):=Real.log_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) N₀]:1≤2+(N₀:ℝ))
  have hz:0< z:=by unfold z;positivity
  have hz1:z≤1:=min_le_left _ _
  have hzA:z≤ A/(512*(B+1)):=(min_le_right _ _).trans (min_le_left _ _)
  have hzN:z≤1/(Real.log (2+(N₀:ℝ))+1):=(min_le_right _ _).trans (min_le_right _ _)
  refine ⟨z,hz,?_⟩
  intro N hN α
  by_cases hSmall:N< N₀
  · obtain ⟨f,hf2,hf4,hP,hId⟩:=actual_polygon_identity_test hN α
    refine ⟨f,hf2,hf4,hP,?_⟩
    rw [hId]
    have hlog:0≤ Real.log (2+(N:ℝ)):=Real.log_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) N]:1≤2+(N:ℝ))
    have hLog:Real.log (2+(N:ℝ))≤ Real.log (2+(N₀:ℝ)):=
      Real.log_le_log (by positivity) (by gcongr)
    have H: z*Real.log (2+(N₀:ℝ))≤1:=by
      have H: z*(Real.log (2+(N₀:ℝ))+1)≤1:=(le_div_iff₀ (by positivity)).mp hzN
      nlinarith
    have H':z*Real.log (2+(N:ℝ))≤1:=(mul_le_mul_of_nonneg_left hLog hz.le).trans H
    have H4:=pow_le_pow_left₀ (mul_nonneg hz.le hlog) H' 4
    rw [mul_pow,one_pow] at H4
    simpa using mul_le_mul_of_nonneg_right H4 hP.le
  have hNN:16≤ N:=(le_max_right _ _).trans (le_of_not_gt hSmall)
  have hn':n₀≤ N:=(le_max_left _ _).trans (le_of_not_gt hSmall)
  have hlogT:T≤ Real.log (N:ℝ):=hn₀ N hn'
  have h1:8*C/c≤ Real.log (N:ℝ):=(le_max_left _ _).trans hlogT
  have ht:1≤ Real.log (N:ℝ):=(le_max_left _ _).trans ((le_max_right _ _).trans hlogT)
  have hBig:16*Real.pi*D^4/A≤ Real.log (N:ℝ):=(le_max_right _ _).trans ((le_max_right _ _).trans hlogT)
  let f:=radialInput (N:ℝ)
  let hf2:=radialInput_memLp (N:ℝ) 2
  have hf4:=radialInput_memLp (N:ℝ) 4
  have hOut:=actual_radial_polygon_large_energy hK hc hC hB hMom hNN h1 ht hBig α
  have hOut':A/16*(Real.log (N:ℝ))^5≤∫x,‖pointwiseT (polygonSymbol N α) (hf2.toLp f) x‖^4:=hOut
  have htpos:0< Real.log (N:ℝ):=zero_lt_one.trans_le ht
  have ho:0< A/16*(Real.log (N:ℝ))^5:=by positivity
  have hP:=positive_polygon_output_forces_input hf2 hf4 (ho.trans_le hOut')
  have hL1:1≤(N:ℝ):=by exact_mod_cast (show 1≤ N by omega)
  have hin:= (radial_input_bounds hK (fun s hs=>(hB s hs).2) hL1).2
  have ht0:0≤ Real.log (N:ℝ):=zero_le_one.trans ht
  have hlog:0≤ Real.log (2+(N:ℝ)):=Real.log_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) N]:1≤2+(N:ℝ))
  have hzPow:z^4≤ z:=by
    have H:=pow_le_pow_left₀ hz.le hz1 3
    rw [one_pow] at H
    have HH:=mul_le_mul_of_nonneg_left H hz.le
    nlinarith
  have hzBudget:16*z^4*B≤ A/16:=by
    have H: z*(512*(B+1))≤ A:=(le_div_iff₀ (by positivity)).mp hzA
    have HH:=mul_le_mul_of_nonneg_right hzPow hBpos.le
    nlinarith
  have hlogPow:Real.log (2+(N:ℝ))^4≤(2*Real.log (N:ℝ))^4:=
    pow_le_pow_left₀ hlog (log_two_add_le_double (by omega:2≤ N)) 4
  refine ⟨f,hf2,hf4,hP,?_⟩
  calc
    _≤ z^4*(2*Real.log (N:ℝ))^4*(B*Real.log (N:ℝ)):=
      mul_le_mul (mul_le_mul_of_nonneg_left hlogPow (by positivity)) hin hP.le (by positivity)
    _=(16*z^4*B)*(Real.log (N:ℝ))^5:=by ring
    _≤ A/16*(Real.log (N:ℝ))^5:=mul_le_mul_of_nonneg_right hzBudget (by positivity)
    _≤_:=hOut'
end
end R210.Actual

end

/-! ## R210.ActualPolygonMain -/

@[expose] public section
namespace R210.Actual
open MeasureTheory Set Filter Finset Complex Metric
open scoped ENNReal Classical Topology
noncomputable section
set_option maxHeartbeats 2600000

/-- Least genuine strong Lp constant on the dense physical L²∩Lp
domain of the true Fourier-multiplier operator. -/
def endpointConstants (m:Symbol) (p:ℝ):Set ℝ:=
  {K|0≤ K∧EndpointBound m p (ENNReal.ofReal K)}

def endpointNorm (m:Symbol) (p:ℝ):ℝ:=sInf (endpointConstants m p)

lemma endpointConstants_bddBelow (m:Symbol) (p:ℝ):BddBelow (endpointConstants m p):=
  ⟨0,fun _ h=>h.1⟩

lemma polygon_norm_dual {N:ℕ} (hN:3≤ N) (α:ℝ):
    endpointNorm (polygonSymbol N α) 4=endpointNorm (polygonSymbol N α) (4/3):=by
  have H:endpointConstants (polygonSymbol N α) 4=endpointConstants (polygonSymbol N α) (4/3):=by
    ext K
    change (0≤ K∧EndpointBound _ 4 _)↔(0≤ K∧EndpointBound _ (4/3) _)
    constructor
    · intro h;exact ⟨h.1,(actual_polygon_endpoint_duality hN α h.1).mp h.2⟩
    · intro h;exact ⟨h.1,(actual_polygon_endpoint_duality hN α h.1).mpr h.2⟩
  unfold endpointNorm
  rw [H]

lemma fourth_norm_bound_energy {f g:Plane→ℂ} (hf:MemLp f 4 volume) (hg:MemLp g 4 volume)
    {K:ℝ} (hK:0≤ K) (H:eLpNorm g 4 volume≤ ENNReal.ofReal K*eLpNorm f 4 volume):
    (∫ x,‖g x‖^4)≤ K^4*(∫ x,‖f x‖^4):=by
  have HH:=ENNReal.rpow_le_rpow H (by norm_num:0≤(4:ℝ))
  simp only [show (4:ℝ)=(↑(4:ℕ):ℝ) by norm_num,ENNReal.rpow_natCast] at HH
  rw [mul_pow,eLpNorm_pow4_integral hf,eLpNorm_pow4_integral hg,←ENNReal.ofReal_pow hK,
    ←ENNReal.ofReal_mul (pow_nonneg hK _)] at HH
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (pow_nonneg hK _) (integral_nonneg fun _=>pow_nonneg (norm_nonneg _) _))).mp HH

theorem actual_polygon_all_bounds_lower:
    ∃ c:ℝ,0< c∧∀ (N:ℕ),3≤ N→∀ (α:ℝ) (K:ℝ),
      K∈endpointConstants (polygonSymbol N α) 4→c*Real.log (2+(N:ℝ))≤ K:=by
  obtain ⟨c,hc,H⟩:=actual_polygon_lower_fourth
  refine ⟨c,hc,?_⟩
  intro N hN α K hK
  obtain ⟨f,hf2,hf4,hI,hLower⟩:=H N hN α
  let m:=polygonSymbol N α
  let g:=hf2.toLp f
  let y:=pointwiseT m g
  have hg:MemLp g 4 volume:=hf4.ae_eq hf2.coeFn_toLp.symm
  have hy:MemLp y 4 volume:=pointwiseT_Lp4 m (polygonSymbol_compact hN α) g
  have hNorm:=hK.2 g (by simpa using hg)
  norm_num at hNorm
  rw [←eLpNorm_congr_ae (pointwiseT_ae m (polygonSymbol_compact hN α) g),
    eLpNorm_congr_ae hf2.coeFn_toLp] at hNorm
  have HUp:=fourth_norm_bound_energy hf4 hy hK.1 hNorm
  have H1:c^4*(Real.log (2+(N:ℝ)))^4*(∫ x,‖f x‖^4)≤ K^4*(∫ x,‖f x‖^4):=hLower.trans HUp
  have H2: (c*Real.log (2+(N:ℝ)))^4≤ K^4:=by rw [mul_pow];exact (mul_le_mul_iff_of_pos_right hI).mp H1
  by_contra! Hn
  exact (not_le.mpr (pow_lt_pow_left₀ Hn hK.1 (by norm_num:4≠0))) H2

/-- Main theorem: two conjugate strong endpoint constants for every
actual inscribed regular N-gon and every rotation, with optimal
logarithmic growth. -/
theorem paper_R210_theorem_1_1 :
    ∃ c C:ℝ,0< c∧0< C∧∀ (N:ℕ),3≤ N→∀ α:ℝ,
      c*Real.log (2+(N:ℝ))≤ endpointNorm (polygonSymbol N α) 4 ∧
      endpointNorm (polygonSymbol N α) 4=endpointNorm (polygonSymbol N α) (4/3) ∧
      endpointNorm (polygonSymbol N α) (4/3)≤ C*Real.log (2+(N:ℝ)):=by
  obtain ⟨c,hc,HL⟩:=actual_polygon_all_bounds_lower
  obtain ⟨C,hC,HU⟩:=actual_polygon_endpoint_four
  refine ⟨c,C,hc,hC,?_⟩
  intro N hN α
  let m:=polygonSymbol N α
  have hlog:0≤ Real.log (2+(N:ℝ)):=Real.log_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) N])
  have hU:C*Real.log (2+(N:ℝ))∈endpointConstants m 4:=⟨mul_nonneg hC.le hlog,HU N hN α⟩
  have HD:=polygon_norm_dual hN α
  have H1:c*Real.log (2+(N:ℝ))≤ endpointNorm m 4:=le_csInf ⟨_,hU⟩ (fun K hK=>HL N hN α K hK)
  have H2:endpointNorm m 4≤ C*Real.log (2+(N:ℝ)):=csInf_le (endpointConstants_bddBelow m 4) hU
  exact ⟨H1,HD,HD.symm.trans_le H2⟩

end
end R210.Actual

end

/-! ## R210.ActualEndpointLpSpace -/

@[expose] public section
namespace R210.Actual
open MeasureTheory Set Filter Finset Complex Metric
open scoped ENNReal Classical Topology
noncomputable section
set_option maxHeartbeats 2800000
abbrev PLp (p:ℝ≥0∞):=Lp ℂ p (volume:Measure Plane)

/-- Genuine common L²/Lp domain embedded in the actual Mathlib Lp space. -/
def endpointCore (p:ℝ≥0∞):Submodule ℂ (PLp p) where
  carrier:={f|MemLp (⇑f) 2 volume}
  zero_mem':=by
    exact (MemLp.zero : MemLp (0:Plane→ℂ) 2 volume).ae_eq (Lp.coeFn_zero _ _ _).symm
  add_mem':=by
    intro f g hf hg
    exact (hf.add hg).ae_eq (Lp.coeFn_add f g).symm
  smul_mem':=by
    intro c f hf
    exact (hf.const_smul c).ae_eq (Lp.coeFn_smul c f).symm

lemma endpointCore_dense (p:ℝ≥0∞) [Fact (1≤ p)] (hp:p≠⊤):
    DenseRange (endpointCore p).subtypeL:=by
  rw [Metric.denseRange_iff]
  intro X ε hε
  have hε2:0<ε/2:=by positivity
  obtain ⟨g,hcs,hd,hcont,hmem⟩:=(Lp.memLp X).exists_hasCompactSupport_eLpNorm_sub_le hp (ENNReal.ofReal_ne_zero_iff.mpr hε2)
  let G:=hmem.toLp g
  have hG:MemLp G 2 volume:=(hcont.memLp_of_hasCompactSupport (μ:=volume) hcs).ae_eq hmem.coeFn_toLp.symm
  refine ⟨⟨G,hG⟩,?_⟩
  change dist X G<ε
  have H:edist X G≤ ENNReal.ofReal (ε/2):=by
    rw [←Lp.toLp_coeFn X (Lp.memLp X),Lp.edist_toLp_toLp]
    exact hd
  have H':edist X G< ENNReal.ofReal ε:=H.trans_lt (ENNReal.ofReal_lt_ofReal_iff hε |>.mpr (by linarith))
  rwa [edist_dist,ENNReal.ofReal_lt_ofReal_iff hε] at H'

def coreL2 (p:ℝ≥0∞) (f:endpointCore p):L2:=
  f.property.toLp (⇑(f.val))

lemma coreL2_ae (p:ℝ≥0∞) (f:endpointCore p):coreL2 p f=ᵐ[volume] f.val:=
  f.property.coeFn_toLp

def coreL2Linear (p:ℝ≥0∞):endpointCore p→ₗ[ℂ]L2 where
  toFun:=coreL2 p
  map_add':=by
    intro f g
    apply Lp.ext
    filter_upwards [coreL2_ae p (f+g),coreL2_ae p f,coreL2_ae p g,Lp.coeFn_add f.val g.val,Lp.coeFn_add (coreL2 p f) (coreL2 p g)] with x h1 h2 h3 h4 h5
    rw [h1,h5]
    change (f.val+g.val) x=(⇑(coreL2 p f)+⇑(coreL2 p g)) x
    rw [h4,Pi.add_apply,Pi.add_apply,h2,h3]
  map_smul':=by
    intro c f
    apply Lp.ext
    filter_upwards [coreL2_ae p (c•f),coreL2_ae p f,Lp.coeFn_smul c f.val,Lp.coeFn_smul c (coreL2 p f)] with x h1 h2 h3 h4
    simp only [RingHom.id_apply]
    rw [h1,h4]
    change (c•f.val) x=(c•⇑(coreL2 p f)) x
    rw [h3,Pi.smul_apply,Pi.smul_apply,h2]

lemma coreL2_mem_p (p:ℝ≥0∞) (f:endpointCore p):MemLp (coreL2 p f) p volume:=
  (Lp.memLp f.val).ae_eq (coreL2_ae p f).symm

lemma endpointCoreOutput_mem (m:Symbol) {p K:ℝ} [Fact (1≤ ENNReal.ofReal p)] (H:EndpointBound m p (ENNReal.ofReal K))
    (f:endpointCore (ENNReal.ofReal p)):
    MemLp (T m (coreL2 (ENNReal.ofReal p) f)) (ENNReal.ofReal p) volume:=by
  have hp : (1:ℝ≥0∞) ≤ ENNReal.ofReal p := Fact.out
  rw [memLp_iff_eLpNorm_of_pos (zero_lt_one.trans_le hp), lt_top_iff_ne_top]
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (coreL2_mem_p _ f).eLpNorm_ne_top)
    (H _ (coreL2_mem_p _ f))

def endpointCoreMap (m:Symbol) {p K:ℝ} [Fact (1≤ ENNReal.ofReal p)] (H:EndpointBound m p (ENNReal.ofReal K))
    (f:endpointCore (ENNReal.ofReal p)):PLp (ENNReal.ofReal p):=
  (endpointCoreOutput_mem m H f).toLp (T m (coreL2 _ f))

lemma endpointCoreMap_ae (m:Symbol) {p K:ℝ} [Fact (1≤ ENNReal.ofReal p)] (H:EndpointBound m p (ENNReal.ofReal K))
    (f:endpointCore (ENNReal.ofReal p)):
    endpointCoreMap m H f=ᵐ[volume] T m (coreL2 _ f):=(endpointCoreOutput_mem m H f).coeFn_toLp

def endpointCoreLinear (m:Symbol) {p K:ℝ} [Fact (1≤ ENNReal.ofReal p)] (H:EndpointBound m p (ENNReal.ofReal K)):
    endpointCore (ENNReal.ofReal p)→ₗ[ℂ] PLp (ENNReal.ofReal p) where
  toFun:=endpointCoreMap m H
  map_add':=by
    intro f g
    apply Lp.ext
    have HE:coreL2 (ENNReal.ofReal p) (f+g)=coreL2 _ f+coreL2 _ g:=(coreL2Linear _).map_add f g
    filter_upwards [endpointCoreMap_ae m H (f+g),endpointCoreMap_ae m H f,endpointCoreMap_ae m H g,
      Lp.coeFn_add (T m (coreL2 _ f)) (T m (coreL2 _ g)),Lp.coeFn_add (endpointCoreMap m H f) (endpointCoreMap m H g)] with x h1 h2 h3 h4 h5
    rw [h1,h5,HE,T_add,h4,Pi.add_apply,Pi.add_apply,h2,h3]
  map_smul':=by
    intro c f
    apply Lp.ext
    have HE:coreL2 (ENNReal.ofReal p) (c•f)=c•coreL2 _ f:=(coreL2Linear _).map_smul c f
    have HE':T m (c•coreL2 _ f)=c•T m (coreL2 _ f):=(TLinear m).map_smul c _
    filter_upwards [endpointCoreMap_ae m H (c•f),endpointCoreMap_ae m H f,
      Lp.coeFn_smul c (T m (coreL2 _ f)),Lp.coeFn_smul c (endpointCoreMap m H f)] with x h1 h2 h3 h4
    simp only [RingHom.id_apply]
    rw [h1,h4,HE,HE',h3,Pi.smul_apply,Pi.smul_apply,h2]

lemma endpointCoreMap_norm (m:Symbol) {p K:ℝ} [Fact (1≤ ENNReal.ofReal p)]
    (hK:0≤ K) (H:EndpointBound m p (ENNReal.ofReal K)) (f:endpointCore (ENNReal.ofReal p)):
    ‖endpointCoreMap m H f‖≤ K*‖f‖:=by
  unfold endpointCoreMap
  rw [Lp.norm_toLp]
  have HH:=H (coreL2 _ f) (coreL2_mem_p _ f)
  have HH':=(ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (coreL2_mem_p _ f).eLpNorm_ne_top) HH)
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal hK,eLpNorm_congr_ae (coreL2_ae _ f)] at HH'
  change _≤ K*‖f.val‖
  rwa [Lp.norm_def]

def endpointCoreCLM (m:Symbol) {p K:ℝ} [Fact (1≤ ENNReal.ofReal p)]
    (hK:0≤ K) (H:EndpointBound m p (ENNReal.ofReal K)):
    endpointCore (ENNReal.ofReal p)→L[ℂ] PLp (ENNReal.ofReal p):=
  (endpointCoreLinear m H).mkContinuous K (endpointCoreMap_norm m hK H)

/-- Unique continuous extension of the genuine L² Fourier multiplier from
the dense common domain to the full actual Lp space. -/
def actualEndpointOperator (m:Symbol) {p K:ℝ} [Fact (1≤ ENNReal.ofReal p)]
    (hK:0≤ K) (H:EndpointBound m p (ENNReal.ofReal K)):
    PLp (ENNReal.ofReal p)→L[ℂ] PLp (ENNReal.ofReal p):=
  (endpointCoreCLM m hK H).extend (endpointCore (ENNReal.ofReal p)).subtypeL

lemma actualEndpointOperator_on_core (m:Symbol) {p K:ℝ} [Fact (1≤ ENNReal.ofReal p)]
    (hK:0≤ K) (H:EndpointBound m p (ENNReal.ofReal K)) (f:endpointCore (ENNReal.ofReal p)):
    actualEndpointOperator m hK H f.val=endpointCoreMap m H f:=
  ContinuousLinearMap.extend_eq (endpointCoreCLM m hK H)
    (endpointCore_dense _ ENNReal.ofReal_ne_top)
    (show Isometry (endpointCore (ENNReal.ofReal p)).subtypeL from fun _ _=>rfl).isUniformInducing f

lemma actualEndpointOperator_on_L2 (m:Symbol) {p K:ℝ} [Fact (1≤ ENNReal.ofReal p)]
    (hK:0≤ K) (H:EndpointBound m p (ENNReal.ofReal K)) (f:L2) (hf:MemLp f (ENNReal.ofReal p) volume):
    actualEndpointOperator m hK H (hf.toLp f)=ᵐ[volume] T m f:=by
  let G:=hf.toLp f
  have hG:MemLp G 2 volume:=(Lp.memLp f).ae_eq hf.coeFn_toLp.symm
  let g:endpointCore (ENNReal.ofReal p):=⟨G,hG⟩
  have Hg:coreL2 _ g=f:=by
    apply Lp.ext
    exact (coreL2_ae _ g).trans hf.coeFn_toLp
  rw [show hf.toLp f=g.val from rfl,actualEndpointOperator_on_core]
  exact (endpointCoreMap_ae m H g).trans (Eventually.of_forall fun x=>by rw [Hg])

lemma actualEndpointOperator_norm_upper (m:Symbol) {p K L:ℝ} [Fact (1≤ ENNReal.ofReal p)]
    (hK:0≤ K) (H:EndpointBound m p (ENNReal.ofReal K)) (hL:0≤ L) (HL:EndpointBound m p (ENNReal.ofReal L)):
    ‖actualEndpointOperator m hK H‖≤ L:=by
  apply ContinuousLinearMap.opNorm_le_bound _ hL
  intro f
  refine (endpointCore_dense (ENNReal.ofReal p) ENNReal.ofReal_ne_top).induction_on f
    (isClosed_le ((actualEndpointOperator m hK H).continuous.norm) (continuous_const.mul continuous_norm)) ?_
  intro g
  change ‖actualEndpointOperator m hK H g.val‖≤ L*‖g.val‖
  rw [actualEndpointOperator_on_core]
  have he:endpointCoreMap m H g=endpointCoreMap m HL g:=by
    apply Lp.ext
    exact (endpointCoreMap_ae m H g).trans (endpointCoreMap_ae m HL g).symm
  rw [he]
  exact endpointCoreMap_norm m hL HL g

lemma actualEndpointOperator_bound (m:Symbol) {p K:ℝ} [Fact (1≤ ENNReal.ofReal p)]
    (hK:0≤ K) (H:EndpointBound m p (ENNReal.ofReal K)):
    EndpointBound m p (ENNReal.ofReal ‖actualEndpointOperator m hK H‖):=by
  intro f hf
  let A:=actualEndpointOperator m hK H
  have H1:=A.le_opNorm (hf.toLp f)
  rw [Lp.norm_toLp] at H1
  have H2:=ENNReal.ofReal_le_ofReal H1
  rw [Lp.norm_def,ENNReal.ofReal_toReal (Lp.memLp (A (hf.toLp f))).eLpNorm_ne_top,
    ENNReal.ofReal_mul (norm_nonneg A),ENNReal.ofReal_toReal hf.eLpNorm_ne_top] at H2
  rw [eLpNorm_congr_ae (actualEndpointOperator_on_L2 m hK H f hf)] at H2
  exact H2

theorem endpointNorm_eq_actual (m:Symbol) {p K:ℝ} [Fact (1≤ ENNReal.ofReal p)]
    (hK:0≤ K) (H:EndpointBound m p (ENNReal.ofReal K)):
    endpointNorm m p=‖actualEndpointOperator m hK H‖:=by
  have hB:‖actualEndpointOperator m hK H‖∈endpointConstants m p:=⟨norm_nonneg _,actualEndpointOperator_bound m hK H⟩
  apply le_antisymm
  · exact csInf_le (endpointConstants_bddBelow m p) hB
  · exact le_csInf ⟨K,hK,H⟩ (fun L hL=>actualEndpointOperator_norm_upper m hK H hL.1 hL.2)

end
end R210.Actual

end
