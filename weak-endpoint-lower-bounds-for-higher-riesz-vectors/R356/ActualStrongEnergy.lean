module

public import R356.ActualWeakOrdering
public import R248.ActualSphereInverseMoment
public import R356.ActualSphereNet

/-! ## R356.ActualBallInverseMean -/

@[expose] public section
namespace R356.Actual
open R248.Actual R248.SphereBetaAlgebra MeasureTheory Set Filter Finset Metric
open scoped Topology RealInnerProductSpace InnerProductSpace ENNReal
noncomputable section
set_option maxHeartbeats 2200000

lemma inverse_power_contOn {d:ℕ} {r:ℝ} (hr:1<r) (u:UnitSphere d):
    ContinuousOn (fun y:Space d=>‖r • u.1-y‖^(-(d:ℝ))) (closedBall 0 1):=by
  refine ((continuous_const.sub continuous_id).norm.continuousOn).rpow_const ?_
  intro y hy
  left
  have hY:‖y‖≤1:=by simpa [mem_closedBall,dist_zero_right] using hy
  have h:=norm_add_le (r • u.1-y) y
  rw [sub_add_cancel,norm_smul,Real.norm_eq_abs,abs_of_pos (zero_lt_one.trans hr),sphere_unit_norm,mul_one] at h
  exact (by linarith:0<‖r • u.1-y‖).ne'

lemma inverse_power_polar {d:ℕ} {r s:ℝ} (hr:0<r) (hs:0<s) (hsr:s<r) (u v:UnitSphere d):
    ‖r • u.1-s • v.1‖^(-(d:ℝ))=
      r^(-(d:ℝ))*sphereInverseMass d (s/r) ⟪v.1,u.1⟫_ℝ:=by
  have hρ:0<s/r:=div_pos hs hr
  have hρ1:s/r<1:=(div_lt_one hr).mpr hsr
  have he:‖r • u.1-s • v.1‖^2=r^2*D_rho (s/r) ⟪v.1,u.1⟫_ℝ:=by
    rw [norm_sub_sq_real,norm_smul,norm_smul,sphere_unit_norm,sphere_unit_norm,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_pos hr,abs_of_pos hs,mul_one,mul_one,real_inner_smul_left,real_inner_smul_right,real_inner_comm u.1 v.1]
    unfold D_rho
    field_simp [hr.ne'] <;> ring
  calc
    _=(‖r • u.1-s • v.1‖^2)^(-(d:ℝ)/2):=by
      rw [←Real.rpow_natCast,←Real.rpow_mul (norm_nonneg _)]
      congr 1;ring
    _=_:=by
      rw [he,Real.mul_rpow (by positivity) (D_rho_pos hρ.le hρ1 (sphereInner_abs_le _ _)).le,
        ←Real.rpow_natCast r 2,←Real.rpow_mul hr.le]
      unfold sphereInverseMass
      push_cast
      rw [show (2:ℝ)*(-(d:ℝ)/2)=-(d:ℝ) by ring,show -(d:ℝ)/2=-((d:ℝ)/2) by ring]

lemma radial_first_integrable {d:ℕ} (hd:0<d) {f:Space d→ℝ} (hf:Integrable f):
    IntegrableOn (fun r:ℝ=>r^(d-1)*(∫ u:UnitSphere d,f (r • u.1) ∂sphereSurface d)) (Ioi 0):=by
  letI:Nonempty (Fin d):=Fin.pos_iff_nonempty.mp hd
  let μ:Measure (Space d):=volume
  let e:=homeomorphUnitSphereProd (Space d)
  let G:UnitSphere d×Set.Ioi (0:ℝ)→ℝ:=fun p=>f (p.2.1 • p.1.1)
  have hp:=μ.measurePreserving_homeomorphUnitSphereProd
  rw [finrank_euclideanSpace_fin] at hp
  have hSub:Integrable (fun x:({(0:Space d)}ᶜ:Set (Space d))=>f x.1) (μ.comap Subtype.val):=
    (integrableOn_iff_comap_subtypeVal (measurableSet_singleton _).compl).mp hf.integrableOn
  have hG:Integrable G (μ.toSphere.prod (Measure.volumeIoiPow (d-1))):=by
    apply (hp.integrable_comp_emb (Homeomorph.measurableEmbedding _)).mp
    convert hSub using 1
    funext x
    exact congrArg (fun y:({(0:Space d)}ᶜ:Set (Space d))=>f y.1) (e.left_inv x)
  have h:=hG.integral_prod_right
  unfold Measure.volumeIoiPow at h
  have h':Integrable (fun r:Set.Ioi (0:ℝ)=>(ENNReal.ofReal (r.1^(d-1))).toReal •
    (∫ u:UnitSphere d,f (r.1 • u.1) ∂sphereSurface d)) (volume.comap Subtype.val):=
    (integrable_withDensity_iff_integrable_smul' (by fun_prop) (Eventually.of_forall fun _=>ENNReal.ofReal_lt_top)).mp h
  apply (integrableOn_iff_comap_subtypeVal measurableSet_Ioi).mpr
  apply h'.congr
  exact Eventually.of_forall (fun r=>by change (ENNReal.ofReal (r.1^(d-1))).toReal • (∫ u:UnitSphere d,f (r.1 • u.1) ∂sphereSurface d)=r.1^(d-1)*(∫ u:UnitSphere d,f (r.1 • u.1) ∂sphereSurface d);rw [ENNReal.toReal_ofReal (pow_nonneg r.2.out.le _),smul_eq_mul])

/-- The needed subharmonic mean lower bound, derived instead from the exact
actual Poisson mass on spheres and genuine polar integration. -/
theorem inverse_ball_mean_lower {d:ℕ} (hd:3≤d) {r:ℝ} (hr:1<r) (u:UnitSphere d):
    volume.real (closedBall (0:Space d) 1)*r^(-(d:ℝ))≤
      ∫ y in closedBall (0:Space d) 1,‖r • u.1-y‖^(-(d:ℝ)):=by
  let S:=closedBall (0:Space d) 1
  let f:=fun y:Space d=>‖r • u.1-y‖^(-(d:ℝ))
  have hI:IntegrableOn f S:=(inverse_power_contOn hr u).integrableOn_compact (isCompact_closedBall _ _)
  have hI1:Integrable (S.indicator f):=(integrable_indicator_iff measurableSet_closedBall).mpr hI
  have hC:Integrable (S.indicator (fun _=>r^(-(d:ℝ)))):=
    (integrable_indicator_iff measurableSet_closedBall).mpr (integrableOn_const (isCompact_closedBall _ _).measure_ne_top)
  have hE:(∫ y:Space d,S.indicator (fun _=>r^(-(d:ℝ))) y)=volume.real S*r^(-(d:ℝ)):=by
    rw [integral_indicator measurableSet_closedBall,setIntegral_const,smul_eq_mul]
  rw [←hE,←integral_indicator measurableSet_closedBall,sphere_polar_integral_radial_first (by omega) hI1,
    sphere_polar_integral_radial_first (by omega) hC]
  apply setIntegral_mono_on
  · -- radial-first integrability follows from the original integrable functions
    letI:Nonempty (Fin d):=Fin.pos_iff_nonempty.mp (by omega)
    exact radial_first_integrable (by omega) hC
  · exact radial_first_integrable (by omega) hI1
  · exact measurableSet_Ioi
  · intro s hs
    have hs':0<s:=hs
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg hs'.le _)
    by_cases hS:s≤1
    · have hm (v:UnitSphere d):s • v.1∈S:=by
        simp [S,mem_closedBall,dist_zero_right,norm_smul,sphere_unit_norm,Real.norm_eq_abs,abs_of_pos hs',hS]
      simp_rw [indicator_of_mem (hm _)]
      unfold f
      simp_rw [inverse_power_polar (zero_lt_one.trans hr) hs' (hS.trans_lt hr) u]
      rw [integral_const,smul_eq_mul,integral_const_mul,sphereSurface_integral_eq (by omega),sphereInverseMass_integral hd (div_pos hs' (zero_lt_one.trans hr)) ((div_lt_one (zero_lt_one.trans hr)).mpr (hS.trans_lt hr))]
      have hA:0≤R248.Actual.sphereArea d:=(R248.Actual.sphereArea_pos (d:=d) (by omega)).le
      have hρ:0<s/r:=div_pos hs' (zero_lt_one.trans hr)
      have hρ1:s/r<1:=(div_lt_one (zero_lt_one.trans hr)).mpr (hS.trans_lt hr)
      have h1:1≤(1-(s/r)^2)⁻¹:=(one_le_inv₀ (by nlinarith)).mpr (by nlinarith)
      change R248.Actual.sphereArea d*r^(-(d:ℝ))≤r^(-(d:ℝ))*(R248.Actual.sphereArea d*(1-(s/r)^2)⁻¹)
      nlinarith [mul_nonneg (sub_nonneg.mpr h1) (show 0≤r^(-(d:ℝ))*R248.Actual.sphereArea d by positivity)]
    · have hm (v:UnitSphere d):s • v.1∉S:=by
        simp [S,mem_closedBall,dist_zero_right,norm_smul,sphere_unit_norm,Real.norm_eq_abs,abs_of_pos hs',hS]
      simp_rw [indicator_of_notMem (hm _),integral_zero]
      exact le_rfl

end
end R356.Actual

end

/-! ## R356.ActualStrongPointwise -/

@[expose] public section
namespace R356.Actual
open R248.Actual MeasureTheory Set Filter Finset Metric
open scoped Topology RealInnerProductSpace InnerProductSpace ENNReal
noncomputable section
set_option maxHeartbeats 2400000

def ballTest (d:ℕ):Space d→ℝ:=(closedBall 0 1).indicator (fun _=>1)

def ballConv {d:ℕ} {ι:Type*} [Fintype ι] (k:ℕ) (P:ι→Space d→ℝ) (x:Space d):EuclideanSpace ℝ ι:=
  ∫ y in closedBall (0:Space d) 1,higherKernel k P (x-y)

lemma ballTrunc_eq_conv {d:ℕ} {ι:Type*} [Fintype ι] (k:ℕ) (P:ι→Space d→ℝ)
    {x:Space d} {ε:ℝ} (hx:ε+1<‖x‖):
    higherTrunc k P (ballTest d) ε x=ballConv k P x:=by
  unfold higherTrunc ballConv ballTest
  rw [←integral_indicator measurableSet_closedBall]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro y
  by_cases h:y∈closedBall (0:Space d) 1
  · have hY:‖y‖≤1:=by simpa [mem_closedBall,dist_zero_right] using h
    have hN:‖x‖≤‖x-y‖+‖y‖:=by simpa using norm_add_le (x-y) y
    have hε:ε<‖x-y‖:=by linarith
    simp [indicator_of_mem h,indicator_of_mem (Set.mem_Ioi.mpr hε),one_smul]
  · simp [h]

lemma ballPV_eq_conv {d:ℕ} {ι:Type*} [Fintype ι] (k:ℕ) (P:ι→Space d→ℝ)
    {x:Space d} (hx:1<‖x‖):
    higherPV k P (ballTest d) x=ballConv k P x:=by
  unfold higherPV
  have hEq:(fun ε:ℝ=>higherTrunc k P (ballTest d) ε x)=ᶠ[𝓝[>] (0:ℝ)] (fun _=>ballConv k P x):=by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (sub_pos.mpr hx))] with ε hε
    exact ballTrunc_eq_conv k P (by have h:ε<‖x‖-1:=hε;linarith)
  exact (tendsto_const_nhds.congr' hEq.symm).limUnder_eq

lemma ballConv_integrable {d:ℕ} {ι:Type*} [Fintype ι] (k:ℕ) {P:ι→Space d→ℝ} (hP:∀ i,Continuous (P i))
    {x:Space d} (hx:1<‖x‖):
    IntegrableOn (fun y:Space d=>higherKernel k P (x-y)) (closedBall 0 1):=by
  apply ContinuousOn.integrableOn_compact (isCompact_closedBall _ _)
  intro y hy
  have hY:‖y‖≤1:=by simpa [mem_closedBall,dist_zero_right] using hy
  have hNZ:x-y≠0:=by
    intro h
    rw [sub_eq_zero.mp h] at hx
    linarith
  exact ((higherKernel_continuousAt k hP hNZ).comp ((continuous_const.sub continuous_id).continuousAt)).continuousWithinAt

lemma higherKernel_vector_polar {d k:ℕ} {ι:Type*} [Fintype ι] {P:ι→Space d→ℝ} (hP:∀ i,SphereHom k (P i))
    {r:ℝ} (hr:0<r) (v:UnitSphere d):
    higherKernel k P (r • v.1)=(R356.kernelConst d k/r^d) • polyVector P v.1:=by
  rw [higherKernel,polyVector_scale hP hr,smul_smul,norm_smul,Real.norm_eq_abs,abs_of_pos hr,sphere_unit_norm,mul_one,pow_add]
  congr 1
  field_simp [hr.ne'] <;> ring

/-- The actual vector convolution of the unit-ball test obeys the physical
zonal lower bound for every point outside a dimension-independent radius. -/
theorem ballConv_norm_lower {d k:ℕ} [Fact (0<d)] (hd:3≤d) (hk:0<k) {ι:Type*} [Fintype ι]
    (b:OrthonormalBasis ι ℝ (sphereHarmonicImage d k)) (x:Space d) (hx:strongRadius k≤‖x‖):
    R356.weakLowerBound d k/2*‖x‖^(-(d:ℝ))≤‖ballConv k (harmY b) x‖:=by
  let r:=‖x‖
  have hr:1<r:=(by norm_num : (1:ℝ)<3).trans_le ((strongRadius_ge_three k).trans hx)
  have hr0:0<r:=zero_lt_one.trans hr
  let u:UnitSphere d:=⟨r⁻¹ • x,mem_sphere_zero_iff_norm.mpr (by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr0),show ‖x‖=r from rfl,inv_mul_cancel₀ hr0.ne'])⟩
  have hX:x=r • u.1:=by dsimp [u];rw [smul_smul,mul_inv_cancel₀ hr0.ne',one_smul]
  let v:=polyVector (harmY b) u.1
  have hv:‖v‖=1:=actual_normalized_vector_norm (by omega) b u
  have hCore (y:Space d) (hy:y∈closedBall (0:Space d) 1):
      R356.kernelConst d k/2*‖x-y‖^(-(d:ℝ))≤⟪v,higherKernel k (harmY b) (x-y)⟫_ℝ:=by
    have hy':‖y‖≤1:=by simpa [mem_closedBall,dist_zero_right] using hy
    obtain ⟨w,he,hw⟩:=zonal_positive_ball (by omega:2≤d) hk b hx u hy'
    have hNorm:0<‖x-y‖:=by
      have H:=norm_add_le (x-y) y
      rw [sub_add_cancel] at H
      change 1<‖x‖ at hr
      linarith
    have hE:x-y=‖x-y‖ • w.1:=by rw [←hX] at he;exact he
    conv_rhs=>rw [hE,higherKernel_vector_polar (fun i=>(harmY_harmonic b i).1) hNorm,real_inner_smul_right]
    change _≤(R356.kernelConst d k/‖x-y‖^d)*zonalPoly b u w.1
    rw [Real.rpow_neg (norm_nonneg _),Real.rpow_natCast]
    calc
      _=(R356.kernelConst d k/‖x-y‖^d)*(1/2):=by ring
      _≤_:=mul_le_mul_of_nonneg_left hw (div_nonneg (R356.kernelConst_pos (by omega) hk).le (by positivity))
  have hInt:=ballConv_integrable k (fun i=>(harmY_harmonic b i).1.smooth.continuous) (show 1<‖x‖ from hr)
  have hInnerInt:IntegrableOn (fun y=>⟪v,higherKernel k (harmY b) (x-y)⟫_ℝ) (closedBall 0 1):=
    (innerSL ℝ v).integrable_comp hInt
  have hIntL:IntegrableOn (fun y:Space d=>R356.kernelConst d k/2*‖x-y‖^(-(d:ℝ))) (closedBall 0 1):=by
    rw [hX]
    exact ((inverse_power_contOn hr u).integrableOn_compact (isCompact_closedBall _ _)).const_mul _
  have hCompare:=setIntegral_mono_on hIntL hInnerInt measurableSet_closedBall hCore
  have hMean:=inverse_ball_mean_lower hd hr u
  letI:Nonempty (Fin d):=Fin.pos_iff_nonempty.mp (by omega)
  have hVol:volume.real (closedBall (0:Space d) 1)=R248.Actual.sphereArea d/d:=by
    rw [R248.Actual.sphereArea_eq]
    have hEq:volume (closedBall (0:Space d) 1)=volume (ball (0:Space d) 1):=by
      rw [EuclideanSpace.volume_closedBall,EuclideanSpace.volume_ball]
    unfold Measure.real
    rw [hEq]
    field_simp [show (d:ℝ)≠0 by positivity]
  calc
    _=(R356.kernelConst d k/2)*(volume.real (closedBall (0:Space d) 1)*r^(-(d:ℝ))):=by
      rw [hVol,←actual_kernel_const_area (by omega) hk]
      ring
    _≤(R356.kernelConst d k/2)*(∫ y in closedBall (0:Space d) 1,‖r • u.1-y‖^(-(d:ℝ))):=
      mul_le_mul_of_nonneg_left hMean (div_nonneg (R356.kernelConst_pos (by omega:0<d) hk).le (by norm_num))
    _=(∫ y in closedBall (0:Space d) 1,R356.kernelConst d k/2*‖x-y‖^(-(d:ℝ))):=by rw [integral_const_mul,←hX]
    _≤_:=hCompare
    _=⟪v,ballConv k (harmY b) x⟫_ℝ:=by
      unfold ballConv
      exact ((innerSL ℝ v).integral_comp_comm hInt)
    _≤|⟪v,ballConv k (harmY b) x⟫_ℝ|:=le_abs_self _
    _≤‖v‖*‖ballConv k (harmY b) x‖:=abs_real_inner_le_norm _ _
    _=_:=by rw [hv,one_mul]

end
end R356.Actual

end

/-! ## R356.ActualStrongArithmetic -/

@[expose] public section
open Real MeasureTheory
namespace R356
noncomputable section
theorem radial_Lp_integral {d : ℕ} (hd : 1 ≤ d) {p R : ℝ} (hp : 1 < p) (hR : 0 < R) :
    ∫ r in Set.Ioi R, r ^ ((d : ℝ) - 1 - (d : ℝ) * p) =
      R ^ (-(d : ℝ) * (p - 1)) / ((d : ℝ) * (p - 1)) := by
  have hexp : (d : ℝ) - 1 - (d : ℝ) * p < -1 := by
    have hd_pos : (0 : ℝ) < d := by positivity
    nlinarith
  rw [integral_Ioi_rpow_of_lt hexp hR]
  have heq1 : (d : ℝ) - 1 - (d : ℝ) * p + 1 = -(d : ℝ) * (p - 1) := by ring
  rw [heq1]
  have hd_pos : (0 : ℝ) < d := by positivity
  have hu_pos : 0 < p - 1 := by linarith
  field_simp [hd_pos.ne', hu_pos.ne']


theorem mul_log_ge_neg_exp_neg_one {u : ℝ} (hu : 0 < u) :
    -Real.exp (-1) ≤ u * Real.log u := by
  have he : 0 < Real.exp 1 := Real.exp_pos 1
  have h := Real.log_le_sub_one_of_pos (show 0 < (Real.exp 1 * u)⁻¹ by positivity)
  rw [Real.log_inv, Real.log_mul he.ne' hu.ne', Real.log_exp] at h
  have h1 : -Real.log u ≤ (Real.exp 1 * u)⁻¹ := by linarith
  have h2 : -u * Real.log u ≤ (Real.exp 1)⁻¹ := by
    calc -u * Real.log u = u * (-Real.log u) := by ring
      _ ≤ u * (Real.exp 1 * u)⁻¹ := mul_le_mul_of_nonneg_left h1 hu.le
      _ = (Real.exp 1)⁻¹ := by field_simp [hu.ne', he.ne'] <;> ring
  rw [Real.exp_neg]
  linarith

/-- Uniform lower bound on $u^{u/(1+u)}$ for $0 < u \le 1$:
$e^{-1/e} \le u^{u/(1+u)}$. -/
theorem rpow_u_div_one_add_u_lower {u : ℝ} (hu : 0 < u) (hu1 : u ≤ 1) :
    Real.exp (-Real.exp (-1)) ≤ u ^ (u / (1 + u)) := by
  rw [Real.rpow_def_of_pos hu]
  apply Real.exp_le_exp.mpr
  have hlog_nonpos : Real.log u ≤ 0 := Real.log_nonpos hu.le hu1
  have hfrac : u / (1 + u) ≤ u := by
    have h1 : 1 ≤ 1 + u := by linarith
    exact div_le_self hu.le h1
  calc -Real.exp (-1) ≤ u * Real.log u := mul_log_ge_neg_exp_neg_one hu
    _ ≤ (u / (1 + u)) * Real.log u := mul_le_mul_of_nonpos_right hfrac hlog_nonpos
    _ = Real.log u * (u / (1 + u)) := by ring

/-- **Proposition 5.1** (Strong $L^p$ lower bound as $p \downarrow 1$):
Fix $k \ge 1$ and $R_k > 2$. Suppose that for every $d \ge \max(2, k)$ and $p > 1$,
$\|T_d\|_{p \to p} \ge \frac{1}{2} D_{d,k} (p-1)^{-1/p} R_k^{-d(p-1)/p}$.
Then there exists $c_k > 0$ (independent of $p$) such that for every
$1 < p \le 1 + 1 / \max(2, k)$, there exists $d \ge \max(2, k)$ with
$$\|T_d\|_{p \to p} \ge c_k (p - 1)^{-k/2}.$$ -/
theorem strong_scalar_dimension_choice (k : ℕ) (hk : 1 ≤ k) {Rk : ℝ} (hRk : 2 < Rk) :
    ∃ ck > 0, ∀ (p : ℝ), 1 < p → p ≤ 1 + 1 / (max 2 k : ℝ) →
      ∃ d : ℕ, max 2 k ≤ d ∧ 3 ≤ d ∧
        ck * (p - 1) ^ (-(k : ℝ) / 2) ≤
          (1 / 2) * weakLowerBound d k * (p - 1) ^ (-(1 / p)) * Rk ^ (-(d : ℝ) * (p - 1) / p) := by
  obtain ⟨α, hα_pos, hα⟩ := weakLowerBound_ge_const_mul_rpow k hk
  let β : ℝ := min 1 ((3 : ℝ) ^ ((k : ℝ) / 2 - 1))
  have hβ_pos : 0 < β := by
    apply lt_min one_pos
    exact rpow_pos_of_pos (by norm_num) _
  let ck : ℝ := (1 / 2) * α * β * Real.exp (-Real.exp (-1)) * Rk^(-2:ℝ)
  have hRk_pos : 0 < Rk := by linarith
  have hck_pos : 0 < ck := by
    simp only [ck]
    positivity
  refine ⟨ck, hck_pos, fun p hp hp_le => ?_⟩
  let u : ℝ := p - 1
  have hu_pos : 0 < u := by simp [u]; linarith
  have hmax_pos : (0 : ℝ) < (max 2 k : ℝ) := by positivity
  have hmax_ge2 : (2 : ℝ) ≤ (max 2 k : ℝ) := by exact_mod_cast le_max_left 2 k
  have hu_le : u ≤ 1 / (max 2 k : ℝ) := by
    have : p - 1 ≤ 1 / (max 2 k : ℝ) := by linarith
    exact this
  have hu_le_half : u ≤ 1 / 2 := le_trans hu_le (one_div_le_one_div_of_le (by norm_num) hmax_ge2)
  have hu_le1 : u ≤ 1 := le_trans hu_le_half (by norm_num)
  let d : ℕ := Nat.ceil (1 / u)+1
  have hd_ge_inv : 1 / u ≤ (d : ℝ) := (Nat.le_ceil _).trans (by unfold d;push_cast;linarith)
  have hd_lt_inv1 : (d : ℝ) < 1 / u + 2 := by unfold d;push_cast;linarith [Nat.ceil_lt_add_one (show 0≤1/u by positivity)]
  have hd_ge_max : max 2 k ≤ d := by
    have h1 : (max 2 k : ℝ) ≤ 1 / u := by
      rw [le_div_iff₀ hu_pos]
      have := mul_le_mul_of_nonneg_right hu_le hmax_pos.le
      rw [one_div_mul_cancel hmax_pos.ne'] at this
      linarith
    have h2 : (max 2 k : ℝ) ≤ (d : ℝ) := le_trans h1 hd_ge_inv
    exact_mod_cast h2
  have hd3:3≤d:=by
    unfold d
    have h2:(2:ℝ)≤1/u:=(le_div_iff₀ hu_pos).mpr (by have H:=mul_le_mul_of_nonneg_left hu_le_half (show (0:ℝ)≤2 by norm_num);norm_num at H;exact H)
    have h3:2≤Nat.ceil (1/u):=by exact_mod_cast (h2.trans (Nat.le_ceil _))
    omega
  refine ⟨d, hd_ge_max,hd3, ?_⟩
  have hd_ge2 : 2 ≤ d := le_trans (le_max_left 2 k) hd_ge_max
  have hdu_ge1 : 1 ≤ (d : ℝ) * u := by
    have := mul_le_mul_of_nonneg_right hd_ge_inv hu_pos.le
    rw [one_div_mul_cancel hu_pos.ne'] at this
    exact this
  have hdu_le_p : (d : ℝ) * u ≤ 2*p := by
    have h1 : (d : ℝ) * u < (1 / u + 2) * u := by gcongr
    have h2 : (1 / u + 2) * u = 1 + 2*u := by field_simp [hu_pos.ne']
    simp only [u] at h1 h2 ⊢
    linarith
  have hd_le_2inv : (d : ℝ) ≤ 3 * u⁻¹ := by
    have : (1 : ℝ) ≤ 1 / u := (one_le_div hu_pos).mpr hu_le1
    rw [one_div] at hd_lt_inv1 this
    linarith
  -- Step 1: Rk^{-du/p} ≥ Rk^{-1}
  have hR_bound : Rk^(-2:ℝ) ≤ Rk ^ (-(d : ℝ) * u / p) := by
    have hp_pos : 0 < p := by linarith
    have hexp : -2 ≤ -(d : ℝ) * u / p := by
      rw [le_div_iff₀ hp_pos]; linarith
    calc Rk^(-2:ℝ) = Rk ^ (-2 : ℝ) := rfl
      _ ≤ Rk ^ (-(d : ℝ) * u / p) := rpow_le_rpow_of_exponent_le (by linarith) hexp
  -- Step 2: u^{-1/p} = u^{-1} * u^{u/(1+u)} ≥ e^{-1/e} * u^{-1}
  have hu_pow_bound : Real.exp (-Real.exp (-1)) * u⁻¹ ≤ u ^ (-(1 / p)) := by
    have heq : u ^ (-(1 / p)) = u ^ (u / (1 + u)) * u⁻¹ := by
      rw [← rpow_neg_one u, ← rpow_add hu_pos]
      congr 1
      have hp_eq : p = 1 + u := by simp [u]
      rw [hp_eq]
      field_simp [show (1 : ℝ) + u ≠ 0 by linarith] <;> ring
    rw [heq]
    exact mul_le_mul_of_nonneg_right (rpow_u_div_one_add_u_lower hu_pos hu_le1) (by positivity)
  -- Step 3: d^{k/2 - 1} ≥ β * u^{1 - k/2}
  have hd_pow_bound : β * u ^ (1 - (k : ℝ) / 2) ≤ (d : ℝ) ^ ((k : ℝ) / 2 - 1) := by
    by_cases hexp : 0 ≤ (k : ℝ) / 2 - 1
    · have h1 : β ≤ 1 := min_le_left _ _
      have h2 : (u⁻¹) ^ ((k : ℝ) / 2 - 1) ≤ (d : ℝ) ^ ((k : ℝ) / 2 - 1) := by
        apply rpow_le_rpow (by positivity) (by rwa [← one_div]) hexp
      have h3 : (u⁻¹) ^ ((k : ℝ) / 2 - 1) = u ^ (1 - (k : ℝ) / 2) := by
        rw [inv_rpow hu_pos.le, ← rpow_neg hu_pos.le]
        congr 1; ring
      rw [h3] at h2
      calc β * u ^ (1 - (k : ℝ) / 2) ≤ 1 * u ^ (1 - (k : ℝ) / 2) := by gcongr
        _ = u ^ (1 - (k : ℝ) / 2) := one_mul _
        _ ≤ (d : ℝ) ^ ((k : ℝ) / 2 - 1) := h2
    · push_neg at hexp
      have h1 : β ≤ (3 : ℝ) ^ ((k : ℝ) / 2 - 1) := min_le_right _ _
      have h2 : (3 * u⁻¹) ^ ((k : ℝ) / 2 - 1) ≤ (d : ℝ) ^ ((k : ℝ) / 2 - 1) :=
        rpow_le_rpow_of_nonpos (by positivity) hd_le_2inv hexp.le
      have h3 : (3 * u⁻¹) ^ ((k : ℝ) / 2 - 1) =
          (3 : ℝ) ^ ((k : ℝ) / 2 - 1) * u ^ (1 - (k : ℝ) / 2) := by
        rw [mul_rpow (by norm_num) (by positivity), inv_rpow hu_pos.le, ← rpow_neg hu_pos.le]
        congr 2; ring
      rw [h3] at h2
      calc β * u ^ (1 - (k : ℝ) / 2)
          ≤ (3 : ℝ) ^ ((k : ℝ) / 2 - 1) * u ^ (1 - (k : ℝ) / 2) := by gcongr
        _ ≤ (d : ℝ) ^ ((k : ℝ) / 2 - 1) := h2
  -- Step 4: D_{d,k} ≥ α * d^{k/2 - 1} ≥ α * β * u^{1 - k/2}
  have hD_bound : α * β * u ^ (1 - (k : ℝ) / 2) ≤ weakLowerBound d k := by
    calc α * β * u ^ (1 - (k : ℝ) / 2)
        = α * (β * u ^ (1 - (k : ℝ) / 2)) := by ring
      _ ≤ α * (d : ℝ) ^ ((k : ℝ) / 2 - 1) := by gcongr
      _ ≤ weakLowerBound d k := hα d hd_ge2
  -- Combine all factors
  have hu_comb : u ^ (-(k : ℝ) / 2) = u ^ (1 - (k : ℝ) / 2) * u⁻¹ := by
    rw [← rpow_neg_one u, ← rpow_add hu_pos]
    congr 1; ring
  have hD_nonneg : 0 ≤ weakLowerBound d k := (weakLowerBound_pos (by omega) hk).le
  have hup_nonneg : 0 ≤ u ^ (-(1 / p)) := (rpow_pos_of_pos hu_pos _).le
  calc ck * u ^ (-(k : ℝ) / 2)
      = (1 / 2) * (α * β * u ^ (1 - (k : ℝ) / 2)) *
          (Real.exp (-Real.exp (-1)) * u⁻¹) * Rk^(-2:ℝ) := by
        simp only [ck, hu_comb]; ring
    _ ≤ (1 / 2) * weakLowerBound d k * u ^ (-(1 / p)) * Rk ^ (-(d : ℝ) * u / p) := by
        apply mul_le_mul _ hR_bound (by positivity) (by positivity)
        apply mul_le_mul _ hu_pow_bound (by positivity) (by positivity)
        exact mul_le_mul_of_nonneg_left hD_bound (by norm_num)


end
end R356

end

/-! ## R356.ActualStrongEnergy -/

@[expose] public section
namespace R356.Actual
open R248.Actual MeasureTheory Set Filter Finset Metric
open scoped Topology ENNReal RealInnerProductSpace InnerProductSpace
noncomputable section
set_option maxHeartbeats 2800000

def strongRadialTail (d:ℕ) (p R:ℝ) (x:Space d):ℝ:=
  (Ioi R).indicator (fun r=>r^(-(d:ℝ)*p)) ‖x‖

theorem strongRadialTail_integrable {d:ℕ} (hd:0<d) {p R:ℝ} (hp:1<p) (hR:0<R):
    Integrable (strongRadialTail d p R):=by
  let g:ℝ→ℝ:=(Ioi R).indicator (fun r=>r^(-(d:ℝ)*p))
  have hExp:(d:ℝ)-1-(d:ℝ)*p< -1:=by nlinarith [show 0<(d:ℝ) by positivity]
  have hI:IntegrableOn ((Ioi R).indicator (fun r=>r^((d:ℝ)-1-(d:ℝ)*p))) (Ioi 0):=by
    rw [←integrable_indicator_iff measurableSet_Ioi,indicator_indicator,inter_eq_right.mpr (Ioi_subset_Ioi hR.le),integrable_indicator_iff measurableSet_Ioi]
    exact integrableOn_Ioi_rpow_of_lt hExp hR
  apply radial_integrable hd (g:=g) ((measurable_id.pow_const _).indicator measurableSet_Ioi)
  apply hI.congr
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  by_cases h:r∈Ioi R
  · simp only [g,indicator_of_mem h]
    rw [←Real.rpow_natCast,←Real.rpow_add hr,Nat.cast_sub (by omega:1≤d)]
    push_cast
    congr 1;ring
  · simp [g,indicator_of_notMem h]

theorem strongRadialTail_integral {d:ℕ} (hd:0<d) {p R:ℝ} (hp:1<p) (hR:0<R):
    ∫ x:Space d,strongRadialTail d p R x =
      R248.Actual.sphereArea d*(R^(-(d:ℝ)*(p-1))/((d:ℝ)*(p-1))):=by
  rw [sphere_polar_integral_radial_first hd (strongRadialTail_integrable hd hp hR)]
  have hE:(∫ r in Ioi (0:ℝ),r^(d-1)*∫ u:UnitSphere d,strongRadialTail d p R (r • u.1) ∂sphereSurface d)=
      ∫ r in Ioi (0:ℝ),R248.Actual.sphereArea d*((Ioi R).indicator (fun t=>t^((d:ℝ)-1-(d:ℝ)*p)) r):=by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro r hr
    have hr':0<r:=hr
    change r^(d-1)*(∫ u:UnitSphere d,strongRadialTail d p R (r • u.1) ∂sphereSurface d)=_
    simp_rw [strongRadialTail,norm_smul,Real.norm_eq_abs,abs_of_pos hr',sphere_unit_norm,mul_one,integral_const,smul_eq_mul]
    by_cases h:r∈Ioi R
    · rw [indicator_of_mem h,indicator_of_mem h,←mul_assoc,mul_comm (r^(d-1)),mul_assoc,
        ←Real.rpow_natCast,←Real.rpow_add hr',Nat.cast_sub (by omega:1≤d)]
      push_cast
      congr 2;ring
    · simp [indicator_of_notMem h]
  rw [hE,integral_const_mul,integral_indicator measurableSet_Ioi,Measure.restrict_restrict measurableSet_Ioi,
    inter_eq_left.mpr (Ioi_subset_Ioi hR.le),R356.radial_Lp_integral hd hp hR]

lemma ballVolumeReal_eq {d:ℕ} (hd:0<d):
    volume.real (closedBall (0:Space d) 1)=R248.Actual.sphereArea d/d:=by
  letI:Nonempty (Fin d):=Fin.pos_iff_nonempty.mp hd
  rw [R248.Actual.sphereArea_eq]
  have hEq:volume (closedBall (0:Space d) 1)=volume (ball (0:Space d) 1):=by
    rw [EuclideanSpace.volume_closedBall,EuclideanSpace.volume_ball]
  unfold Measure.real
  rw [hEq]
  field_simp [show (d:ℝ)≠0 by positivity]

/-- The actual Lp output energy of the unit-ball input is at least the
claimed radial expression for each of V, M, and the separate maximal
operator. The pointwise receiver is supplied by the actual convolution. -/
theorem fixedDim_strong_energy {d k:ℕ} [Fact (0<d)] (hd:3≤d) (hk:0<k)
    {ι:Type*} [Fintype ι] (b:OrthonormalBasis ι ℝ (sphereHarmonicImage d k))
    {p:ℝ} (hp:1<p) (T:(Space d→ℝ)→Space d→ℝ≥0∞)
    (hT:∀ x, strongRadius k≤‖x‖→ENNReal.ofReal ‖ballConv k (harmY b) x‖≤T (ballTest d) x):
    ENNReal.ofReal ((R356.weakLowerBound d k/2)^p*volume.real (closedBall (0:Space d) 1)*
      (strongRadius k)^(-(d:ℝ)*(p-1))/(p-1))≤∫⁻ x,T (ballTest d) x^p:=by
  have hC:0<R356.weakLowerBound d k/2:=div_pos (R356.weakLowerBound_pos (by omega:1≤d) hk) (by norm_num)
  have hp0:0<p:=zero_lt_one.trans hp
  have hInt:Integrable (fun x:Space d=>(R356.weakLowerBound d k/2)^p*strongRadialTail d p (strongRadius k) x):=
    (strongRadialTail_integrable Fact.out hp (strongRadius_pos k)).const_mul _
  have hNN:∀ x:Space d,0≤(R356.weakLowerBound d k/2)^p*strongRadialTail d p (strongRadius k) x:=by
    intro x;apply mul_nonneg (Real.rpow_nonneg hC.le _)
    unfold strongRadialTail
    exact indicator_nonneg (fun t ht=>Real.rpow_nonneg (le_of_lt ((strongRadius_pos k).trans ht)) _) _
  have hEq:((R356.weakLowerBound d k/2)^p*volume.real (closedBall (0:Space d) 1)*
      (strongRadius k)^(-(d:ℝ)*(p-1))/(p-1))=
      ∫ x:Space d,(R356.weakLowerBound d k/2)^p*strongRadialTail d p (strongRadius k) x:=by
    rw [integral_const_mul,strongRadialTail_integral Fact.out hp (strongRadius_pos k),ballVolumeReal_eq Fact.out]
    field_simp [show (d:ℝ)≠0 by positivity,sub_ne_zero.mpr hp.ne'] <;> ring
  rw [hEq,ofReal_integral_eq_lintegral_ofReal hInt (Eventually.of_forall hNN)]
  apply lintegral_mono
  intro x
  by_cases hx:strongRadius k<‖x‖
  · have h:=ballConv_norm_lower hd hk b x hx.le
    have hE:ENNReal.ofReal (R356.weakLowerBound d k/2*‖x‖^(-(d:ℝ)))≤T (ballTest d) x:=
      (ENNReal.ofReal_le_ofReal h).trans (hT x hx.le)
    have hpE:=ENNReal.rpow_le_rpow hE hp0.le
    rw [ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hC.le (Real.rpow_nonneg (norm_nonneg _) _)) hp0.le,
      Real.mul_rpow hC.le (Real.rpow_nonneg (norm_nonneg _) _),←Real.rpow_mul (norm_nonneg _)] at hpE
    simpa [strongRadialTail,indicator_of_mem (Set.mem_Ioi.mpr hx)] using hpE
  · simp [strongRadialTail,indicator_of_notMem (show ‖x‖∉Ioi (strongRadius k) from hx)]

lemma ballConv_le_all {d k:ℕ} [Fact (0<d)] (hd:3≤d) (hk:0<k) {ι:Type*} [Fintype ι]
    (b:OrthonormalBasis ι ℝ (sphereHarmonicImage d k)) (x:Space d) (hx:strongRadius k≤‖x‖):
    ENNReal.ofReal ‖ballConv k (harmY b) x‖≤higherV k (harmY b) (ballTest d) x ∧
    ENNReal.ofReal ‖ballConv k (harmY b) x‖≤higherM k (harmY b) (ballTest d) x ∧
    ENNReal.ofReal ‖ballConv k (harmY b) x‖≤higherSep k (harmY b) (ballTest d) x:=by
  have hR:1<‖x‖:=(by norm_num : (1:ℝ)<3).trans_le ((strongRadius_ge_three k).trans hx)
  have hV:ENNReal.ofReal ‖ballConv k (harmY b) x‖=higherV k (harmY b) (ballTest d) x:=by
    rw [higherV,ballPV_eq_conv _ _ hR]
  have hM:ENNReal.ofReal ‖ballConv k (harmY b) x‖≤higherM k (harmY b) (ballTest d) x:=by
    let ε:ℝ:=(‖x‖-1)/2
    rw [←ballTrunc_eq_conv k (harmY b) (x:=x) (ε:=ε) (by unfold ε;linarith)]
    exact higherM_ge_trunc k (harmY b) (ballTest d) (by unfold ε;linarith) x
  exact ⟨hV.le,hM,hM.trans (higherM_le_sep k (harmY b) (ballTest d) x)⟩

lemma fixedDim_strong_root (p D R B d:ℝ) (hp:1<p) (hD:0<D) (hR:0<R) (hB:0≤B):
    ((ENNReal.ofReal ((D/2)^p*B*R^(-d*(p-1))/(p-1)))^(1/p:ℝ))=
      ENNReal.ofReal ((1/2)*D*(p-1)^(-(1/p))*R^(-d*(p-1)/p))*ENNReal.ofReal B^(1/p:ℝ):=by
  have hp0:0<p:=zero_lt_one.trans hp
  have hu:0<p-1:=sub_pos.mpr hp
  rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity)]
  rw [ENNReal.ofReal_rpow_of_nonneg hB (by positivity),←ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [Real.div_rpow (by positivity) hu.le,Real.mul_rpow (by positivity) (by positivity),
    Real.mul_rpow (by positivity) hB,←Real.rpow_mul (by positivity),←Real.rpow_mul hR.le,
    show p*(1/p)=1 by field_simp [hp0.ne'],Real.rpow_one,
    show -d*(p-1)*(1/p)=-d*(p-1)/p by ring,Real.rpow_neg hu.le]
  ring

/-- Proposition 5.1 as a concrete actual test-function norm inequality.
The denominator is the true Lp norm of the unit-ball indicator
(volume to the power 1/p). Each output is the exact physical operator. -/
theorem paper_proposition_5_1 (k:ℕ) (hk:0<k):
    ∃ c>0,∀ p:ℝ,1<p→p≤1+1/(max 2 k:ℝ)→
      ∃ d:ℕ,max 2 k≤d ∧ ∃ (hd:3≤d),∀ (ι:Type) [Fintype ι]
        (b:letI:Fact (0<d):=⟨by omega⟩;OrthonormalBasis ι ℝ (sphereHarmonicImage d k)),
        letI:Fact (0<d):=⟨by omega⟩
        let Q:=ENNReal.ofReal (c*(p-1)^(-(k:ℝ)/2))*((volume (closedBall (0:Space d) 1))^(1/p:ℝ))
        Q≤(∫⁻ x,higherV k (harmY b) (ballTest d) x^p)^(1/p:ℝ) ∧
        Q≤(∫⁻ x,higherM k (harmY b) (ballTest d) x^p)^(1/p:ℝ) ∧
        Q≤(∫⁻ x,higherSep k (harmY b) (ballTest d) x^p)^(1/p:ℝ):=by
  obtain ⟨c,hc,hChoose⟩:=R356.strong_scalar_dimension_choice k hk (Rk:=strongRadius k)
    ((by norm_num: (2:ℝ)<3).trans_le (strongRadius_ge_three k))
  refine ⟨c,hc,?_⟩
  intro p hp hpU
  obtain ⟨d,hdK,hd3,hD⟩:=hChoose p hp hpU
  refine ⟨d,hdK,hd3,?_⟩
  intro ι hι b
  letI:Fact (0<d):=⟨by omega⟩
  dsimp only
  have hVol:ENNReal.ofReal (volume.real (closedBall (0:Space d) 1))=volume (closedBall (0:Space d) 1):=
    ENNReal.ofReal_toReal (isCompact_closedBall _ _).measure_ne_top
  have hB:∀ T:(Space d→ℝ)→Space d→ℝ≥0∞,(∀ x,strongRadius k≤‖x‖→
      ENNReal.ofReal ‖ballConv k (harmY b) x‖≤T (ballTest d) x)→
      ENNReal.ofReal (c*(p-1)^(-(k:ℝ)/2))*volume (closedBall (0:Space d) 1)^(1/p:ℝ)≤
      (∫⁻ x,T (ballTest d) x^p)^(1/p:ℝ):=by
    intro T hT
    have hE:=ENNReal.rpow_le_rpow (fixedDim_strong_energy hd3 hk b hp T hT) (by positivity : (0:ℝ)≤1/p)
    rw [fixedDim_strong_root p _ _ _ _ hp (R356.weakLowerBound_pos (by omega:1≤d) hk)
      (strongRadius_pos k) (by positivity),hVol] at hE
    exact (mul_le_mul_left (ENNReal.ofReal_le_ofReal hD) _).trans hE
  exact ⟨hB _ (fun x hx=>(ballConv_le_all hd3 hk b x hx).1),
    hB _ (fun x hx=>(ballConv_le_all hd3 hk b x hx).2.1),
    hB _ (fun x hx=>(ballConv_le_all hd3 hk b x hx).2.2)⟩

-- Auxiliary axiom audit in scripts/auxiliary.json
end
end R356.Actual

end
