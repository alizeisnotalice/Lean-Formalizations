module

public import R248.ActualSphereFluxIdentity
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Integrals.Log
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.Topology.ContinuousMap.StoneWeierstrass
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.InnerProductSpace.l2Space

/-! ## R248.ActualSphereFluxLimit -/

@[expose] public section
namespace R248.Actual
open MeasureTheory Set Metric Filter
open scoped RealInnerProductSpace InnerProductSpace Topology ENNReal
noncomputable section

def fluxEps (n:ℕ):ℝ:=1/((n:ℝ)+1)
lemma fluxEps_pos (n:ℕ):0<fluxEps n:=by unfold fluxEps;positivity
lemma fluxEps_le_one (n:ℕ):fluxEps n≤1:=by
  unfold fluxEps
  rw [div_le_one (by positivity)]
  linarith [Nat.cast_nonneg (α:=ℝ) n]
lemma fluxEps_tendsto : Tendsto fluxEps atTop (𝓝 0) := by
  have h := (tendsto_const_div_atTop_nhds_zero_nat (1:ℝ)).comp (tendsto_add_atTop_nat 1)
  have he : fluxEps = (fun n : ℕ => (1:ℝ) / (n+1:ℕ)) := by
    funext n
    simp [fluxEps,Nat.cast_add]
  rw [he]
  exact h

/-- Actual cutoff volume integral converges to the genuine closed-ball integral,
with an integrable compact radial majorant. -/
lemma sphere_cut_volume_limit {d:ℕ} {R:ℝ} (hR:0<R) {F:Space d→Space d}
    (hF:ContDiff ℝ 1 F):
    Tendsto (fun n:ℕ=>∫ x,sphereCut R (fluxEps n) x*sphereDivergence F x) atTop
      (𝓝 (∫ x in closedBall (0:Space d) R,sphereDivergence F x)) := by
  let G:=sphereDivergence F
  let K:=closedBall (0:Space d) (Real.sqrt (R^2+1))
  have hGc:Continuous G:=sphereDivergence_cont hF
  rw [←integral_indicator measurableSet_closedBall]
  apply tendsto_integral_filter_of_dominated_convergence (K.indicator (fun x=>‖G x‖))
  · exact Eventually.of_forall (fun n=>
      ((sphereCut_contDiff R (fluxEps n) (n:=1)).continuous.mul hGc).aestronglyMeasurable)
  · apply Eventually.of_forall
    intro n
    apply Eventually.of_forall
    intro x
    by_cases hx:x∈K
    · rw [indicator_of_mem hx,norm_mul,Real.norm_of_nonneg (sphereCut_range R _ x).1]
      exact (mul_le_mul_of_nonneg_right (sphereCut_range R _ x).2 (norm_nonneg _)).trans_eq (one_mul _)
    · have hn : ¬‖x‖≤Real.sqrt (R^2+1):=fun h=>hx (by simpa [K,mem_closedBall,dist_zero_right] using h)
      have hnorm:Real.sqrt (R^2+1)<‖x‖:=lt_of_not_ge hn
      have hs : R^2+fluxEps n≤‖x‖^2 := by
        have hh:=(sq_lt_sq₀ (Real.sqrt_nonneg _) (norm_nonneg x)).mpr hnorm
        rw [Real.sq_sqrt (by positivity)] at hh
        linarith [fluxEps_le_one n]
      rw [sphereCut_zero (fluxEps_pos n) x hs,zero_mul,norm_zero,indicator_of_notMem hx]
  · rw [integrable_indicator_iff measurableSet_closedBall]
    exact hGc.norm.continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  · apply Eventually.of_forall
    intro x
    by_cases hx:‖x‖≤R
    · have h: x∈closedBall (0:Space d) R:=by simpa [mem_closedBall,dist_zero_right]
      rw [indicator_of_mem h]
      simp_rw [sphereCut_one hR (fluxEps_pos _) x hx,one_mul]
      exact tendsto_const_nhds
    · have h:x∉closedBall (0:Space d) R:=by
        intro hm
        exact hx (by simpa [mem_closedBall,dist_zero_right] using hm)
      rw [indicator_of_notMem h]
      have hgap:0<‖x‖^2-R^2:=by
        exact sub_pos.mpr ((sq_lt_sq₀ hR.le (norm_nonneg x)).mpr (lt_of_not_ge (show ¬‖x‖≤R from hx)))
      apply tendsto_const_nhds.congr'
      filter_upwards [fluxEps_tendsto.eventually_lt_const hgap] with n hn
      rw [sphereCut_zero (fluxEps_pos n) x (by linarith),zero_mul]

def fluxRadius (R ε t:ℝ):ℝ := Real.sqrt (R^2+ε*(1-t))
lemma fluxRadius_pos {R ε t:ℝ} (hR:0<R) (he:0<ε) (ht:t∈Icc 0 1):
    0<fluxRadius R ε t := Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg (sq_pos_of_pos hR) (mul_nonneg he.le (sub_nonneg.mpr ht.2)))
lemma fluxRadius_sq {R ε t:ℝ} (hR:0<R) (he:0<ε) (ht:t∈Icc 0 1):
    fluxRadius R ε t^2=R^2+ε*(1-t) := Real.sq_sqrt (add_nonneg (sq_nonneg _) (mul_nonneg he.le (sub_nonneg.mpr ht.2)))
lemma fluxRadius_image {R ε:ℝ} (hR:0<R) (he:0<ε):
    fluxRadius R ε '' Icc (0:ℝ) 1 = Icc R (Real.sqrt (R^2+ε)) := by
  ext r
  constructor
  · rintro ⟨t,ht,rfl⟩
    have hs:=fluxRadius_sq hR he ht
    have hp:=fluxRadius_pos hR he ht
    have hε:=mul_nonneg he.le (sub_nonneg.mpr ht.2)
    have hε' := mul_nonneg he.le ht.1
    constructor
    · exact (sq_le_sq₀ hR.le hp.le).mp (by linarith)
    · apply (sq_le_sq₀ hp.le (Real.sqrt_nonneg _)).mp
      rw [hs,Real.sq_sqrt (by positivity)]
      linarith
  · intro hr
    let t:ℝ:=(R^2+ε-r^2)/ε
    have hr0:=hR.trans_le hr.1
    have hs := (sq_le_sq₀ hr0.le (Real.sqrt_nonneg _)).mpr hr.2
    rw [Real.sq_sqrt (by positivity)] at hs
    have hs2: R^2≤r^2 := (sq_le_sq₀ hR.le hr0.le).mpr hr.1
    have ht : t∈Icc 0 1 := ⟨div_nonneg (by linarith) he.le,(div_le_one he).mpr (by linarith)⟩
    refine ⟨t,ht,?_⟩
    apply (sq_eq_sq₀ (fluxRadius_pos hR he ht).le hr0.le).mp
    rw [fluxRadius_sq hR he ht]
    unfold t
    field_simp
    ring
lemma fluxRadius_inj {R ε:ℝ} (hR:0<R) (he:0<ε):
    InjOn (fluxRadius R ε) (Icc 0 1) := by
  intro t ht s hs h
  have h1:=fluxRadius_sq hR he ht
  have h2:=fluxRadius_sq hR he hs
  rw [h] at h1
  have heq : ε*(s-t)=0:=by linarith
  exact sub_eq_zero.mp (eq_zero_or_eq_zero_of_mul_eq_zero heq |>.resolve_left he.ne') |>.symm
lemma fluxRadius_deriv {R ε:ℝ} (hR:0<R) (he:0<ε) {t:ℝ} (ht:t∈Icc 0 1):
    HasDerivAt (fluxRadius R ε) (-ε/(2*fluxRadius R ε t)) t := by
  unfold fluxRadius
  have harg := (hasDerivAt_const t (R^2)).add (((hasDerivAt_const t (1:ℝ)).sub (hasDerivAt_id t)).const_mul ε)
  simp only [id_eq,zero_sub,mul_neg,mul_one,zero_add] at harg
  have harg' : HasDerivAt (fun s:ℝ=>R^2+ε*(1-s)) (-ε) t := by
    convert harg using 1
    funext s
    rfl
  convert harg'.sqrt (ne_of_gt (by nlinarith [mul_nonneg he.le (sub_nonneg.mpr ht.2)] : 0<R^2+ε*(1-t))) using 1 <;> ring

lemma sphere_flux_radius_substitution {d:ℕ} {R ε:ℝ} (hR:0<R) (he:0<ε) (F:Space d→Space d):
    (∫ r in Ioi (0:ℝ), (2*r/ε)*deriv Real.smoothTransition ((R^2+ε-r^2)/ε)*
        (r^(d-1)*sphereFluxAngular F r)) =
      ∫ t in Icc (0:ℝ) 1, deriv Real.smoothTransition t*
        (fluxRadius R ε t^(d-1)*sphereFluxAngular F (fluxRadius R ε t)) := by
  let f:ℝ→ℝ:=fun r=>(2*r/ε)*deriv Real.smoothTransition ((R^2+ε-r^2)/ε)*
        (r^(d-1)*sphereFluxAngular F r)
  have hrest : (∫ r in Ioi (0:ℝ),f r)=∫ r in Icc R (Real.sqrt (R^2+ε)),f r := by
    rw [←integral_indicator measurableSet_Ioi,←integral_indicator measurableSet_Icc]
    apply integral_congr_ae
    apply Eventually.of_forall
    intro r
    by_cases hr:r∈Icc R (Real.sqrt (R^2+ε))
    · rw [indicator_of_mem hr,indicator_of_mem (show r∈Ioi 0 from hR.trans_le hr.1)]
    · rw [indicator_of_notMem hr]
      by_cases hr0:0<r
      · rw [indicator_of_mem (show r∈Ioi 0 from hr0)]
        have hn : r<R ∨ Real.sqrt (R^2+ε)<r := by
          simpa only [mem_Icc,not_and_or,not_le] using hr
        rcases hn with h1|h2
        · unfold f
          rw [smoothTransition_deriv_zero_of_gt (by
            rw [lt_div_iff₀ he,one_mul]
            have h: r^2<R^2 := (sq_lt_sq₀ hr0.le hR.le).mpr h1
            linarith),mul_zero,zero_mul]
        · unfold f
          rw [smoothTransition_deriv_zero_of_lt (by
            apply div_neg_of_neg_of_pos _ he
            have h: Real.sqrt (R^2+ε)^2<r^2 := (sq_lt_sq₀ (Real.sqrt_nonneg _) hr0.le).mpr h2
            rw [Real.sq_sqrt (by positivity)] at h
            linarith),mul_zero,zero_mul]
      · exact indicator_of_notMem (show r∉Ioi 0 from hr0) _
  change (∫ r in Ioi (0:ℝ),f r)=_
  rw [hrest,←fluxRadius_image hR he,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Icc
      (fun t ht=>(fluxRadius_deriv hR he ht).hasDerivWithinAt) (fluxRadius_inj hR he)]
  apply setIntegral_congr_fun measurableSet_Icc
  intro t ht
  have hr:=fluxRadius_pos hR he ht
  unfold f
  simp only [smul_eq_mul,abs_div,abs_neg,abs_of_pos he,abs_of_pos (mul_pos (by norm_num:0<(2:ℝ)) hr)]
  rw [fluxRadius_sq hR he ht,show (R^2+ε-(R^2+ε*(1-t)))/ε=t by field_simp;ring]
  field_simp [he.ne',hr.ne'] <;> ring

lemma sphere_flux_angular_limit {d:ℕ} {R:ℝ} (hR:0<R) {F:Space d→Space d}
    (hF:Continuous F) :
    Tendsto (fun n:ℕ=>∫ t in Icc (0:ℝ) 1,deriv Real.smoothTransition t*
      (fluxRadius R (fluxEps n) t^(d-1)*sphereFluxAngular F (fluxRadius R (fluxEps n) t))) atTop
      (𝓝 (R^(d-1)*sphereFluxAngular F R)) := by
  let G : ℝ→ℝ := fun r=>r^(d-1)*sphereFluxAngular F r
  have hGc:Continuous G:= (continuous_id.pow _).mul (sphereFluxAngular_cont hF)
  have htarget : (∫ t in Icc (0:ℝ) 1, deriv Real.smoothTransition t*G R)=G R := by
    rw [integral_mul_const,setIntegral_congr_set Ioc_ae_eq_Icc.symm,←intervalIntegral.integral_of_le (by norm_num:0≤(1:ℝ))]
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht=>((Real.smoothTransition.contDiff (n:=1)).differentiable (by norm_num) t).hasDerivAt)
      (smoothTransition_deriv_cont.intervalIntegrable 0 1)
    rw [h,Real.smoothTransition.one,Real.smoothTransition.zero,sub_zero,one_mul]
  change Tendsto (fun n:ℕ=>∫ t in Icc (0:ℝ) 1,deriv Real.smoothTransition t*G (fluxRadius R (fluxEps n) t)) _ (𝓝 (G R))
  rw [←htarget]
  obtain ⟨M,hM⟩:=(isCompact_Icc (a:=R) (b:=Real.sqrt (R^2+1))).exists_bound_of_continuousOn hGc.continuousOn
  have hRmem:R∈Icc R (Real.sqrt (R^2+1)):=⟨le_rfl,by
    apply (sq_le_sq₀ hR.le (Real.sqrt_nonneg _)).mp
    rw [Real.sq_sqrt (by positivity)];linarith⟩
  apply tendsto_integral_filter_of_dominated_convergence (fun t=>‖deriv Real.smoothTransition t‖*M)
  · exact Eventually.of_forall (fun n=> (smoothTransition_deriv_cont.mul
      (hGc.comp (Real.continuous_sqrt.comp (continuous_const.add (continuous_const.mul (continuous_const.sub continuous_id)))))).aestronglyMeasurable)
  · apply Eventually.of_forall
    intro n
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    have hr := fluxRadius_pos hR (fluxEps_pos n) ht
    have hrSq := fluxRadius_sq hR (fluxEps_pos n) ht
    have hmem:fluxRadius R (fluxEps n) t∈Icc R (Real.sqrt (R^2+1)) := by
      constructor
      · apply (sq_le_sq₀ hR.le hr.le).mp
        rw [hrSq]
        exact le_add_of_nonneg_right (mul_nonneg (fluxEps_pos n).le (sub_nonneg.mpr ht.2))
      · apply (sq_le_sq₀ hr.le (Real.sqrt_nonneg _)).mp
        rw [hrSq,Real.sq_sqrt (by positivity)]
        have h1 : fluxEps n*(1-t)≤1:=mul_le_one₀ (fluxEps_le_one n) (sub_nonneg.mpr ht.2) (by linarith [ht.1])
        linarith
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hM _ hmem) (norm_nonneg _)
  · exact (smoothTransition_deriv_cont.norm.mul continuous_const).continuousOn.integrableOn_compact isCompact_Icc
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    have hr : Tendsto (fun n:ℕ=>fluxRadius R (fluxEps n) t) atTop (𝓝 R) := by
      unfold fluxRadius
      have hh : Tendsto (fun n:ℕ=>R^2+fluxEps n*(1-t)) atTop (𝓝 (R^2)) := by
        simpa using (tendsto_const_nhds (x:=R^2)).add (fluxEps_tendsto.mul_const (1-t))
      have h := (Real.continuous_sqrt.continuousAt (x:=R^2)).tendsto.comp hh
      simpa [Real.sqrt_sq hR.le,Function.comp_def] using h
    exact tendsto_const_nhds.mul (hGc.continuousAt.tendsto.comp hr)

/-- Actual divergence theorem on a true Euclidean ball, proved from global
compact-support IBP and polar cutoffs. No assumed spherical integration formula. -/
theorem sphere_ball_flux {d:ℕ} (hd:0<d) {R:ℝ} (hR:0<R) {F:Space d→Space d}
    (hF:ContDiff ℝ 1 F):
    (∫ x in ball (0:Space d) R,sphereDivergence F x) =
      R^(d-1)*sphereFluxAngular F R := by
  have h1:=sphere_cut_volume_limit hR hF
  have h2:=sphere_flux_angular_limit hR hF.continuous
  have heq (n:ℕ) :
      (∫ x,sphereCut R (fluxEps n) x*sphereDivergence F x) =
      ∫ t in Icc (0:ℝ) 1,deriv Real.smoothTransition t*
        (fluxRadius R (fluxEps n) t^(d-1)*sphereFluxAngular F (fluxRadius R (fluxEps n) t)) := by
    rw [sphere_cut_flux_identity R (fluxEps_pos n) hF,
      sphere_flux_polar hd R (fluxEps_pos n) hF.continuous,
      sphere_flux_radius_substitution hR (fluxEps_pos n)]
  simp_rw [heq] at h1
  have he:=tendsto_nhds_unique h1 h2
  rw [←he]
  apply setIntegral_congr_set
  letI : Nontrivial (Space d) := by
    haveI:Nonempty (Fin d):=Fin.pos_iff_nonempty.mp hd
    infer_instance
  exact ae_eq_of_subset_of_measure_ge ball_subset_closedBall (Measure.addHaar_closedBall_eq_addHaar_ball volume _ _).le measurableSet_ball.nullMeasurableSet (measure_closedBall_lt_top.ne)

-- Auxiliary axiom audit in scripts/auxiliary.json
end
end R248.Actual

end

/-! ## R248.ActualSphereFluxCenter -/

@[expose] public section
namespace R248.Actual
open MeasureTheory Set Metric Finset Filter
open scoped RealInnerProductSpace InnerProductSpace Topology
noncomputable section

lemma spherePartial_translate {d:ℕ} {f:Space d→ℝ} {a x:Space d}
    (hf:DifferentiableAt ℝ f (a+x)) (i:Fin d):
    spherePartial (fun y=>f (a+y)) i x=spherePartial f i (a+x) := by
  have h:=hf.hasFDerivAt.comp x ((hasFDerivAt_id x).const_add a)
  have hh:HasFDerivAt (fun y=>f (a+y)) ((fderiv ℝ f (a+x)).comp (ContinuousLinearMap.id ℝ (Space d))) x:=h
  unfold spherePartial
  rw [hh.fderiv]
  simp

lemma sphereDivergence_translate {d:ℕ} {F:Space d→Space d}
    (hF:ContDiff ℝ 1 F) (a x:Space d):
    sphereDivergence (fun y=>F (a+y)) x=sphereDivergence F (a+x) := by
  unfold sphereDivergence
  apply Finset.sum_congr rfl
  intro i hi
  exact spherePartial_translate (((sphere_coord_proj_contDiff i).comp hF).differentiable (by norm_num) (a+x)) i

lemma sphere_ball_integral_translate {d:ℕ} (a:Space d) (R:ℝ) (f:Space d→ℝ):
    (∫ x in ball (0:Space d) R,f (a+x))= ∫ x in ball a R,f x := by
  rw [←integral_indicator measurableSet_ball,←integral_indicator measurableSet_ball]
  rw [←integral_add_left_eq_self (fun x=> (ball a R).indicator f x) a]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro x
  have hx:a+x∈ball a R ↔ x∈ball (0:Space d) R := by simp [mem_ball,dist_eq_norm]
  change (ball (0:Space d) R).indicator (fun x=>f (a+x)) x=(ball a R).indicator f (a+x)
  by_cases hh:x∈ball (0:Space d) R
  · rw [indicator_of_mem hh,indicator_of_mem (hx.mpr hh)]
  · rw [indicator_of_notMem hh,indicator_of_notMem (fun h=>hh (hx.mp h))]

theorem sphere_ball_flux_center {d:ℕ} (hd:0<d) {R:ℝ} (hR:0<R) {F:Space d→Space d}
    (hF:ContDiff ℝ 1 F) (a:Space d):
    (∫ x in ball a R,sphereDivergence F x)=
      R^(d-1)*(∫ u:UnitSphere d, ⟪(u:Space d),F (a+R • (u:Space d))⟫_ℝ ∂sphereSurface d) := by
  rw [←sphere_ball_integral_translate a R (sphereDivergence F)]
  have hc : ContDiff ℝ 1 (fun y:Space d=>F (a+y)) := hF.comp (contDiff_const.add contDiff_id)
  have h:=sphere_ball_flux hd hR hc
  simp_rw [sphereDivergence_translate hF a] at h
  exact h

/-- Surface fluxes across two genuine nested balls agree whenever divergence
vanishes in their difference. No geometric integration premise is assumed. -/
theorem sphere_nested_flux {d:ℕ} (hd:0<d) {R δ:ℝ} (hR:0<R) (hδ:0<δ)
    {F:Space d→Space d} (hF:ContDiff ℝ 1 F) (a:Space d)
    (hsub:ball a δ⊆ball (0:Space d) R)
    (hzero:∀ x∈ball (0:Space d) R \ ball a δ,sphereDivergence F x=0) :
    R^(d-1)*sphereFluxAngular F R =
      δ^(d-1)*(∫ u:UnitSphere d,⟪(u:Space d),F (a+δ • (u:Space d))⟫_ℝ ∂sphereSurface d) := by
  rw [←sphere_ball_flux hd hR hF,←sphere_ball_flux_center hd hδ hF a]
  rw [←integral_indicator measurableSet_ball,←integral_indicator measurableSet_ball]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro x
  by_cases hb:x∈ball a δ
  · rw [indicator_of_mem (hsub hb),indicator_of_mem hb]
  · rw [indicator_of_notMem hb]
    by_cases hB:x∈ball (0:Space d) R
    · rw [indicator_of_mem hB,hzero x ⟨hB,hb⟩]
    · exact indicator_of_notMem hB _

-- Auxiliary axiom audit in scripts/auxiliary.json
end
end R248.Actual

end

/-! ## R248.ActualSphereGreenField -/

@[expose] public section
namespace R248.Actual
open Finset Filter Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

def sphereGreenField {d:ℕ} (h g:Space d→ℝ) (x:Space d):Space d :=
  h x • sphereGradient g x-g x • sphereGradient h x

lemma spherePartial_contDiffAt {d:ℕ} {f:Space d→ℝ} {x:Space d} {n m:WithTop ℕ∞}
    (hf:ContDiffAt ℝ n f x) (hm:m+1≤n) (i:Fin d):ContDiffAt ℝ m (spherePartial f i) x := by
  unfold spherePartial
  exact (hf.fderiv_right hm).clm_apply contDiffAt_const

lemma sphereGradient_contDiffAt {d:ℕ} {f:Space d→ℝ} {x:Space d} {n m:WithTop ℕ∞}
    (hf:ContDiffAt ℝ n f x) (hm:m+1≤n):
    ContDiffAt ℝ m (sphereGradient f) x := by
  unfold sphereGradient
  have hcoords : ContDiffAt ℝ m (fun y:Space d=>fun i:Fin d=>spherePartial f i y) x :=
    contDiffAt_pi.mpr (fun i=>spherePartial_contDiffAt hf hm i)
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _:Fin d=>ℝ)).symm.contDiff.contDiffAt.comp x hcoords

lemma sphereGreenField_contDiffAt {d:ℕ} {h g:Space d→ℝ} {x:Space d}
    (hh:ContDiffAt ℝ 2 h x) (hg:ContDiffAt ℝ 2 g x):
    ContDiffAt ℝ 1 (sphereGreenField h g) x := by
  unfold sphereGreenField
  exact ((hh.of_le (by norm_num:(1:WithTop ℕ∞)≤2)).smul (sphereGradient_contDiffAt hg (by norm_num))).sub
    ((hg.of_le (by norm_num:(1:WithTop ℕ∞)≤2)).smul (sphereGradient_contDiffAt hh (by norm_num)))

theorem sphereGreenField_divergence {d:ℕ} {h g:Space d→ℝ} {x:Space d}
    (hh:ContDiffAt ℝ 2 h x) (hg:ContDiffAt ℝ 2 g x):
    sphereDivergence (sphereGreenField h g) x =
      h x*sphereLaplacian g x-g x*sphereLaplacian h x := by
  unfold sphereDivergence sphereLaplacian
  rw [Finset.mul_sum,Finset.mul_sum,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  have hh0:=hh.differentiableAt (by norm_num)
  have hg0:=hg.differentiableAt (by norm_num)
  have hhp: DifferentiableAt ℝ (spherePartial h i) x :=
    (spherePartial_contDiffAt hh (show 1+1≤(2:WithTop ℕ∞) by norm_num) i).differentiableAt (by norm_num)
  have hgp: DifferentiableAt ℝ (spherePartial g i) x :=
    (spherePartial_contDiffAt hg (show 1+1≤(2:WithTop ℕ∞) by norm_num) i).differentiableAt (by norm_num)
  have he:(fun y=>sphereGreenField h g y i)=fun y=>h y*spherePartial g i y-g y*spherePartial h i y := by
    funext y
    rfl
  rw [he]
  have hsub:=spherePartial_sub (f:=fun y=>h y*spherePartial g i y)
    (g:=fun y=>g y*spherePartial h i y) (hh0.mul hgp) (hg0.mul hhp) i
  rw [hsub,spherePartial_mul hh0 hgp,spherePartial_mul hg0 hhp]
  ring

lemma sphereGreenField_flux {d:ℕ} (h g:Space d→ℝ) (x v:Space d):
    ⟪v,sphereGreenField h g x⟫_ℝ=
      h x*fderiv ℝ g x v-g x*fderiv ℝ h x v := by
  unfold sphereGreenField
  rw [inner_sub_right,real_inner_smul_right,real_inner_smul_right,
    sphere_fderiv_inner,sphere_fderiv_inner]
  rw [real_inner_comm (sphereGradient g x) v,real_inner_comm (sphereGradient h x) v]

-- Auxiliary axiom audit in scripts/auxiliary.json
end
end R248.Actual

end

/-! ## R248.ActualSphereLaplacianLinear -/

@[expose] public section
namespace R248.Actual
open Finset
noncomputable section

lemma spherePartial_contDiff_of_two {d:ℕ} {f:Space d→ℝ} (hf:ContDiff ℝ 2 f) (i:Fin d):
    ContDiff ℝ 1 (spherePartial f i) := by
  unfold spherePartial
  exact (hf.fderiv_right (by norm_num:1+1≤(2:WithTop ℕ∞))).clm_apply contDiff_const
lemma sphereLaplacian_sub {d:ℕ} {f g:Space d→ℝ} (hf:ContDiff ℝ 2 f) (hg:ContDiff ℝ 2 g) (x:Space d):
    sphereLaplacian (fun y=>f y-g y) x=sphereLaplacian f x-sphereLaplacian g x := by
  unfold sphereLaplacian
  rw [←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  have he : spherePartial (fun y=>f y-g y) i=fun y=>spherePartial f i y-spherePartial g i y :=
    funext (fun y=>spherePartial_sub (hf.differentiable (by norm_num) y) (hg.differentiable (by norm_num) y) i)
  rw [he,spherePartial_sub ((spherePartial_contDiff_of_two hf i).differentiable (by norm_num) x)
    ((spherePartial_contDiff_of_two hg i).differentiable (by norm_num) x)]
lemma sphereLaplacian_add {d:ℕ} {f g:Space d→ℝ} (hf:ContDiff ℝ 2 f) (hg:ContDiff ℝ 2 g) (x:Space d):
    sphereLaplacian (fun y=>f y+g y) x=sphereLaplacian f x+sphereLaplacian g x := by
  unfold sphereLaplacian
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  have he : spherePartial (fun y=>f y+g y) i=fun y=>spherePartial f i y+spherePartial g i y :=
    funext (fun y=>spherePartial_add (hf.differentiable (by norm_num) y) (hg.differentiable (by norm_num) y) i)
  rw [he,spherePartial_add ((spherePartial_contDiff_of_two hf i).differentiable (by norm_num) x)
    ((spherePartial_contDiff_of_two hg i).differentiable (by norm_num) x)]
lemma sphereLaplacian_const_mul {d:ℕ} {f:Space d→ℝ} (hf:ContDiff ℝ 2 f) (c:ℝ) (x:Space d):
    sphereLaplacian (fun y=>c*f y) x=c*sphereLaplacian f x := by
  unfold sphereLaplacian
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have he : spherePartial (fun y=>c*f y) i=fun y=>c*spherePartial f i y :=
    funext (fun y=>spherePartial_const_mul (hf.differentiable (by norm_num) y) c i)
  rw [he,spherePartial_const_mul ((spherePartial_contDiff_of_two hf i).differentiable (by norm_num) x)]

end
end R248.Actual

end

/-! ## R248.ActualSphereGreenRegular -/

@[expose] public section
namespace R248.Actual
open Set Filter MeasureTheory Metric
open scoped Topology RealInnerProductSpace InnerProductSpace
noncomputable section

def sphereGreenReg {d:ℕ} (ρ δ:ℝ) (v:UnitSphere d) (x:Space d):ℝ :=
  sphereRegPower (spherePole ρ v) (2-(d:ℝ)) δ x-
    ρ^(2-(d:ℝ))*sphereRegPower (sphereKelvinPole ρ v) (2-(d:ℝ)) (ρ⁻¹-1) x

lemma sphereGreenReg_contDiff {d:ℕ} {ρ δ:ℝ} (hρ:0<ρ) (hρ1:ρ<1) (hδ:0<δ)
    (v:UnitSphere d):ContDiff ℝ 2 (sphereGreenReg ρ δ v) := by
  have hgap:0<ρ⁻¹-1:=sub_pos.mpr ((one_lt_inv₀ hρ).mpr hρ1)
  exact (sphereRegPower_contDiff _ _ hδ 2).sub
    (contDiff_const.mul (sphereRegPower_contDiff _ _ hgap 2))

lemma sphereGreenReg_div_free {d:ℕ} {ρ δ:ℝ} (hρ:0<ρ) (hρ1:ρ<1) (hδ:0<δ)
    (v:UnitSphere d) {x:Space d} (hx:‖x‖<1) (ha:δ≤‖x-spherePole ρ v‖) :
    sphereLaplacian (sphereGreenReg ρ δ v) x=0 := by
  have hgap:0<ρ⁻¹-1:=sub_pos.mpr ((one_lt_inv₀ hρ).mpr hρ1)
  have hb: (ρ⁻¹-1)/2 < ‖x-sphereKelvinPole ρ v‖ := by
    have ht:=norm_sub_norm_le (sphereKelvinPole ρ v) x
    rw [norm_sub_rev,sphereKelvinPole_norm hρ] at ht
    linarith
  unfold sphereGreenReg
  rw [sphereLaplacian_sub (sphereRegPower_contDiff _ _ hδ 2)
      (contDiff_const.mul (sphereRegPower_contDiff _ _ hgap 2)),
    sphereLaplacian_const_mul (sphereRegPower_contDiff _ _ hgap 2),
    sphereRegFundamental_harmonic hδ (by linarith),sphereRegFundamental_harmonic hgap hb]
  ring

lemma sphereGreenReg_outer_eq {d:ℕ} {ρ δ:ℝ} (hρ:0<ρ) (hρ1:ρ<1) (hδ:0<δ)
    (hδ1:δ<1-ρ) (u v:UnitSphere d):
    sphereGreenReg ρ δ v =ᶠ[𝓝 u.1] sphereKelvinGreen ρ v := by
  have hgap:0<ρ⁻¹-1:=sub_pos.mpr ((one_lt_inv₀ hρ).mpr hρ1)
  have ha : δ/2<‖u.1-spherePole ρ v‖ := by
    have ht:=norm_sub_norm_le u.1 (spherePole ρ v)
    rw [sphere_unit_norm u,spherePole_norm hρ] at ht
    linarith
  have hb : (ρ⁻¹-1)/2<‖u.1-sphereKelvinPole ρ v‖ := by
    have ht:=norm_sub_norm_le (sphereKelvinPole ρ v) u.1
    rw [norm_sub_rev,sphere_unit_norm u,sphereKelvinPole_norm hρ] at ht
    linarith
  filter_upwards [sphereRegPower_eq_nhds (2-(d:ℝ)) hδ ha,
    sphereRegPower_eq_nhds (2-(d:ℝ)) hgap hb] with x h1 h2
  simp [sphereGreenReg,sphereKelvinGreen,h1,h2]

lemma sphereGreenReg_outer_flux {d:ℕ} {ρ δ:ℝ} (hρ:0<ρ) (hρ1:ρ<1) (hδ:0<δ)
    (hδ1:δ<1-ρ) (u v:UnitSphere d) (H:Space d→ℝ):
    ⟪u.1,sphereGreenField H (sphereGreenReg ρ δ v) u.1⟫_ℝ =
    (2-(d:ℝ))*H u.1*spherePoissonScalar d ρ ⟪u.1,v.1⟫_ℝ := by
  have he:=sphereGreenReg_outer_eq hρ hρ1 hδ hδ1 u v
  rw [sphereGreenField_flux,he.eq_of_nhds,he.fderiv_eq,
    sphereKelvinGreen_boundary_zero hρ hρ1,sphereKelvinGreen_normal_deriv hρ hρ1]
  ring

lemma sphereGreenReg_nested_flux {d:ℕ} (hd:0<d) {ρ δ:ℝ} (hρ:0<ρ) (hρ1:ρ<1)
    (hδ:0<δ) (hδ1:δ<1-ρ) (v:UnitSphere d) {H:Space d→ℝ} (hH:ContDiff ℝ 2 H)
    (hHL:∀ x,sphereLaplacian H x=0):
    (2-(d:ℝ))*(∫ u:UnitSphere d,H u.1*spherePoissonScalar d ρ ⟪u.1,v.1⟫_ℝ ∂sphereSurface d) =
      δ^(d-1)*(∫ u:UnitSphere d,⟪u.1,sphereGreenField H (sphereGreenReg ρ δ v)
        (spherePole ρ v+δ • u.1)⟫_ℝ ∂sphereSurface d) := by
  have hG:=sphereGreenReg_contDiff hρ hρ1 hδ v
  have hF:ContDiff ℝ 1 (sphereGreenField H (sphereGreenReg ρ δ v)) :=
    contDiff_iff_contDiffAt.mpr (fun _=>sphereGreenField_contDiffAt hH.contDiffAt hG.contDiffAt)
  have hsub:ball (spherePole ρ v) δ⊆ball (0:Space d) 1 := by
    intro x hx
    rw [mem_ball,dist_eq_norm] at hx
    rw [mem_ball,dist_zero_right]
    have ht:=norm_add_le (x-spherePole ρ v) (spherePole ρ v)
    rw [sub_add_cancel,spherePole_norm hρ] at ht
    linarith
  have hzero:∀ x∈ball (0:Space d) 1 \ ball (spherePole ρ v) δ,
      sphereDivergence (sphereGreenField H (sphereGreenReg ρ δ v)) x=0 := by
    intro x hx
    rw [sphereGreenField_divergence hH.contDiffAt hG.contDiffAt,hHL x]
    rw [sphereGreenReg_div_free hρ hρ1 hδ v
      (by simpa [mem_ball,dist_zero_right] using hx.1)
      (le_of_not_gt (by simpa [mem_ball,dist_eq_norm] using hx.2))]
    ring
  have h:=sphere_nested_flux hd zero_lt_one hδ hF (spherePole ρ v) hsub hzero
  rw [one_pow,one_mul] at h
  rw [←h]
  unfold sphereFluxAngular
  simp_rw [one_smul,sphereGreenReg_outer_flux hρ hρ1 hδ hδ1]
  simp_rw [mul_assoc,integral_const_mul]

-- Auxiliary axiom audit in scripts/auxiliary.json
end
end R248.Actual

end

/-! ## R248.ActualSphereParamIntegral -/

@[expose] public section
namespace R248.Actual
open MeasureTheory Set Metric Filter
open scoped Topology RealInnerProductSpace InnerProductSpace
noncomputable section

lemma sphereParamIntegral_cont {d:ℕ} {G:ℝ×UnitSphere d→ℝ} (hG:Continuous G):
    Continuous (fun r:ℝ=>∫ u:UnitSphere d,G (r,u) ∂sphereSurface d) := by
  letI : CompactSpace (UnitSphere d):=isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  apply continuous_iff_continuousAt.mpr
  intro r
  let K:Set (ℝ×UnitSphere d):=Icc (r-1) (r+1) ×ˢ univ
  have hK:IsCompact K:=isCompact_Icc.prod isCompact_univ
  obtain ⟨M,hM⟩:=hK.exists_bound_of_continuousOn hG.continuousOn
  apply tendsto_integral_filter_of_dominated_convergence (fun _=>M)
  · exact Eventually.of_forall (fun r=> (hG.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
  · filter_upwards [Icc_mem_nhds (by linarith: r-1<r) (by linarith : r<r+1)] with s hs
    exact Eventually.of_forall (fun u=>hM (s,u) ⟨hs,mem_univ _⟩)
  · exact integrable_const _
  · exact Eventually.of_forall (fun u=> (hG.comp (continuous_id.prodMk continuous_const)).continuousAt.tendsto)

lemma sphere_integrable_cont {d:ℕ} {f:UnitSphere d→ℝ} (hf:Continuous f):
    Integrable f (sphereSurface d) := by
  letI : CompactSpace (UnitSphere d):=isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  exact hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

lemma sphereAngular_scalar_cont {d:ℕ} {F:Space d→ℝ} (hF:Continuous F) (a:Space d):
    Continuous (fun r:ℝ=>∫ u:UnitSphere d,F (a+r • u.1) ∂sphereSurface d) :=
  sphereParamIntegral_cont (G:=fun p=>F (a+p.1 • p.2.1))
    (hF.comp (continuous_const.add (continuous_fst.smul (continuous_subtype_val.comp continuous_snd))))

lemma sphereAngular_vector_cont {d:ℕ} {F:Space d→Space d} (hF:Continuous F) (a:Space d):
    Continuous (fun r:ℝ=>∫ u:UnitSphere d,⟪u.1,F (a+r • u.1)⟫_ℝ ∂sphereSurface d) :=
  sphereParamIntegral_cont (G:=fun p=>⟪p.2.1,F (a+p.1 • p.2.1)⟫_ℝ)
    ((continuous_subtype_val.comp continuous_snd).inner
      (hF.comp (continuous_const.add (continuous_fst.smul (continuous_subtype_val.comp continuous_snd)))))

end
end R248.Actual

end

/-! ## R248.ActualSphereGreenInner -/

@[expose] public section
namespace R248.Actual
open Set Filter MeasureTheory Metric
open scoped Topology RealInnerProductSpace InnerProductSpace
noncomputable section

lemma sphereInner_radial_scaling {d:ℕ} (hd:1≤d) {δ:ℝ} (hδ:0<δ):
    δ^(d-1)*(δ^2)^((2-(d:ℝ))/2)=δ := by
  rw [←Real.rpow_natCast δ (d-1),←Real.rpow_natCast δ 2,←Real.rpow_mul hδ.le,
    ←Real.rpow_add hδ]
  rw [Nat.cast_sub hd]
  norm_num
  rw [show (d:ℝ)-1+2*((2-(d:ℝ))/2)=1 by ring,Real.rpow_one]

lemma sphereInner_deriv_scaling {d:ℕ} (hd:1≤d) {δ:ℝ} (hδ:0<δ):
    δ^(d-1)*((δ^2)^((2-(d:ℝ))/2-1)*δ)=1 := by
  calc
    _ = δ^((d-1:ℕ):ℝ)*(δ^(2*((2-(d:ℝ))/2-1))*δ^(1:ℝ)) := by
      rw [Real.rpow_one,Real.rpow_mul hδ.le,Real.rpow_natCast δ (d-1)]
      norm_num
    _ = _ := by
      rw [←Real.rpow_add hδ,←Real.rpow_add hδ,Nat.cast_sub hd]
      norm_num
      rw [show (d:ℝ)+2*((2-(d:ℝ))/2-1)=0 by ring,Real.rpow_zero]

lemma sphereGreenReg_inner_point {d:ℕ} (hd:1≤d) {ρ δ:ℝ} (hρ:0<ρ) (hρ1:ρ<1)
    (hδ:0<δ) (u v:UnitSphere d) {H:Space d→ℝ} (hH:ContDiff ℝ 2 H):
    let a:=spherePole ρ v
    let K:=sphereRegPower (sphereKelvinPole ρ v) (2-(d:ℝ)) (ρ⁻¹-1)
    let x:=a+δ • u.1
    δ^(d-1)*⟪u.1,sphereGreenField H (sphereGreenReg ρ δ v) x⟫_ℝ =
      (2-(d:ℝ))*H x-δ*fderiv ℝ H x u.1-
      ρ^(2-(d:ℝ))*δ^(d-1)*⟪u.1,sphereGreenField H K x⟫_ℝ := by
  dsimp only
  let a:=spherePole ρ v
  let K:=sphereRegPower (sphereKelvinPole ρ v) (2-(d:ℝ)) (ρ⁻¹-1)
  let x:=a+δ • u.1
  let p:ℝ:=2-(d:ℝ)
  have hx:x-a=δ • u.1:=by simp [x]
  have hn:‖x-a‖=δ := by rw [hx,norm_smul,Real.norm_eq_abs,abs_of_pos hδ,sphere_unit_norm,mul_one]
  have hne:x≠a := by
    intro h
    rw [h,sub_self,norm_zero] at hn
    linarith
  have hK:=sphereRegPower_contDiff (sphereKelvinPole ρ v) p
    (sub_pos.mpr ((one_lt_inv₀ hρ).mpr hρ1)) 2
  have he:sphereGreenReg ρ δ v =ᶠ[𝓝 x] fun y=>sphereRadialPower a p y-ρ^p*K y := by
    filter_upwards [sphereRegPower_eq_nhds p hδ (a:=a) (x:=x) (by rw [hn];linarith)] with y hy
    simp [sphereGreenReg,a,p,K,hy]
  change δ^(d-1)*⟪u.1,sphereGreenField H (sphereGreenReg ρ δ v) x⟫_ℝ =
    p*H x-δ*fderiv ℝ H x u.1-ρ^p*δ^(d-1)*⟪u.1,sphereGreenField H K x⟫_ℝ
  rw [sphereGreenField_flux,sphereGreenField_flux,he.eq_of_nhds,he.fderiv_eq]
  have hF: HasFDerivAt (fun y=>sphereRadialPower a p y-ρ^p*K y)
      (fderiv ℝ (sphereRadialPower a p) x-ρ^p • fderiv ℝ K x) x :=
    ((sphereRadialPower_contDiffAt hne p 1).differentiableAt (by norm_num)).hasFDerivAt.sub
      ((hK.differentiable (by norm_num) x).hasFDerivAt.const_mul _)
  rw [hF.fderiv]
  simp only [_root_.sub_apply,_root_.smul_apply,smul_eq_mul]
  rw [sphereRadialPower_partial_inner hne,hn,hx,real_inner_smul_left,real_inner_self_eq_norm_sq,
    sphere_unit_norm u,one_pow,mul_one]
  unfold sphereRadialPower
  rw [hn]
  have h1:=sphereInner_radial_scaling hd hδ
  have h2:=sphereInner_deriv_scaling hd hδ
  change δ^(d-1)*(H x*(p*(δ^2)^(p/2-1)*δ-ρ^p*fderiv ℝ K x u.1)-
    ((δ^2)^(p/2)-ρ^p*K x)*fderiv ℝ H x u.1) =
    p*H x-δ*fderiv ℝ H x u.1-ρ^p*δ^(d-1)*(H x*fderiv ℝ K x u.1-K x*fderiv ℝ H x u.1)
  calc
    _ = p*H x*(δ^(d-1)*((δ^2)^(p/2-1)*δ))-
      (δ^(d-1)*(δ^2)^(p/2))*fderiv ℝ H x u.1-
      ρ^p*δ^(d-1)*(H x*fderiv ℝ K x u.1-K x*fderiv ℝ H x u.1) := by ring
    _ = _ := by rw [h1,h2,mul_one]

lemma sphereGreenReg_inner_integral {d:ℕ} (hd:1≤d) {ρ δ:ℝ} (hρ:0<ρ) (hρ1:ρ<1)
    (hδ:0<δ) (v:UnitSphere d) {H:Space d→ℝ} (hH:ContDiff ℝ 2 H):
    let a:=spherePole ρ v
    let K:=sphereRegPower (sphereKelvinPole ρ v) (2-(d:ℝ)) (ρ⁻¹-1)
    δ^(d-1)*(∫ u:UnitSphere d,⟪u.1,sphereGreenField H (sphereGreenReg ρ δ v) (a+δ • u.1)⟫_ℝ ∂sphereSurface d) =
      (2-(d:ℝ))*(∫ u:UnitSphere d,H (a+δ • u.1) ∂sphereSurface d)-
      δ*(∫ u:UnitSphere d,⟪u.1,sphereGradient H (a+δ • u.1)⟫_ℝ ∂sphereSurface d)-
      ρ^(2-(d:ℝ))*δ^(d-1)*(∫ u:UnitSphere d,⟪u.1,sphereGreenField H K (a+δ • u.1)⟫_ℝ ∂sphereSurface d) := by
  dsimp only
  let a:=spherePole ρ v
  let K:=sphereRegPower (sphereKelvinPole ρ v) (2-(d:ℝ)) (ρ⁻¹-1)
  have hK:=sphereRegPower_contDiff (sphereKelvinPole ρ v) (2-(d:ℝ))
    (sub_pos.mpr ((one_lt_inv₀ hρ).mpr hρ1)) 2
  have hG:Continuous (sphereGradient H) :=
    continuous_iff_continuousAt.mpr (fun _=>(sphereGradient_contDiffAt hH.contDiffAt (show 1+1≤(2:WithTop ℕ∞) by norm_num)).continuousAt)
  have hF:Continuous (sphereGreenField H K) :=
    continuous_iff_continuousAt.mpr (fun _=>(sphereGreenField_contDiffAt hH.contDiffAt hK.contDiffAt).continuousAt)
  let z : UnitSphere d→Space d:=fun u=>a+δ • u.1
  have hz:Continuous z := by
    change Continuous ((fun _ : UnitSphere d=>a) + δ • (Subtype.val : UnitSphere d→Space d))
    exact continuous_const.add (continuous_subtypeVal.const_smul δ)
  have h1:Continuous (fun u:UnitSphere d=>H (z u)):=hH.continuous.comp hz
  have h2:Continuous (fun u:UnitSphere d=>⟪u.1,sphereGradient H (z u)⟫_ℝ):=
    continuous_subtype_val.inner (hG.comp hz)
  have h3:Continuous (fun u:UnitSphere d=>⟪u.1,sphereGreenField H K (z u)⟫_ℝ):=
    continuous_subtype_val.inner (hF.comp hz)
  simp_rw [←integral_const_mul]
  have I1 : Integrable (fun u : UnitSphere d => (2-(d:ℝ))*H (z u)) (sphereSurface d) := by
    change Integrable ((fun _ : UnitSphere d => 2-(d:ℝ)) * fun u => H (z u)) _
    exact sphere_integrable_cont (continuous_const.mul h1)
  have I2 : Integrable (fun u : UnitSphere d => δ*⟪u.1,sphereGradient H (z u)⟫_ℝ) (sphereSurface d) := by
    change Integrable ((fun _ : UnitSphere d=>δ) * fun u=>⟪u.1,sphereGradient H (z u)⟫_ℝ) _
    exact sphere_integrable_cont (continuous_const.mul h2)
  have I3 : Integrable (fun u : UnitSphere d => ρ^(2-(d:ℝ))*δ^(d-1)*⟪u.1,sphereGreenField H K (z u)⟫_ℝ) (sphereSurface d) := by
    change Integrable ((fun _ : UnitSphere d=>ρ^(2-(d:ℝ))*δ^(d-1)) * fun u=>⟪u.1,sphereGreenField H K (z u)⟫_ℝ) _
    exact sphere_integrable_cont (continuous_const.mul h3)
  change (∫ u : UnitSphere d, δ^(d-1)*⟪u.1,sphereGreenField H (sphereGreenReg ρ δ v) (z u)⟫_ℝ ∂sphereSurface d) =
    (∫ u : UnitSphere d, (2-(d:ℝ))*H (z u) ∂sphereSurface d) -
    (∫ u : UnitSphere d, δ*⟪u.1,sphereGradient H (z u)⟫_ℝ ∂sphereSurface d) -
    (∫ u : UnitSphere d, ρ^(2-(d:ℝ))*δ^(d-1)*⟪u.1,sphereGreenField H K (z u)⟫_ℝ ∂sphereSurface d)
  rw [←integral_sub I1 I2]
  have I12 : Integrable (fun u : UnitSphere d => (2-(d:ℝ))*H (z u) - δ*⟪u.1,sphereGradient H (z u)⟫_ℝ) (sphereSurface d) := I1.sub I2
  rw [←integral_sub I12 I3]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro u
  have hp:=sphereGreenReg_inner_point hd hρ hρ1 hδ u v hH
  dsimp only at hp
  rw [sphere_fderiv_inner,real_inner_comm u.1 (sphereGradient H _)] at hp
  exact hp

-- Auxiliary axiom audit in scripts/auxiliary.json
-- Auxiliary axiom audit in scripts/auxiliary.json
end
end R248.Actual

end

/-! ## R248.ActualSpherePoisson -/

@[expose] public section
namespace R248.Actual
open Set Filter MeasureTheory Metric
open scoped Topology RealInnerProductSpace InnerProductSpace
noncomputable section

/-- The classical Poisson integral on the actual Euclidean sphere reproduces
genuine everywhere C² harmonic functions. The proof derives Green's identity
by actual volume integration and a smooth inner-pole cutoff; no reproduction
or spectral hypothesis is passed as an assumption. -/
theorem spherePoisson_reproduces_pos {d:ℕ} (hd:3≤d) {ρ:ℝ} (hρ:0<ρ) (hρ1:ρ<1)
    (v:UnitSphere d) {H:Space d→ℝ} (hH:ContDiff ℝ 2 H)
    (hHL:∀ x,sphereLaplacian H x=0):
    (∫ u:UnitSphere d,H u.1*spherePoissonScalar d ρ ⟪u.1,v.1⟫_ℝ ∂sphereProb d)=
      H (spherePole ρ v) := by
  let a:=spherePole ρ v
  let p:ℝ:=2-(d:ℝ)
  let K:=sphereRegPower (sphereKelvinPole ρ v) p (ρ⁻¹-1)
  let δ (n:ℕ):ℝ:=((1-ρ)/2)*fluxEps n
  have hδ0:∀ n,0<δ n:=fun n=>mul_pos (by linarith) (fluxEps_pos n)
  have hδ1:∀ n,δ n<1-ρ:=by
    intro n
    have h:=mul_le_mul_of_nonneg_left (fluxEps_le_one n) (by linarith:0≤(1-ρ)/2)
    simp only [mul_one] at h
    dsimp [δ]
    linarith
  have hδt:Tendsto δ atTop (𝓝 0) := by
    simpa [δ] using (tendsto_const_nhds.mul fluxEps_tendsto : 
      Tendsto (fun n=>((1-ρ)/2)*fluxEps n) atTop (𝓝 (((1-ρ)/2)*0)))
  have hK:=sphereRegPower_contDiff (sphereKelvinPole ρ v) p
    (sub_pos.mpr ((one_lt_inv₀ hρ).mpr hρ1)) 2
  have hG:Continuous (sphereGradient H) :=
    continuous_iff_continuousAt.mpr (fun _=>(sphereGradient_contDiffAt hH.contDiffAt
      (show 1+1≤(2:WithTop ℕ∞) by norm_num)).continuousAt)
  have hF:Continuous (sphereGreenField H K) :=
    continuous_iff_continuousAt.mpr (fun _=>(sphereGreenField_contDiffAt hH.contDiffAt hK.contDiffAt).continuousAt)
  let A (r:ℝ):ℝ:=∫ u:UnitSphere d,H (a+r • u.1) ∂sphereSurface d
  let B (r:ℝ):ℝ:=∫ u:UnitSphere d,⟪u.1,sphereGradient H (a+r • u.1)⟫_ℝ ∂sphereSurface d
  let C (r:ℝ):ℝ:=∫ u:UnitSphere d,⟪u.1,sphereGreenField H K (a+r • u.1)⟫_ℝ ∂sphereSurface d
  have hA:Continuous A:=sphereAngular_scalar_cont hH.continuous a
  have hB:Continuous B:=sphereAngular_vector_cont hG a
  have hC:Continuous C:=sphereAngular_vector_cont hF a
  have hT:Tendsto (fun n=>p*A (δ n)-δ n*B (δ n)-ρ^p*(δ n)^(d-1)*C (δ n))
      atTop (𝓝 (p*(H a*sphereArea d))) := by
    have hA0 : A 0=H a*sphereArea d:=by
      unfold A sphereArea
      simp only [zero_smul,add_zero,integral_const,smul_eq_mul]
      ring
    have hpow:Tendsto (fun n=>(δ n)^(d-1)) atTop (𝓝 0):=by
      have h:=hδt.pow (d-1)
      rw [zero_pow (by omega:d-1≠0)] at h
      exact h
    have ht:=(((tendsto_const_nhds : Tendsto (fun _:ℕ=>p) atTop (𝓝 p)).mul (hA.continuousAt.tendsto.comp hδt)).sub
      (hδt.mul (hB.continuousAt.tendsto.comp hδt))).sub
      (((tendsto_const_nhds : Tendsto (fun _:ℕ=>ρ^p) atTop (𝓝 (ρ^p))).mul hpow).mul (hC.continuousAt.tendsto.comp hδt))
    have he : p * A 0 - 0 * B 0 - ρ ^ p * 0 * C 0 = p * (H a*sphereArea d):=by rw [hA0];ring
    rw [he] at ht
    exact ht
  have heq:∀ n,p*(∫ u:UnitSphere d,H u.1*spherePoissonScalar d ρ ⟪u.1,v.1⟫_ℝ ∂sphereSurface d) =
      p*A (δ n)-δ n*B (δ n)-ρ^p*(δ n)^(d-1)*C (δ n) := by
    intro n
    rw [sphereGreenReg_nested_flux (by omega) hρ hρ1 (hδ0 n) (hδ1 n) v hH hHL]
    exact sphereGreenReg_inner_integral (by omega) hρ hρ1 (hδ0 n) v hH
  have hm : p*(∫ u:UnitSphere d,H u.1*spherePoissonScalar d ρ ⟪u.1,v.1⟫_ℝ ∂sphereSurface d) =
      p*(H a*sphereArea d) :=
    tendsto_nhds_unique tendsto_const_nhds (hT.congr (fun n=>(heq n).symm))
  have hp:p≠0:=by
    have h:(3:ℝ)≤d:=by exact_mod_cast hd
    dsimp [p];linarith
  rw [sphereSurface_integral_eq (by omega)] at hm
  have ha0:0<sphereArea d:=sphereArea_pos (by omega)
  apply mul_left_cancel₀ (mul_ne_zero hp ha0.ne')
  calc
    _ = p*(sphereArea d*(∫ u:UnitSphere d,H u.1*spherePoissonScalar d ρ ⟪u.1,v.1⟫_ℝ ∂sphereProb d)):=by ring
    _ = p*(H a*sphereArea d):=hm
    _ = _ := by ring

-- Auxiliary axiom audit in scripts/auxiliary.json
end
end R248.Actual

end

/-! ## R248.ActualSphereHomogeneous -/

@[expose] public section
namespace R248.Actual
open Set Filter MeasureTheory Finset
open scoped Topology RealInnerProductSpace InnerProductSpace
noncomputable section

/-- Genuine homogeneous smooth functions on the Euclidean vector space.
Only differentiability and actual scaling law are required; no spectral data
are fields of this predicate. In particular homogeneous polynomials qualify. -/
structure SphereHom {d:ℕ} (n:ℕ) (f:Space d→ℝ):Prop where
  smooth : ContDiff ℝ ⊤ f
  scale : ∀ r:ℝ,0<r→∀ x:Space d,f (r • x)=r^n*f x

def SphereHarmonic {d:ℕ} (n:ℕ) (f:Space d→ℝ):Prop :=
  SphereHom n f ∧ ∀ x,sphereLaplacian f x=0

lemma sphereHom_zero {d:ℕ} (n:ℕ):SphereHom n (fun _:Space d=>0) :=
  ⟨contDiff_const,by simp⟩
lemma sphereHom_add {d n:ℕ} {f g:Space d→ℝ} (hf:SphereHom n f) (hg:SphereHom n g):
    SphereHom n (fun x=>f x+g x) :=
  ⟨hf.smooth.add hg.smooth,by intro r hr x;simp only [hf.scale r hr,hg.scale r hr];ring⟩
lemma sphereHom_sub {d n:ℕ} {f g:Space d→ℝ} (hf:SphereHom n f) (hg:SphereHom n g):
    SphereHom n (fun x=>f x-g x) :=
  ⟨hf.smooth.sub hg.smooth,by intro r hr x;simp only [hf.scale r hr,hg.scale r hr];ring⟩
lemma sphereHom_mul {d m n:ℕ} {f g:Space d→ℝ} (hf:SphereHom m f) (hg:SphereHom n g):
    SphereHom (m+n) (fun x=>f x*g x) :=
  ⟨hf.smooth.mul hg.smooth,by intro r hr x;simp only [hf.scale r hr,hg.scale r hr,pow_add];ring⟩
lemma sphereHom_const_mul {d n:ℕ} {f:Space d→ℝ} (hf:SphereHom n f) (c:ℝ):
    SphereHom n (fun x=>c*f x) :=
  ⟨contDiff_const.mul hf.smooth,by intro r hr x;simp only [hf.scale r hr];ring⟩
lemma sphereHom_const {d:ℕ} (c:ℝ):SphereHom 0 (fun _:Space d=>c) :=
  ⟨contDiff_const,by simp⟩
lemma sphereHom_coord {d:ℕ} (i:Fin d):SphereHom 1 (fun x:Space d=>x i) :=
  ⟨sphere_coord_proj_contDiff i,by simp⟩

lemma sphereHom_partial {d n:ℕ} {f:Space d→ℝ} (hf:SphereHom (n+1) f) (i:Fin d):
    SphereHom n (spherePartial f i) := by
  refine ⟨spherePartial_contDiff hf.smooth i,?_⟩
  intro r hr x
  have hDiff (y:Space d):DifferentiableAt ℝ f y:=hf.smooth.differentiable (by simp) y
  have he:(fun y:Space d=>f (r • y))=(fun y:Space d=>r^(n+1)*f y):=funext (hf.scale r hr)
  have hL:=((hDiff (r • x)).hasFDerivAt.comp x ((hasFDerivAt_id x).const_smul r)).fderiv
  have hR:=((hDiff x).hasFDerivAt.const_mul (r^(n+1))).fderiv
  change fderiv ℝ (fun y:Space d=>f (r • y)) x = _ at hL
  rw [he,hR] at hL
  have h:=congrArg (fun L:Space d→L[ℝ]ℝ=>L (sphereAxis i)) hL
  simp only [_root_.smul_apply,smul_eq_mul,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply,map_smul] at h
  unfold spherePartial
  have heq : r*(fderiv ℝ f (r • x)) (sphereAxis i)=
      r*(r^n*(fderiv ℝ f x) (sphereAxis i)) := by
    rw [←h,pow_succ]
    ring
  exact mul_left_cancel₀ hr.ne' heq

lemma sphereHom_degree_zero_const {d:ℕ} {f:Space d→ℝ} (hf:SphereHom 0 f) (x:Space d):
    f x=f 0 := by
  have h:Tendsto (fun n:ℕ=>fluxEps n • x) atTop (𝓝 (0:Space d)):=by
    simpa using fluxEps_tendsto.smul (tendsto_const_nhds : Tendsto (fun _:ℕ=>x) atTop (𝓝 x))
  have ht:=hf.smooth.continuous.continuousAt.tendsto.comp h
  have he:∀ n,f (fluxEps n • x)=f x:=by intro n;rw [hf.scale _ (fluxEps_pos n),pow_zero,one_mul]
  exact tendsto_nhds_unique tendsto_const_nhds (ht.congr (fun n=>he n))

lemma sphereHom_Laplacian {d n:ℕ} {f:Space d→ℝ} (hf:SphereHom (n+2) f):
    SphereHom n (sphereLaplacian f) := by
  refine ⟨sphereLaplacian_contDiff hf.smooth,?_⟩
  intro r hr x
  unfold sphereLaplacian
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  exact (sphereHom_partial (sphereHom_partial (n:=n+1) hf i) i).scale r hr x

lemma sphereLaplacian_const {d:ℕ} (c:ℝ) (x:Space d):sphereLaplacian (fun _=>c) x=0 := by
  unfold sphereLaplacian spherePartial
  simp

lemma sphereHom_degree_zero_harmonic {d:ℕ} {f:Space d→ℝ} (hf:SphereHom 0 f):
    SphereHarmonic 0 f := by
  refine ⟨hf,?_⟩
  have he:f=(fun _=>f 0):=funext (sphereHom_degree_zero_const hf)
  intro x
  rw [he,sphereLaplacian_const]

lemma sphereHom_degree_one_harmonic {d:ℕ} {f:Space d→ℝ} (hf:SphereHom 1 f):
    SphereHarmonic 1 f := by
  refine ⟨hf,?_⟩
  intro x
  unfold sphereLaplacian
  apply Finset.sum_eq_zero
  intro i hi
  have hpi:=sphereHom_degree_zero_const (sphereHom_partial (n:=0) hf i)
  have he:spherePartial f i=(fun _=>spherePartial f i 0):=funext hpi
  rw [he]
  unfold spherePartial
  simp

lemma sphereHom_Euler {d n:ℕ} {f:Space d→ℝ} (hf:SphereHom n f) (x:Space d):
    ⟪sphereGradient f x,x⟫_ℝ=(n:ℝ)*f x := by
  have hDiff:DifferentiableAt ℝ f x:=hf.smooth.differentiable (by simp) x
  have hx:((1:ℝ) • x)=x:=one_smul ℝ x
  have he:(fun t:ℝ=>f (t • x))=ᶠ[𝓝 1] (fun t:ℝ=>t^n*f x):=by
    filter_upwards [Ioi_mem_nhds (a:=0) (b:=1) zero_lt_one] with t ht
    exact hf.scale t ht x
  have hL:HasDerivAt (fun t:ℝ=>f (t • x)) ((fderiv ℝ f x) x) 1 := by
    have h:=((hasDerivAt_id (1:ℝ)).smul_const x)
    simp at h
    have hh : HasFDerivAt f (fderiv ℝ f x) ((1:ℝ) • x) := by rw [hx];exact hDiff.hasFDerivAt
    exact hh.comp_hasDerivAt (1:ℝ) (by simpa only [one_mul] using h)
  have hR : HasDerivAt (fun t:ℝ=>t^n*f x) ((n:ℝ)*f x) 1 := by
    simpa using ((hasDerivAt_pow n (1:ℝ)).mul_const (f x))
  rw [←sphere_fderiv_inner]
  exact hL.unique (hR.congr_of_eventuallyEq he)

-- Auxiliary axiom audit in scripts/auxiliary.json
-- Auxiliary axiom audit in scripts/auxiliary.json
end
end R248.Actual

end

/-! ## R248.ActualSpherePolynomial -/

@[expose] public section
namespace R248.Actual
open Set Filter MeasureTheory Finset
open scoped Topology RealInnerProductSpace InnerProductSpace
noncomputable section

lemma sphereNormSq_smooth {d:ℕ}:ContDiff ℝ ⊤ (fun x:Space d=>‖x‖^2):=
  contDiff_norm_sq ℝ
lemma sphereNormSq_hom {d:ℕ}:SphereHom 2 (fun x:Space d=>‖x‖^2) := by
  refine ⟨sphereNormSq_smooth,?_⟩
  intro r hr x
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos hr,mul_pow]
lemma sphereNormSq_partial {d:ℕ} (i:Fin d) (x:Space d):
    spherePartial (fun x:Space d=>‖x‖^2) i x=2*x i := by
  simpa using spherePartial_normSq_shift (0:Space d) x i
lemma sphereNormSq_laplacian {d:ℕ} (x:Space d):
    sphereLaplacian (fun x:Space d=>‖x‖^2) x=2*(d:ℝ) := by
  unfold sphereLaplacian
  have he:(∀ i:Fin d,spherePartial (fun x:Space d=>‖x‖^2) i=(fun x:Space d=>2*x i)):=by
    intro i;funext x;exact sphereNormSq_partial i x
  have he2 (i:Fin d):spherePartial (fun y:Space d=>2*y i) i x=2:=by
    rw [spherePartial_const_mul (sphere_coord_proj_differentiable i x),spherePartial_coord,if_pos rfl,mul_one]
  simp_rw [he,he2]
  simp [mul_comm]

lemma sphereRadialNat_smooth {d:ℕ} (k:ℕ):ContDiff ℝ ⊤ (fun x:Space d=>(‖x‖^2)^k):=
  sphereNormSq_smooth.pow k
lemma sphereRadialNat_hom {d:ℕ} (k:ℕ):SphereHom (2*k) (fun x:Space d=>(‖x‖^2)^k) := by
  refine ⟨sphereRadialNat_smooth k,?_⟩
  intro r hr x
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos hr,mul_pow,mul_pow,pow_mul]

lemma sphereRadialNat_partial_succ {d:ℕ} (k:ℕ) (i:Fin d) (x:Space d):
    spherePartial (fun x:Space d=>(‖x‖^2)^(k+1)) i x =
      2*((k+1:ℕ):ℝ)*(‖x‖^2)^k*x i := by
  unfold spherePartial
  have H:=((hasDerivAt_pow (k+1) (‖x‖^2)).hasFDerivAt.comp x
    (hasStrictFDerivAt_norm_sq x).hasFDerivAt)
  change HasFDerivAt (fun y:Space d=>(‖y‖^2)^(k+1)) _ x at H
  rw [H.fderiv]
  simp only [Nat.add_sub_cancel,_root_.smul_apply,smul_eq_mul,Nat.cast_add,Nat.cast_one]
  simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.id_apply,ContinuousLinearMap.smulRight_apply,_root_.smul_apply,smul_eq_mul,innerSL_apply_apply,_root_.one_apply_eq_self]
  rw [sphereAxis_inner]
  simp only [ContinuousLinearMap.toSpanSingleton_apply,smul_eq_mul]
  ring

lemma sphereLaplacian_product {d:ℕ} {f g:Space d→ℝ} (hf:ContDiff ℝ 2 f) (hg:ContDiff ℝ 2 g)
    (x:Space d):sphereLaplacian (fun y=>f y*g y) x =
    sphereLaplacian f x*g x + 2*⟪sphereGradient f x,sphereGradient g x⟫_ℝ +
      f x*sphereLaplacian g x := by
  unfold sphereLaplacian
  rw [Finset.sum_mul,PiLp.inner_apply,Finset.mul_sum,Finset.mul_sum,
    ←Finset.sum_add_distrib,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  have he:spherePartial (fun y=>f y*g y) i=(fun y=>spherePartial f i y*g y+f y*spherePartial g i y) :=
    funext (fun y=>spherePartial_mul (hf.differentiable (by norm_num) y) (hg.differentiable (by norm_num) y) i)
  have hfp:= (spherePartial_contDiff_of_two hf i).differentiable (by norm_num) x
  have hgp:= (spherePartial_contDiff_of_two hg i).differentiable (by norm_num) x
  have hfd:=hf.differentiable (by norm_num) x
  have hgd:=hg.differentiable (by norm_num) x
  rw [he]
  have hadd:=spherePartial_add (f:=fun y=>spherePartial f i y*g y)
    (g:=fun y=>f y*spherePartial g i y) (hfp.mul hgd) (hfd.mul hgp) i
  rw [hadd,spherePartial_mul hfp hgd,spherePartial_mul hfd hgp]
  rw [sphereGradient_apply,sphereGradient_apply,RCLike.inner_apply]
  simp only [RCLike.conj_to_real,mul_comm]
  ring

lemma sphereRadialNat_laplacian_succ {d:ℕ} (k:ℕ) (x:Space d):
    sphereLaplacian (fun x:Space d=>(‖x‖^2)^(k+1)) x =
      2*((k+1:ℕ):ℝ)*(2*(k:ℝ)+(d:ℝ))*(‖x‖^2)^k := by
  induction k with
  | zero=>simpa using sphereNormSq_laplacian x
  | succ k ih=>
    have he:(fun x:Space d=>(‖x‖^2)^(k+1+1))=(fun x:Space d=>(‖x‖^2)^(k+1)*‖x‖^2):=by funext x;rw [pow_succ]
    rw [he,sphereLaplacian_product (sphereRadialNat_smooth (k+1) |>.of_le (by simp))
      (sphereNormSq_smooth.of_le (by simp)),ih,sphereNormSq_laplacian]
    have hgrad: sphereGradient (fun x:Space d=>(‖x‖^2)^(k+1)) x =
        (2*((k+1:ℕ):ℝ)*(‖x‖^2)^k) • x := by
      apply PiLp.ext
      intro i
      rw [sphereGradient_apply,sphereRadialNat_partial_succ]
      rfl
    have hgrad2: sphereGradient (fun x:Space d=>‖x‖^2) x=(2:ℝ) • x := by
      apply PiLp.ext
      intro i
      rw [sphereGradient_apply,sphereNormSq_partial]
      rfl
    rw [hgrad,hgrad2,real_inner_smul_left,real_inner_smul_right,real_inner_self_eq_norm_sq]
    simp only [Nat.cast_succ,pow_succ (‖x‖^2) k]
    ring

lemma sphereHarmonic_radial_laplacian {d l:ℕ} {f:Space d→ℝ} (hf:SphereHarmonic l f)
    (k:ℕ) (x:Space d):
    sphereLaplacian (fun y=>(‖y‖^2)^(k+1)*f y) x=
      (2*((k+1:ℕ):ℝ)*(2*(k:ℝ)+2*(l:ℝ)+(d:ℝ)))*((‖x‖^2)^k*f x) := by
  rw [sphereLaplacian_product (sphereRadialNat_smooth (k+1) |>.of_le (by simp))
    (hf.1.smooth.of_le (by simp)),hf.2 x,sphereRadialNat_laplacian_succ]
  have hgrad: sphereGradient (fun x:Space d=>(‖x‖^2)^(k+1)) x =
      (2*((k+1:ℕ):ℝ)*(‖x‖^2)^k) • x := by
    apply PiLp.ext
    intro i
    rw [sphereGradient_apply,sphereRadialNat_partial_succ]
    rfl
  rw [hgrad,real_inner_smul_left,real_inner_comm (sphereGradient f x) x,sphereHom_Euler hf.1]
  ring

-- Auxiliary axiom audit in scripts/auxiliary.json
end
end R248.Actual

end

/-! ## R248.ActualSphereHarmonicDecomp -/

@[expose] public section
namespace R248.Actual
open Set Filter MeasureTheory Finset
open scoped Topology RealInnerProductSpace InnerProductSpace
noncomputable section

/-- Finite actual sums of radial powers times homogeneous harmonic functions. -/
inductive SphereRadialSum (d n:ℕ): (Space d→ℝ)→Prop
  | zero : SphereRadialSum d n (fun _=>0)
  | add {f g} : SphereRadialSum d n f → SphereRadialSum d n g →
      SphereRadialSum d n (fun x=>f x+g x)
  | term {l k:ℕ} {f:Space d→ℝ} : l+2*k=n → SphereHarmonic l f →
      SphereRadialSum d n (fun x=>(‖x‖^2)^k*f x)

lemma SphereRadialSum.hom {d n:ℕ} {f:Space d→ℝ} (hf:SphereRadialSum d n f):SphereHom n f := by
  induction hf with
  | zero=>exact sphereHom_zero n
  | add _ _ h1 h2=>exact sphereHom_add h1 h2
  | @term l k f he hh=>
    have H:=sphereHom_mul (sphereRadialNat_hom (d:=d) k) hh.1
    rw [Nat.add_comm,he] at H
    exact H

lemma sphereHarmonic_const_mul {d l:ℕ} {f:Space d→ℝ} (hf:SphereHarmonic l f) (c:ℝ):
    SphereHarmonic l (fun x=>c*f x) := by
  refine ⟨sphereHom_const_mul hf.1 c,?_⟩
  intro x
  rw [sphereLaplacian_const_mul (hf.1.smooth.of_le (by simp)),hf.2 x,mul_zero]

lemma sphereRadialSum_harmonic {d l:ℕ} {f:Space d→ℝ} (hf:SphereHarmonic l f):
    SphereRadialSum d l f := by
  have h:=SphereRadialSum.term (d:=d) (n:=l) (k:=0) (by simp) hf
  simpa using h

lemma sphereRadialSum_lift {d n:ℕ} (hd:0<d) {f:Space d→ℝ} (hf:SphereRadialSum d n f):
    ∃ g:Space d→ℝ,SphereRadialSum d (n+2) g ∧ ∀ x,sphereLaplacian g x=f x := by
  induction hf with
  | zero=>exact ⟨fun _=>0,SphereRadialSum.zero,sphereLaplacian_const 0⟩
  | add _ _ h1 h2=>
    obtain ⟨u,hu,hue⟩:=h1
    obtain ⟨v,hv,hve⟩:=h2
    refine ⟨fun x=>u x+v x,SphereRadialSum.add hu hv,?_⟩
    intro x
    rw [sphereLaplacian_add (hu.hom.smooth.of_le (by simp)) (hv.hom.smooth.of_le (by simp)),hue x,hve x]
  | @term l k f he hh=>
    let c:ℝ:=2*((k+1:ℕ):ℝ)*(2*(k:ℝ)+2*(l:ℝ)+(d:ℝ))
    have hdR:0<(d:ℝ):=by exact_mod_cast hd
    have hc:0<c:=by unfold c;positivity
    let F:Space d→ℝ:=fun x=>c⁻¹*f x
    have hF:SphereHarmonic l F:=sphereHarmonic_const_mul hh _
    refine ⟨fun x=>(‖x‖^2)^(k+1)*F x,SphereRadialSum.term (by omega) hF,?_⟩
    intro x
    rw [sphereHarmonic_radial_laplacian hF]
    change c*((‖x‖^2)^k*(c⁻¹*f x))=(‖x‖^2)^k*f x
    field_simp [hc.ne']

/-- Genuine harmonic decomposition for every actual analytic homogeneous
function. This is proved by Laplacian induction, rather than postulating a
spherical harmonic basis or its existence. -/
theorem sphereHom_radial_decomp {d:ℕ} (hd:0<d) (n:ℕ) {f:Space d→ℝ} (hf:SphereHom n f):
    SphereRadialSum d n f := by
  induction n using Nat.strong_induction_on generalizing f with
  | ind n IH=>
    rcases n with _|n
    · exact sphereRadialSum_harmonic (sphereHom_degree_zero_harmonic hf)
    rcases n with _|n
    · exact sphereRadialSum_harmonic (sphereHom_degree_one_harmonic hf)
    · have hL:SphereHom n (sphereLaplacian f):=sphereHom_Laplacian hf
      have hs:SphereRadialSum d n (sphereLaplacian f):=IH n (by omega) hL
      obtain ⟨g,hg,hge⟩:=sphereRadialSum_lift hd hs
      have hdiff:SphereHarmonic (n+2) (fun x=>f x-g x) := by
        refine ⟨sphereHom_sub hf hg.hom,?_⟩
        intro x
        rw [sphereLaplacian_sub (hf.smooth.of_le (by simp)) (hg.hom.smooth.of_le (by simp)),hge x,sub_self]
      have h:=SphereRadialSum.add (sphereRadialSum_harmonic hdiff) hg
      have he:(fun x=>f x-g x+g x)=f:=by funext x;ring
      rwa [he] at h

/-- The restriction of a finite radial-harmonic sum is a finite sum of genuine
harmonic restrictions of various degrees. This inductive representation
retains the whole polynomial, without picking an orthonormal basis. -/
inductive SphereHarmSum (d:ℕ): (UnitSphere d→ℝ)→Prop
  | zero : SphereHarmSum d (fun _=>0)
  | add {f g} : SphereHarmSum d f → SphereHarmSum d g → SphereHarmSum d (fun u=>f u+g u)
  | term (l:ℕ) {f:Space d→ℝ}:SphereHarmonic l f → SphereHarmSum d (fun u=>f u.1)

lemma SphereRadialSum.restrict {d n:ℕ} {f:Space d→ℝ} (hf:SphereRadialSum d n f):
    SphereHarmSum d (fun u=>f u.1) := by
  induction hf with
  | zero=>exact SphereHarmSum.zero
  | add _ _ h1 h2=>exact SphereHarmSum.add h1 h2
  | @term l k f he hh=>
    simpa only [sphere_unit_norm,one_pow,one_mul] using (SphereHarmSum.term l hh)

-- Auxiliary axiom audit in scripts/auxiliary.json
end
end R248.Actual

end

/-! ## R248.ActualSphereHarmonicEnergy -/

@[expose] public section
namespace R248.Actual
open Set Metric Filter MeasureTheory
open scoped Topology RealInnerProductSpace InnerProductSpace
noncomputable section

lemma sphereHom_ball_polar {d n:ℕ} (hd:0<d) {f:Space d→ℝ} (hf:SphereHom n f):
    (∫ x in ball (0:Space d) 1,f x)=
      (∫ u:UnitSphere d,f u.1 ∂sphereSurface d)/((d:ℝ)+n) := by
  have hi:IntegrableOn f (ball (0:Space d) 1) :=
    (hf.smooth.continuous.continuousOn.integrableOn_compact (isCompact_closedBall (0:Space d) 1)).mono_set ball_subset_closedBall
  rw [←integral_indicator measurableSet_ball,
    sphere_polar_integral_radial_first hd ((integrable_indicator_iff measurableSet_ball).mpr hi)]
  let A:=∫ u:UnitSphere d,f u.1 ∂sphereSurface d
  have he:∀ r∈Ioi (0:ℝ),r^(d-1)*(∫ u:UnitSphere d,(ball (0:Space d) 1).indicator f (r • u.1) ∂sphereSurface d)=
      (Ioo (0:ℝ) 1).indicator (fun r=>r^(d-1+n)*A) r := by
    intro r hr
    have hr0:0<r:=hr
    have hu:∀ u:UnitSphere d, r • u.1 ∈ ball (0:Space d) 1 ↔ r<1:=by
      intro u
      simp [mem_ball,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos hr0,sphere_unit_norm]
    by_cases hr1:r<1
    · simp_rw [indicator_of_mem ((hu _).mpr hr1),hf.scale r hr0,integral_const_mul]
      rw [indicator_of_mem (show r∈Set.Ioo (0:ℝ) 1 from ⟨hr0,hr1⟩),pow_add]
      unfold A
      ring
    · have hg:(fun u:UnitSphere d=>(ball (0:Space d) 1).indicator f (r • u.1))=0:=by
        funext u
        exact indicator_of_notMem (fun h=>hr1 ((hu u).mp h)) _
      rw [hg]
      simp [show r∉Set.Ioo (0:ℝ) 1 from fun h=>hr1 h.2]
  rw [setIntegral_congr_fun measurableSet_Ioi he]
  rw [setIntegral_indicator measurableSet_Ioo,show Ioi (0:ℝ) ∩ Ioo 0 1 = Ioo 0 1 from
    inter_eq_right.mpr (fun x hx=>hx.1)]
  rw [integral_mul_const]
  have hI : (∫ r in Ioo (0:ℝ) 1,r^(d-1+n))=1/((d:ℝ)+n) := by
    rw [←MeasureTheory.integral_Ioc_eq_integral_Ioo,←intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1)]
    -- Ioo and Ioc differ by the single endpoint.
    rw [integral_pow]
    have hcast:((d-1+n:ℕ):ℝ)+1=(d:ℝ)+n:=by rw [Nat.cast_add,Nat.cast_sub (by omega)];push_cast;ring
    rw [hcast]
    simp
  rw [hI]
  unfold A
  ring

lemma sphereHarmonic_gradient_cont {d l:ℕ} {f:Space d→ℝ} (hf:SphereHarmonic l f):
    Continuous (sphereGradient f) :=
  continuous_iff_continuousAt.mpr (fun _=>(sphereGradient_contDiffAt hf.1.smooth.contDiffAt
    (show 1+1≤(⊤:WithTop ℕ∞) by simp)).continuousAt)

lemma sphereHarmonic_gradient_scale {d l:ℕ} {f:Space d→ℝ} (hf:SphereHarmonic (l+1) f)
    {r:ℝ} (hr:0<r) (x:Space d):
    sphereGradient f (r • x)=r^l • sphereGradient f x := by
  apply PiLp.ext
  intro i
  exact (sphereHom_partial hf.1 i).scale r hr x

lemma sphereHarmonic_gradient_zero {d:ℕ} {f:Space d→ℝ} (hf:SphereHarmonic 0 f) (x:Space d):
    sphereGradient f x=0 := by
  have he:f=(fun _=>f 0):=funext (sphereHom_degree_zero_const hf.1)
  rw [he]
  apply PiLp.ext
  intro i
  simp [sphereGradient_apply,spherePartial]

lemma sphereGradient_product_field_div {d:ℕ} {f g:Space d→ℝ} (hf:ContDiff ℝ 2 f) (hg:ContDiff ℝ 2 g)
    (x:Space d):
    sphereDivergence (fun y=>f y • sphereGradient g y) x =
      ⟪sphereGradient f x,sphereGradient g x⟫_ℝ+f x*sphereLaplacian g x := by
  unfold sphereDivergence sphereLaplacian
  rw [Finset.mul_sum,PiLp.inner_apply,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  change spherePartial (fun y=>f y*spherePartial g i y) i x = _
  rw [spherePartial_mul (hf.differentiable (by norm_num) x)
    ((spherePartial_contDiff_of_two hg i).differentiable (by norm_num) x),
    sphereGradient_apply,sphereGradient_apply,RCLike.inner_apply]
  simp [mul_comm]

lemma sphereHarmonic_gradient_contDiff {d l:ℕ} {f:Space d→ℝ} (hf:SphereHarmonic l f):
    ContDiff ℝ 1 (sphereGradient f) :=
  contDiff_iff_contDiffAt.mpr (fun _=>sphereGradient_contDiffAt hf.1.smooth.contDiffAt (by simp))

/-- Actual Green identity on the genuine unit ball for two harmonic functions. -/
lemma sphereHarmonic_ball_energy {d l m:ℕ} (hd:0<d) {f g:Space d→ℝ}
    (hf:SphereHarmonic l f) (hg:SphereHarmonic m g):
    (∫ x in ball (0:Space d) 1,⟪sphereGradient f x,sphereGradient g x⟫_ℝ)=
      (m:ℝ)*(∫ u:UnitSphere d,f u.1*g u.1 ∂sphereSurface d) := by
  have hF:ContDiff ℝ 1 (fun y=>f y • sphereGradient g y):=
    (hf.1.smooth.of_le (by simp)).smul (sphereHarmonic_gradient_contDiff hg)
  have h:=sphere_ball_flux hd (R:=1) zero_lt_one hF
  have hdiv:∀ x,sphereDivergence (fun y=>f y • sphereGradient g y) x =
      ⟪sphereGradient f x,sphereGradient g x⟫_ℝ := by
    intro x
    rw [sphereGradient_product_field_div (hf.1.smooth.of_le (by simp))
      (hg.1.smooth.of_le (by simp)),hg.2 x,mul_zero,add_zero]
  simp_rw [hdiv,one_pow,one_mul,sphereFluxAngular,one_smul] at h
  rw [h,←integral_const_mul]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro u
  dsimp only
  rw [real_inner_smul_right,real_inner_comm (sphereGradient g u.1) u.1,sphereHom_Euler hg.1]
  ring

lemma sphereHarmonic_orthogonal {d l m:ℕ} (hd:0<d) (hlm:l≠m) {f g:Space d→ℝ}
    (hf:SphereHarmonic l f) (hg:SphereHarmonic m g):
    (∫ u:UnitSphere d,f u.1*g u.1 ∂sphereSurface d)=0 := by
  have h1:=sphereHarmonic_ball_energy hd hf hg
  have h2:=sphereHarmonic_ball_energy hd hg hf
  simp_rw [real_inner_comm (sphereGradient f _) (sphereGradient g _),mul_comm (g _) (f _)] at h2
  rw [h1] at h2
  have hne : (m:ℝ)-(l:ℝ)≠0:=by exact sub_ne_zero.mpr (by exact_mod_cast Ne.symm hlm)
  have H:( (m:ℝ)-(l:ℝ))*(∫ u:UnitSphere d,f u.1*g u.1 ∂sphereSurface d)=0 := by linarith
  exact (mul_eq_zero.mp H).resolve_left hne

def sphereTangentGradient {d:ℕ} (f:Space d→ℝ) (u:UnitSphere d):Space d :=
  sphereGradient f u.1-⟪sphereGradient f u.1,u.1⟫_ℝ • u.1

lemma sphereTangentGradient_pair {d l m:ℕ} {f g:Space d→ℝ}
    (hf:SphereHarmonic l f) (hg:SphereHarmonic m g) (u:UnitSphere d):
    ⟪sphereTangentGradient f u,sphereTangentGradient g u⟫_ℝ =
      ⟪sphereGradient f u.1,sphereGradient g u.1⟫_ℝ-(l:ℝ)*m*(f u.1*g u.1) := by
  unfold sphereTangentGradient
  simp only [inner_sub_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right]
  rw [real_inner_comm (sphereGradient g u.1) u.1,real_inner_self_eq_norm_sq,sphere_unit_norm,one_pow]
  simp_rw [sphereHom_Euler hf.1,sphereHom_Euler hg.1]
  ring

lemma sphereHarmonic_gradient_product_hom {d l m:ℕ} {f g:Space d→ℝ}
    (hf:SphereHarmonic (l+1) f) (hg:SphereHarmonic (m+1) g):
    SphereHom (l+m) (fun x=>⟪sphereGradient f x,sphereGradient g x⟫_ℝ) := by
  refine ⟨?_,?_⟩
  · rw [show (fun x=>⟪sphereGradient f x,sphereGradient g x⟫_ℝ)=
      fun x=>∑ i:Fin d,spherePartial f i x*spherePartial g i x by
        funext x
        rw [PiLp.inner_apply]
        apply Finset.sum_congr rfl
        intro i hi
        rw [sphereGradient_apply,sphereGradient_apply,RCLike.inner_apply]
        simp [mul_comm]]
    exact ContDiff.sum (fun i hi=>(spherePartial_contDiff hf.1.smooth i).mul (spherePartial_contDiff hg.1.smooth i))
  · intro r hr x
    rw [sphereHarmonic_gradient_scale hf hr,sphereHarmonic_gradient_scale hg hr,
      real_inner_smul_left,real_inner_smul_right,pow_add]
    ring

/-- The true tangent gradients are orthogonal in differing harmonic degrees;
the squared-energy eigenvalue is m(m+d−2). -/
theorem sphereHarmonic_tangent_energy {d l m:ℕ} (hd:2≤d) {f g:Space d→ℝ}
    (hf:SphereHarmonic l f) (hg:SphereHarmonic m g):
    (∫ u:UnitSphere d,⟪sphereTangentGradient f u,sphereTangentGradient g u⟫_ℝ ∂sphereSurface d)=
      (m:ℝ)*((m:ℝ)+(d:ℝ)-2)*(∫ u:UnitSphere d,f u.1*g u.1 ∂sphereSurface d) := by
  by_cases hl:l=0
  · subst l
    have hgrad:=sphereHarmonic_gradient_zero hf
    simp_rw [sphereTangentGradient,hgrad,inner_zero_left,zero_smul,sub_zero,inner_zero_left,integral_zero]
    by_cases hm:m=0
    · simp [hm]
    · rw [sphereHarmonic_orthogonal (by omega) (Ne.symm hm) hf hg,mul_zero]
  by_cases hm:m=0
  · subst m
    have hgrad:=sphereHarmonic_gradient_zero hg
    simp_rw [sphereTangentGradient,hgrad,inner_zero_left,zero_smul,sub_zero,inner_zero_right,integral_zero,Nat.cast_zero,zero_mul]
  obtain ⟨l,rfl⟩:=Nat.exists_eq_succ_of_ne_zero hl
  obtain ⟨m,rfl⟩:=Nat.exists_eq_succ_of_ne_zero hm
  have h1:=sphereHarmonic_ball_energy (by omega) hf hg
  rw [sphereHom_ball_polar (by omega) (sphereHarmonic_gradient_product_hom hf hg)] at h1
  have hdR:0<(d:ℝ):=by exact_mod_cast (show 0<d by omega)
  have hpos:0<(d:ℝ)+(l+m:ℕ):=by positivity
  have hh:= (div_eq_iff hpos.ne').mp h1
  simp_rw [sphereTangentGradient_pair hf hg]
  have hA:Integrable (fun u:UnitSphere d=>⟪sphereGradient f u.1,sphereGradient g u.1⟫_ℝ) (sphereSurface d):=
    sphere_integrable_cont ((sphereHarmonic_gradient_cont hf).comp continuous_subtype_val |>.inner
      ((sphereHarmonic_gradient_cont hg).comp continuous_subtype_val))
  have hB:Integrable (fun u:UnitSphere d=>f u.1*g u.1) (sphereSurface d):=
    sphere_integrable_cont ((hf.1.smooth.continuous.comp continuous_subtype_val).mul
      (hg.1.smooth.continuous.comp continuous_subtype_val))
  rw [integral_sub hA (hB.const_mul _),integral_const_mul,hh]
  push_cast
  ring

-- Auxiliary axiom audit in scripts/auxiliary.json
-- Auxiliary axiom audit in scripts/auxiliary.json
end
end R248.Actual

end

/-! ## R248.ActualSphereHarmonicFinite -/

@[expose] public section
namespace R248.Actual
open Set Filter MeasureTheory Finset
open scoped Topology RealInnerProductSpace InnerProductSpace
noncomputable section

def sphereHomSubspace (d l:ℕ):Submodule ℝ (Space d→ℝ) where
  carrier:={f|SphereHom l f}
  zero_mem':=sphereHom_zero l
  add_mem':=by intro f g hf hg;exact sphereHom_add hf hg
  smul_mem':=by intro c f hf;exact sphereHom_const_mul hf c

def sphereHomPartialLinear (d l:ℕ):sphereHomSubspace d (l+1)→ₗ[ℝ](Fin d→sphereHomSubspace d l) where
  toFun f i:=⟨spherePartial f.1 i,sphereHom_partial f.2 i⟩
  map_add' :=by
    intro f g
    funext i
    apply Subtype.ext
    funext x
    exact spherePartial_add (f.2.smooth.differentiable (by simp) x)
      (g.2.smooth.differentiable (by simp) x) i
  map_smul' :=by
    intro c f
    funext i
    apply Subtype.ext
    funext x
    exact spherePartial_const_mul (f.2.smooth.differentiable (by simp) x) c i

lemma sphereHomPartialLinear_injective (d l:ℕ):Function.Injective (sphereHomPartialLinear d l) :=by
  intro f g hfg
  apply Subtype.ext
  funext x
  have hgrad:sphereGradient f.1 x=sphereGradient g.1 x:=by
    apply PiLp.ext
    intro i
    exact congrArg (fun p:Fin d→sphereHomSubspace d l=>(p i).1 x) hfg
  have hf:=sphereHom_Euler f.2 x
  have hg:=sphereHom_Euler g.2 x
  rw [hgrad,hg] at hf
  exact (mul_left_cancel₀ (by positivity : ((l+1:ℕ):ℝ)≠0)) hf.symm

def sphereHomEvalZero (d:ℕ):sphereHomSubspace d 0→ₗ[ℝ]ℝ where
  toFun f:=f.1 0
  map_add':=by intros;rfl
  map_smul':=by intros;rfl

lemma sphereHomEvalZero_injective (d:ℕ):Function.Injective (sphereHomEvalZero d) :=by
  intro f g h
  apply Subtype.ext
  funext x
  rw [sphereHom_degree_zero_const f.2 x,sphereHom_degree_zero_const g.2 x]
  exact h

/-- Genuine finite dimensionality of all smooth homogeneous functions of
degree l: the derivative map into d spaces of degree l−1 is injective by the
actual Euler identity. This avoids assuming finite-dimensional spherical
harmonic spaces or polynomial identification. -/
theorem sphereHom_finiteDimensional (d l:ℕ):FiniteDimensional ℝ (sphereHomSubspace d l) :=by
  induction l with
  | zero=>exact FiniteDimensional.of_injective (sphereHomEvalZero d) (sphereHomEvalZero_injective d)
  | succ l ih=>
    letI:=ih
    exact FiniteDimensional.of_injective (sphereHomPartialLinear d l) (sphereHomPartialLinear_injective d l)

def sphereHarmonicSubspace (d l:ℕ):Submodule ℝ (sphereHomSubspace d l) where
  carrier:={f|∀ x,sphereLaplacian f.1 x=0}
  zero_mem':=sphereLaplacian_const 0
  add_mem':=by
    intro f g hf hg x
    change sphereLaplacian (fun y=>f.1 y+g.1 y) x=0
    rw [sphereLaplacian_add (f.2.smooth.of_le (by simp)) (g.2.smooth.of_le (by simp)),hf x,hg x,zero_add]
  smul_mem':=by
    intro c f hf x
    change sphereLaplacian (fun y=>c*f.1 y) x=0
    rw [sphereLaplacian_const_mul (f.2.smooth.of_le (by simp)) c,hf x,mul_zero]

lemma sphereHarmonicSubspace_finiteDimensional (d l:ℕ):FiniteDimensional ℝ (sphereHarmonicSubspace d l) :=by
  letI:=sphereHom_finiteDimensional d l
  infer_instance

lemma sphereHarmonicSubspace_harmonic {d l:ℕ} (f:sphereHarmonicSubspace d l):SphereHarmonic l f.1.1 :=
  ⟨f.1.2,f.2⟩

-- Auxiliary axiom audit in scripts/auxiliary.json
-- Auxiliary axiom audit in scripts/auxiliary.json
end
end R248.Actual

end

/-! ## R248.ActualSphereHarmonicDensity -/

@[expose] public section
namespace R248.Actual
open Set Filter MeasureTheory Finset
open scoped Topology
noncomputable section

/-- Actual finite sum of globally smooth homogeneous functions. -/
inductive SphereHomSum (d:ℕ):(Space d→ℝ)→Prop
  | zero : SphereHomSum d (fun _=>0)
  | add {f g}:SphereHomSum d f→SphereHomSum d g→SphereHomSum d (fun x=>f x+g x)
  | term (n:ℕ) {f}:SphereHom n f → SphereHomSum d f

lemma SphereHomSum.smooth {d:ℕ} {f:Space d→ℝ} (hf:SphereHomSum d f):
    ContDiff ℝ ⊤ f := by
  induction hf with
  | zero=>exact contDiff_const
  | add _ _ h1 h2=>exact h1.add h2
  | term _ h=>exact h.smooth
lemma SphereHomSum.term_mul {d n:ℕ} {f g:Space d→ℝ} (hf:SphereHom n f)
    (hg:SphereHomSum d g):SphereHomSum d (fun x=>f x*g x) := by
  induction hg with
  | zero=>simpa using (SphereHomSum.zero (d:=d))
  | @add g h hg hh h1 h2=>
    simpa only [mul_add] using SphereHomSum.add h1 h2
  | term m hg=>exact SphereHomSum.term (n+m) (sphereHom_mul hf hg)
lemma SphereHomSum.mul {d:ℕ} {f g:Space d→ℝ} (hf:SphereHomSum d f)
    (hg:SphereHomSum d g):SphereHomSum d (fun x=>f x*g x) := by
  induction hf with
  | zero=>simpa using (SphereHomSum.zero (d:=d))
  | @add f h hf hh h1 h2=>simpa only [add_mul] using SphereHomSum.add h1 h2
  | term n hf=>exact SphereHomSum.term_mul hf hg
lemma SphereHomSum.restrict {d:ℕ} (hd:0<d) {f:Space d→ℝ} (hf:SphereHomSum d f):
    SphereHarmSum d (fun u=>f u.1) := by
  induction hf with
  | zero=>exact SphereHarmSum.zero
  | add _ _ h1 h2=>exact SphereHarmSum.add h1 h2
  | term n h=>exact (sphereHom_radial_decomp hd n h).restrict

def sphereHomAlgebra (d:ℕ):Subalgebra ℝ C(UnitSphere d,ℝ) where
  carrier:={g | ∃ f:Space d→ℝ,SphereHomSum d f ∧ ∀ u:UnitSphere d,g u=f u.1}
  mul_mem':=by
    rintro _ _ ⟨f,hf,he⟩ ⟨g,hg,hgE⟩
    exact ⟨fun x=>f x*g x,hf.mul hg,by intro u;simp [he,hgE]⟩
  add_mem':=by
    rintro _ _ ⟨f,hf,he⟩ ⟨g,hg,hgE⟩
    exact ⟨fun x=>f x+g x,SphereHomSum.add hf hg,by intro u;simp [he,hgE]⟩
  algebraMap_mem':=by
    intro c
    exact ⟨fun _=>c,SphereHomSum.term 0 (sphereHom_const c),by simp⟩

lemma sphereHomAlgebra_separates (d:ℕ):(sphereHomAlgebra d).SeparatesPoints := by
  intro u v huv
  have h : ∃ i:Fin d,u.1 i≠v.1 i:=by
    by_contra! h
    apply huv
    apply Subtype.ext
    exact PiLp.ext h
  obtain ⟨i,hi⟩:=h
  let F:C(UnitSphere d,ℝ):=⟨fun x=>x.1 i,(sphere_coord_proj_contDiff (n:=1) i).continuous.comp continuous_subtype_val⟩
  have hF:F∈sphereHomAlgebra d:=by
    change ∃ f:Space d→ℝ,SphereHomSum d f ∧ ∀ u:UnitSphere d,F u=f u.1
    exact ⟨fun x=>x i,SphereHomSum.term 1 (sphereHom_coord i),by simp [F]⟩
  exact ⟨F,⟨F,hF,rfl⟩,hi⟩

/-- On the genuine compact sphere every continuous scalar function can be
uniformly approximated by finite sums of actual harmonic restrictions. -/
theorem sphereHarmSum_uniform_dense {d:ℕ} (hd:0<d) {f:UnitSphere d→ℝ}
    (hf:Continuous f) {ε:ℝ} (hε:0<ε):
    ∃ g:UnitSphere d→ℝ,SphereHarmSum d g ∧ ∀ u,|g u-f u|<ε := by
  letI : CompactSpace (UnitSphere d):=isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  obtain ⟨g,hnear⟩:=ContinuousMap.exists_mem_subalgebra_near_continuous_of_separatesPoints
    (sphereHomAlgebra d) (sphereHomAlgebra_separates d) f hf ε hε
  have hg:=g.property
  change ∃ F:Space d→ℝ,SphereHomSum d F ∧ ∀ u:UnitSphere d,(g: C(UnitSphere d,ℝ)) u=F u.1 at hg
  obtain ⟨F,hF,he⟩:=hg
  refine ⟨fun u=>F u.1,hF.restrict hd,?_⟩
  intro u
  change |F u.1-f u|<ε
  rw [←he u]
  have h:=hnear u
  simpa [Real.norm_eq_abs,abs_sub_comm] using h

-- Auxiliary axiom audit in scripts/auxiliary.json
end
end R248.Actual

end

/-! ## R248.ActualSphereHilbertBasis -/

@[expose] public section
namespace R248.Actual
open Set Filter MeasureTheory Finset
open scoped Topology RealInnerProductSpace InnerProductSpace ENNReal
noncomputable section
set_option maxHeartbeats 1000000

local instance sphereCompact (d:ℕ):CompactSpace (UnitSphere d):=
  isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
local instance sphereProbability (d:ℕ) [Fact (0<d)]:IsProbabilityMeasure (sphereProb d):=
  sphereProb_probability Fact.out

abbrev SphereL2 (d:ℕ):=Lp ℝ 2 (sphereProb d)
def sphereHarmonicContinuous (d l:ℕ):sphereHarmonicSubspace d l→ₗ[ℝ] C(UnitSphere d,ℝ) where
  toFun f:=⟨fun u=>f.1.1 u.1,f.1.2.smooth.continuous.comp continuous_subtype_val⟩
  map_add':=by intro f g;ext u;rfl
  map_smul':=by intro c f;ext u;rfl

def sphereHarmonicToLp (d l:ℕ) [Fact (0<d)]:
    sphereHarmonicSubspace d l→ₗ[ℝ] SphereL2 d :=
  (ContinuousMap.toLp 2 (sphereProb d) ℝ).toLinearMap.comp (sphereHarmonicContinuous d l)

def sphereHarmonicImage (d l:ℕ) [Fact (0<d)]:Submodule ℝ (SphereL2 d):=
  LinearMap.range (sphereHarmonicToLp d l)

local instance sphereHarmonicImageFinite (d l:ℕ) [Fact (0<d)]:
    FiniteDimensional ℝ (sphereHarmonicImage d l):=by
  letI:=sphereHarmonicSubspace_finiteDimensional d l
  unfold sphereHarmonicImage
  infer_instance

abbrev SphereHarmonicIndex (d:ℕ) [Fact (0<d)] :=
  Σ l:ℕ,Fin (Module.finrank ℝ (sphereHarmonicImage d l))

def sphereDegreeBasis (d l:ℕ) [Fact (0<d)] :
    OrthonormalBasis (Fin (Module.finrank ℝ (sphereHarmonicImage d l))) ℝ (sphereHarmonicImage d l):=
  stdOrthonormalBasis ℝ _

def sphereHarmonicBasisVector (d:ℕ) [Fact (0<d)] (k:SphereHarmonicIndex d):SphereL2 d :=
  (sphereDegreeBasis d k.1 k.2).1

lemma sphereHarmonicBasisVector_mem (d:ℕ) [Fact (0<d)] (k:SphereHarmonicIndex d):
    sphereHarmonicBasisVector d k∈sphereHarmonicImage d k.1:=(sphereDegreeBasis d k.1 k.2).2

def sphereHarmonicBasisFunction (d:ℕ) [Fact (0<d)] (k:SphereHarmonicIndex d):sphereHarmonicSubspace d k.1:=
  Classical.choose (sphereHarmonicBasisVector_mem d k)
lemma sphereHarmonicBasisFunction_eq (d:ℕ) [Fact (0<d)] (k:SphereHarmonicIndex d):
    sphereHarmonicToLp d k.1 (sphereHarmonicBasisFunction d k)=sphereHarmonicBasisVector d k :=
  Classical.choose_spec (sphereHarmonicBasisVector_mem d k)

lemma sphereHarmonicToLp_inner {d l m:ℕ} [Fact (0<d)] (f:sphereHarmonicSubspace d l)
    (g:sphereHarmonicSubspace d m):
    ⟪sphereHarmonicToLp d l f,sphereHarmonicToLp d m g⟫_ℝ =
      ∫ u:UnitSphere d,f.1.1 u.1*g.1.1 u.1 ∂sphereProb d :=by
  unfold sphereHarmonicToLp
  rw [LinearMap.comp_apply,LinearMap.comp_apply,ContinuousLinearMap.coe_coe,
    ContinuousMap.inner_toLp]
  simp [sphereHarmonicContinuous,mul_comm]

lemma sphereHarmonicToLp_orthogonal {d l m:ℕ} [Fact (0<d)] (hlm:l≠m)
    (f:sphereHarmonicSubspace d l) (g:sphereHarmonicSubspace d m):
    ⟪sphereHarmonicToLp d l f,sphereHarmonicToLp d m g⟫_ℝ=0 :=by
  rw [sphereHarmonicToLp_inner]
  have hd:0<d:=Fact.out
  have h:=sphereHarmonic_orthogonal hd hlm (sphereHarmonicSubspace_harmonic f) (sphereHarmonicSubspace_harmonic g)
  rw [sphereSurface_integral_eq hd] at h
  exact (mul_eq_zero.mp h).resolve_left (sphereArea_pos hd).ne'

theorem sphereHarmonicBasis_orthonormal (d:ℕ) [Fact (0<d)]:
    Orthonormal ℝ (sphereHarmonicBasisVector d) :=by
  classical
  rw [orthonormal_iff_ite]
  rintro ⟨l,i⟩ ⟨m,j⟩
  by_cases he:l=m
  · subst m
    have h:=orthonormal_iff_ite.mp (sphereDegreeBasis d l).orthonormal i j
    simpa [sphereHarmonicBasisVector] using h
  · have h:=sphereHarmonicToLp_orthogonal he (sphereHarmonicBasisFunction d ⟨l,i⟩)
      (sphereHarmonicBasisFunction d ⟨m,j⟩)
    have h1:=sphereHarmonicBasisFunction_eq d ⟨l,i⟩
    have h2:=sphereHarmonicBasisFunction_eq d ⟨m,j⟩
    dsimp only at h1 h2
    rw [h1,h2] at h
    rw [h,if_neg]
    intro hh
    exact he (congrArg Sigma.fst hh)

lemma sphereHarmonicImage_mem_span (d l:ℕ) [Fact (0<d)] (x:sphereHarmonicImage d l):
    x.1∈Submodule.span ℝ (range (sphereHarmonicBasisVector d)) :=by
  have he:(∑ i,(sphereDegreeBasis d l).repr x i • sphereHarmonicBasisVector d ⟨l,i⟩)=x.1:=by
    have h:=congrArg Subtype.val ((sphereDegreeBasis d l).sum_repr x)
    simpa [sphereHarmonicBasisVector] using h
  rw [←he]
  apply Submodule.sum_mem
  intro i hi
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨l,i⟩,rfl⟩)

lemma sphereHarmSum_continuous {d:ℕ} {f:UnitSphere d→ℝ} (hf:SphereHarmSum d f):
    Continuous f :=by
  induction hf with
  | zero=>exact continuous_const
  | add _ _ h1 h2=>exact h1.add h2
  | term l h=>exact h.1.smooth.continuous.comp continuous_subtype_val

lemma sphereHarmSum_toLp_span {d:ℕ} [Fact (0<d)] {f:UnitSphere d→ℝ} (hf:SphereHarmSum d f):
    ContinuousMap.toLp 2 (sphereProb d) ℝ ⟨f,sphereHarmSum_continuous hf⟩∈
      Submodule.span ℝ (range (sphereHarmonicBasisVector d)) :=by
  induction hf with
  | zero=>
    have h:(⟨fun _:UnitSphere d=>0,continuous_const⟩:C(UnitSphere d,ℝ))=0:=by ext; rfl
    rw [h,map_zero]
    exact Submodule.zero_mem _
  | @add f g hf hg h1 h2=>
    have he:(⟨fun u=>f u+g u,(sphereHarmSum_continuous hf).add (sphereHarmSum_continuous hg)⟩:C(UnitSphere d,ℝ))=
      (⟨f,sphereHarmSum_continuous hf⟩:C(UnitSphere d,ℝ))+⟨g,sphereHarmSum_continuous hg⟩:=by ext; rfl
    rw [he,map_add]
    exact Submodule.add_mem _ h1 h2
  | @term l f hf=>
    let F:sphereHarmonicSubspace d l:=⟨⟨f,hf.1⟩,hf.2⟩
    let x:sphereHarmonicImage d l:=⟨sphereHarmonicToLp d l F,⟨F,rfl⟩⟩
    exact sphereHarmonicImage_mem_span d l x

/-- The entire genuine L² sphere is generated by the countable collection of
orthonormal bases of actual finite-dimensional harmonic subspaces. -/
theorem sphereHarmonicBasis_dense (d:ℕ) [Fact (0<d)]:
    ⊤≤(Submodule.span ℝ (range (sphereHarmonicBasisVector d))).topologicalClosure :=by
  let M:=Submodule.span ℝ (range (sphereHarmonicBasisVector d))
  have hd:0<d:=Fact.out
  have hDense: DenseRange (ContinuousMap.toLp 2 (sphereProb d) ℝ : C(UnitSphere d,ℝ)→L[ℝ] SphereL2 d):=
    ContinuousMap.toLp_denseRange _ _ ℝ (by norm_num)
  have hmem:∀ f:C(UnitSphere d,ℝ),ContinuousMap.toLp 2 (sphereProb d) ℝ f∈M.topologicalClosure :=by
    intro f
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    obtain ⟨g,hg,hnear⟩:=sphereHarmSum_uniform_dense hd f.continuous (ε:=ε/2) (by positivity)
    let gc:C(UnitSphere d,ℝ):=⟨g,sphereHarmSum_continuous hg⟩
    refine ⟨ContinuousMap.toLp 2 (sphereProb d) ℝ gc,sphereHarmSum_toLp_span hg,?_⟩
    rw [dist_comm,dist_eq_norm,←map_sub]
    have hnorm:‖gc-f‖<ε/2:=(ContinuousMap.norm_lt_iff _ (by positivity)).mpr (fun u=>by
      rw [ContinuousMap.sub_apply,Real.norm_eq_abs]
      change |g u-f u| < ε/2
      exact hnear u)
    have hOp:‖(ContinuousMap.toLp 2 (sphereProb d) ℝ : C(UnitSphere d,ℝ)→L[ℝ] SphereL2 d)‖≤1:=by
      have h:=ContinuousMap.toLp_norm_le (μ:=sphereProb d) (p:=2) (𝕜:=ℝ) (E:=ℝ)
      simpa [measureUnivNNReal,sphereProb_univ hd] using h
    calc
      _≤‖(ContinuousMap.toLp 2 (sphereProb d) ℝ : C(UnitSphere d,ℝ)→L[ℝ] SphereL2 d)‖*‖gc-f‖:=
        ContinuousLinearMap.le_opNorm _ _
      _≤‖gc-f‖:=by simpa using mul_le_mul_of_nonneg_right hOp (norm_nonneg (gc-f))
      _<ε:=hnorm.trans_le (by linarith)
  intro x _
  exact (closure_minimal (Set.range_subset_iff.mpr hmem) M.isClosed_topologicalClosure) (hDense x)

def sphereHilbertBasis (d:ℕ) [Fact (0<d)]:HilbertBasis (SphereHarmonicIndex d) ℝ (SphereL2 d) :=
  HilbertBasis.mk (sphereHarmonicBasis_orthonormal d) (sphereHarmonicBasis_dense d)

lemma sphereHilbertBasis_apply (d:ℕ) [Fact (0<d)] (k:SphereHarmonicIndex d):
    sphereHilbertBasis d k=sphereHarmonicBasisVector d k:=by
  change (HilbertBasis.mk (sphereHarmonicBasis_orthonormal d) (sphereHarmonicBasis_dense d)) k=_
  rw [HilbertBasis.coe_mk]

-- Auxiliary axiom audit in scripts/auxiliary.json
-- Auxiliary axiom audit in scripts/auxiliary.json
end
end R248.Actual

end

