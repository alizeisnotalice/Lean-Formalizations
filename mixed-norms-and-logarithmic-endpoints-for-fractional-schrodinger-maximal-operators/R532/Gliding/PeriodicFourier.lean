module
public import R532.Gliding.PeriodicTest
public import Mathlib.Analysis.PSeries

@[expose] public section
namespace R532
open MeasureTheory Set Filter
open scoped Classical ENNReal Topology
noncomputable section

theorem glidePeriodicCoeff_bounded {f:ℝ→ℂ}(hf:Continuous f):
    ∃C:ℝ,0≤C ∧ ∀k,‖glidePeriodicCoeff f k‖≤C:=by
  obtain ⟨x,hx,hmax⟩:=isCompact_Icc.exists_isMaxOn
    (show (Icc (0:ℝ) (2*Real.pi)).Nonempty from ⟨0,⟨le_rfl,by positivity⟩⟩)
    hf.norm.continuousOn
  refine ⟨‖f x‖,norm_nonneg _,?_⟩
  intro k
  unfold glidePeriodicCoeff
  rw [norm_smul,Real.norm_of_nonneg (by positivity)]
  have h:=intervalIntegral.norm_integral_le_of_norm_le_const (a:=0) (b:=2*Real.pi)
    (f:=fun y=>f y*actualPhaseExp (fun t=>-(k:ℝ)*t) y) (C:=‖f x‖) ?_
  · rw [sub_zero,abs_of_nonneg (by positivity)] at h
    exact (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq (by field_simp)
  · intro y hy
    rw [uIoc_of_le (by positivity : (0:ℝ)≤2*Real.pi)] at hy
    rw [norm_mul,actualPhaseExp_norm,mul_one]
    exact hmax (Ioc_subset_Icc_self hy)

theorem glidePeriodicCoeff_cube {f:ℝ→ℂ}(hf:ContDiff ℝ 3 f)
    (hp:Function.Periodic f (2*Real.pi)):
    ∃C:ℝ,0≤C ∧ ∀k:ℤ,|(k:ℝ)| ^3*‖glidePeriodicCoeff f k‖≤C:=by
  have hf₁:ContDiff ℝ 2 (deriv f):=hf.deriv'
  have hf₂:ContDiff ℝ 1 (deriv (deriv f)):=hf₁.deriv'
  have hf₃:Continuous (deriv (deriv (deriv f))):=hf₂.continuous_deriv_one
  obtain ⟨C,hC,hU⟩:=glidePeriodicCoeff_bounded hf₃
  refine ⟨C,hC,?_⟩
  intro k
  have h₁:=glidePeriodicCoeff_derivative f (hf.of_le (by norm_num)) hp k
  have h₂:=glidePeriodicCoeff_derivative (deriv f) (hf₁.of_le (by norm_num)) (glidePeriodicCoeff_periodic_deriv hp) k
  have h₃:=glidePeriodicCoeff_derivative (deriv (deriv f)) hf₂ (glidePeriodicCoeff_periodic_deriv (glidePeriodicCoeff_periodic_deriv hp)) k
  have H:=hU k
  rw [h₃,h₂,h₁] at H
  simp only [norm_mul,Complex.norm_I,mul_one,Complex.norm_intCast] at H
  convert H using 1 <;> ring

theorem glidePeriodicCoeff_normsummable {f:ℝ→ℂ}(hf:ContDiff ℝ 3 f)
    (hp:Function.Periodic f (2*Real.pi)):
    Summable (fun k:ℤ=> (1+|(k:ℝ)|)*‖glidePeriodicCoeff f k‖):=by
  obtain ⟨C,hC,hU⟩:=glidePeriodicCoeff_cube hf hp
  have H:= (Real.summable_abs_int_rpow (b:=2) (by norm_num)).mul_left (2*C)
  apply H.of_norm_bounded_eventually
  filter_upwards [show ∀ᶠ k:ℤ in Filter.cofinite,k≠0 from Filter.eventually_cofinite_ne 0] with k hk
  have hk₁:1≤|(k:ℝ)|:=by rw [← Int.cast_abs];exact_mod_cast Int.one_le_abs hk
  have hk₀:0 < |(k:ℝ)|:=zero_lt_one.trans_le hk₁
  rw [Real.norm_of_nonneg (by positivity),show -(2:ℝ)= -((2:ℕ):ℝ) by norm_num,Real.rpow_neg hk₀.le,Real.rpow_natCast]
  have hC':|(k:ℝ)| ^3*‖glidePeriodicCoeff f k‖≤C:=hU k
  rw [← div_eq_mul_inv,le_div_iff₀ (sq_pos_of_pos hk₀)]
  calc
    _ ≤ (2*|(k:ℝ)|)*‖glidePeriodicCoeff f k‖*|(k:ℝ)| ^2:=by gcongr;linarith
    _ = 2*(|(k:ℝ)| ^3*‖glidePeriodicCoeff f k‖):=by ring
    _ ≤ _:=mul_le_mul_of_nonneg_left hC' (by norm_num)

theorem glidePeriodicCoeff_summable {f:ℝ→ℂ}(hf:ContDiff ℝ 3 f)(hp:Function.Periodic f (2*Real.pi)):
    Summable (fun k=>‖glidePeriodicCoeff f k‖):=by
  exact (glidePeriodicCoeff_normsummable hf hp).of_nonneg_of_le (fun _=>norm_nonneg _) (fun k=>le_mul_of_one_le_left (norm_nonneg _) (by linarith [abs_nonneg (k:ℝ)]))

instance glidePeriodFact:Fact (0<2*Real.pi):=⟨by positivity⟩

def glidePeriodicLift {f:ℝ→ℂ}(hf:Continuous f)(hp:Function.Periodic f (2*Real.pi)):
    C(AddCircle (2*Real.pi),ℂ) where
  toFun:=hp.lift
  continuous_toFun:=by
    apply (QuotientAddGroup.isQuotientMap_mk (AddSubgroup.zmultiples (2*Real.pi))).continuous_iff.mpr
    change Continuous (fun x:ℝ=> hp.lift (x:AddCircle (2*Real.pi)))
    simpa only [Function.Periodic.lift_coe] using hf

theorem glidePeriodicCoeff_eq {f:ℝ→ℂ}(hf:Continuous f)(hp:Function.Periodic f (2*Real.pi))(k:ℤ):
    AddCircle.fourierCoeff (glidePeriodicLift hf hp) k=glidePeriodicCoeff f k:=by
  rw [AddCircle.fourierCoeff_eq_intervalIntegral _ _ 0,zero_add,one_div]
  unfold glidePeriodicCoeff
  congr 1
  apply intervalIntegral.integral_congr
  intro x hx
  have hE:AddCircle.fourier (-k) (x:AddCircle (2*Real.pi))=actualPhaseExp (fun t=>-(k:ℝ)*t) x:=by
    rw [AddCircle.fourier_coe_apply]
    unfold actualPhaseExp
    congr 1
    push_cast
    have hp':(Real.pi:ℂ)≠0:=by exact_mod_cast Real.pi_pos.ne'
    field_simp
  dsimp only
  rw [hE]
  change actualPhaseExp (fun t=>-(k:ℝ)*t) x * f x=f x*actualPhaseExp (fun t=>-(k:ℝ)*t) x
  exact mul_comm _ _

theorem glidePeriodicCoeff_expansion {f:ℝ→ℂ}(hf:ContDiff ℝ 3 f)(hp:Function.Periodic f (2*Real.pi))(x:ℝ):
    HasSum (fun k:ℤ=>glidePeriodicCoeff f k*actualPhaseExp (fun t=>(k:ℝ)*t) x) (f x):=by
  let F:=glidePeriodicLift hf.continuous hp
  have hS:Summable (AddCircle.fourierCoeff F):=by
    have H:Summable (glidePeriodicCoeff f):=(glidePeriodicCoeff_summable hf hp).of_norm
    convert H using 1
    funext k;exact glidePeriodicCoeff_eq hf.continuous hp k
  have H:=AddCircle.hasSum_fourier_series_apply_of_summable hS (x:AddCircle (2*Real.pi))
  convert H using 1
  funext k
  rw [show AddCircle.fourierCoeff F k=glidePeriodicCoeff f k from glidePeriodicCoeff_eq hf.continuous hp k,
    smul_eq_mul,AddCircle.fourier_coe_apply]
  congr 1
  unfold actualPhaseExp
  congr 1
  push_cast
  have hp':(Real.pi:ℂ)≠0:=by exact_mod_cast Real.pi_pos.ne'
  field_simp
  exact (Function.Periodic.lift_coe hp x).symm

end
end R532
