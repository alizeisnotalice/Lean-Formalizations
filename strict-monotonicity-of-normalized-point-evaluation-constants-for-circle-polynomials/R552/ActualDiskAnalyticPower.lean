module
public import R552.ActualDiskFactorization
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R552
open Set Filter Topology MeasureTheory Polynomial
open scoped ENNReal BigOperators ComplexConjugate

/-- The actual branch normalized at zero, defined by the sum of the principal logs
of the linear factors. Each factor has positive real part on a larger disk. -/
def diskFactorLog (α : Multiset ℂ) (w : ℂ) : ℂ :=
  (α.map fun t => Complex.log (1-conj t*w)).sum

def diskAnalyticLog (α : Multiset ℂ) (p r : ℝ) (w : ℂ) : ℂ :=
  ((p/2:ℝ):ℂ)*diskFactorLog α w-((1+(α.card:ℝ)*p/2:ℝ):ℂ)*
    Complex.log (1-(r:ℂ)*w)

def diskAnalyticPower (α : Multiset ℂ) (p r : ℝ) (w : ℂ) : ℂ :=
  Complex.exp (diskAnalyticLog α p r w)

theorem diskFactor_re_pos {t w : ℂ} (h : ‖t‖*‖w‖<1) :
    0<(1-conj t*w).re := by
  have hle := Complex.re_le_norm (conj t*w)
  rw [norm_mul,Complex.norm_conj] at hle
  simp only [Complex.sub_re,Complex.one_re]
  linarith

theorem diskFactor_slit {t w : ℂ} (h : ‖t‖*‖w‖<1) :
    1-conj t*w∈Complex.slitPlane := by
  have h' := diskFactor_re_pos h
  exact Or.inl h'

theorem diskFactorLog_analyticAt (α : Multiset ℂ) {w : ℂ}
    (hα : ∀ t∈α,‖t‖*‖w‖<1) : AnalyticAt ℂ (diskFactorLog α) w := by
  induction α using Multiset.induction_on with
  | empty =>
    have h : diskFactorLog 0 = (fun _ :ℂ=>(0:ℂ)) := by funext _; simp [diskFactorLog]
    rw [h]; exact analyticAt_const
  | cons t α ih => 
    have ht := hα t (Multiset.mem_cons_self _ _)
    have htail : ∀ s∈α,‖s‖*‖w‖<1 := fun s hs => hα s (Multiset.mem_cons_of_mem hs)
    have hf : AnalyticAt ℂ (fun z : ℂ => 1-conj t*z) w :=
      analyticAt_const.sub (analyticAt_const.mul analyticAt_id)
    have hlog : AnalyticAt ℂ Complex.log (1-conj t*w) := analyticAt_clog (diskFactor_slit ht)
    have hcomp : AnalyticAt ℂ (fun z : ℂ=> Complex.log (1-conj t*z)) w := AnalyticAt.comp (g:=Complex.log) (f:=fun z : ℂ=>1-conj t*z) hlog hf
    rw [show diskFactorLog (t::ₘα) = (fun z:ℂ=>Complex.log (1-conj t*z))+diskFactorLog α by funext z; simp [diskFactorLog]]
    exact hcomp.add (ih htail)

theorem diskAnalyticPower_analyticAt (α : Multiset ℂ) (p r : ℝ) {w : ℂ}
    (hα : ∀ t∈α,‖t‖*‖w‖<1) (hr : |r| * ‖w‖<1) :
    AnalyticAt ℂ (diskAnalyticPower α p r) w := by
  have hr' : ‖(r:ℂ)‖*‖w‖<1 := by simpa using hr
  have hslit : 1-(r:ℂ)*w∈Complex.slitPlane := by
    simpa using diskFactor_slit (t:=(r:ℂ)) hr'
  have hf : AnalyticAt ℂ (fun z : ℂ => 1-(r:ℂ)*z) w :=
    analyticAt_const.sub (analyticAt_const.mul analyticAt_id)
  unfold diskAnalyticPower diskAnalyticLog
  have hlog : AnalyticAt ℂ Complex.log (1-(r:ℂ)*w) := analyticAt_clog hslit
  have hcomp : AnalyticAt ℂ (fun z : ℂ=> Complex.log (1-(r:ℂ)*z)) w := AnalyticAt.comp (g:=Complex.log) (f:=fun z : ℂ=>1-(r:ℂ)*z) hlog hf
  have hInner : AnalyticAt ℂ (diskAnalyticLog α p r) w := (analyticAt_const.mul (diskFactorLog_analyticAt α hα)).sub (analyticAt_const.mul hcomp)
  exact AnalyticAt.comp (g:=Complex.exp) (f:=diskAnalyticLog α p r) (analyticAt_cexp) hInner

theorem diskAnalyticPower_zero (α : Multiset ℂ) (p r : ℝ) :
    diskAnalyticPower α p r 0=1 := by
  simp [diskAnalyticPower,diskAnalyticLog,diskFactorLog]

theorem diskAnalyticPower_ne_zero (α : Multiset ℂ) (p r : ℝ) (w : ℂ) :
    diskAnalyticPower α p r w≠0 := Complex.exp_ne_zero _

theorem diskFactorLog_real (α : Multiset ℂ) {w : ℂ} (hα : ∀ t∈α,‖t‖*‖w‖<1) :
    (diskFactorLog α w).re=Real.log ‖(α.map fun t => 1-conj t*w).prod‖ := by
  induction α using Multiset.induction_on with
  | empty => simp [diskFactorLog]
  | cons t α ih => 
    have ht := diskFactor_re_pos (hα t (Multiset.mem_cons_self _ _))
    have ht' : (1-conj t*w)≠0 := fun h => by simp [h] at ht
    have htail : ∀ s∈α,‖s‖*‖w‖<1 := fun s hs => hα s (Multiset.mem_cons_of_mem hs)
    have hn : (α.map fun s => 1-conj s*w).prod≠0 := by
      apply Multiset.prod_ne_zero
      intro hx
      obtain ⟨s,hs,he⟩ := Multiset.mem_map.mp hx
      have H := diskFactor_re_pos (htail s hs)
      rw [he,Complex.zero_re] at H
      exact lt_irrefl _ H
    rw [show diskFactorLog (t::ₘα) w=Complex.log (1-conj t*w)+diskFactorLog α w by simp [diskFactorLog]]
    rw [Complex.add_re,Complex.log_re,ih htail,Multiset.map_cons,Multiset.prod_cons,norm_mul,
      Real.log_mul (norm_ne_zero_iff.mpr ht') (norm_ne_zero_iff.mpr hn)]

theorem diskAnalyticPower_norm_sq {n : ℕ} (α : Multiset ℂ) (p r : ℝ)
    (hcard : α.card=n) {A : Polynomial ℂ}
    (hfac : ∀ w : ℂ,A.eval w=(α.map fun t => 1-conj t*w).prod)
    {w : ℂ} (hα : ∀ t∈α,‖t‖*‖w‖<1) (hr : |r| * ‖w‖<1) :
    ‖diskAnalyticPower α p r w‖^2=‖A.eval w‖^p/‖1-(r:ℂ)*w‖^(2+(n:ℝ)*p) := by
  have hn : ‖A.eval w‖>0 := by
    rw [hfac]
    apply norm_pos_iff.mpr
    apply Multiset.prod_ne_zero
    intro hx
    obtain ⟨t,ht,he⟩ := Multiset.mem_map.mp hx
    have H := diskFactor_re_pos (hα t ht)
    rw [he,Complex.zero_re] at H
    exact lt_irrefl _ H
  have hr' : ‖(r:ℂ)‖*‖w‖<1 := by simpa using hr
  have hd : ‖1-(r:ℂ)*w‖>0 := by
    apply norm_pos_iff.mpr
    have H := diskFactor_re_pos (t:=(r:ℂ)) hr'
    intro h; simp [h] at H
  unfold diskAnalyticPower diskAnalyticLog
  rw [Complex.norm_exp,Complex.sub_re,Complex.mul_re,Complex.mul_re]
  simp only [Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,Complex.log_re,hcard]
  rw [diskFactorLog_real α hα,←hfac,←Real.exp_natCast_mul]
  rw [show (2:ℕ) * (p/2*Real.log ‖A.eval w‖-(1+(n:ℝ)*p/2)*Real.log ‖1-(r:ℂ)*w‖) = Real.log ‖A.eval w‖*p-Real.log ‖1-(r:ℂ)*w‖*(2+(n:ℝ)*p) by norm_num <;> ring,Real.exp_sub,Real.rpow_def_of_pos hn,Real.rpow_def_of_pos hd]
end R552
