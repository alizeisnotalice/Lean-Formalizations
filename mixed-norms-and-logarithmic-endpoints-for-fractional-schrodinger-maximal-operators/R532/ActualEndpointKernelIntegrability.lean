module
public import R532.ActualKernelTruncationLimit

@[expose] public section
namespace R532
open MeasureTheory Set Filter
open scoped Classical ENNReal NNReal Topology Interval ContDiff
noncomputable section
set_option maxHeartbeats 3000000

def actualNearKernelMajorant (α s γ κ τ r:ℝ):ℝ:=
  r^(-actualKernelKappa α s)/actualLogWeight γ κ τ (1/r)

theorem actualNearKernelMajorant_pos (α s γ κ τ:ℝ){r:ℝ}(hr:0<r):
    0<actualNearKernelMajorant α s γ κ τ r:=
  div_pos (Real.rpow_pos_of_pos hr _) (actualLogWeight_pos γ κ τ _)

theorem actualNearKernelMajorant_continuousOn (α s γ κ τ:ℝ):
    ContinuousOn (actualNearKernelMajorant α s γ κ τ) (Ioi 0):=by
  unfold actualNearKernelMajorant
  have H:ContinuousOn (fun r:ℝ=>1/r) (Ioi 0):=continuousOn_const.div continuousOn_id (fun x hx=>hx.ne')
  have hId:ContinuousOn (fun x:ℝ=>x) (Ioi 0):=continuousOn_id
  exact ((hId.rpow_const (fun x hx=>Or.inl (show 0<x from hx).ne')).div
    ((actualLogWeight_smooth γ κ τ).continuous.comp_continuousOn H) (fun r _=>(actualLogWeight_pos γ κ τ _).ne'))

theorem actualNearKernelMajorant_integrable_power {α s:ℝ}(hα:0<α)(hα1:α<1)(hs:α/2<s)(γ κ τ:ℝ):
    IntegrableOn (actualNearKernelMajorant α s γ κ τ) (Ioc (0:ℝ) (1/2)):=by
  have hs0:0<s:=by linarith
  have hk:actualKernelKappa α s<1:=by
    unfold actualKernelKappa
    exact max_lt_iff.mpr ⟨by linarith,(div_lt_iff₀ (sub_pos.mpr hα1)).2 (by linarith)⟩
  let ε:=(1-actualKernelKappa α s)/2
  have hε:0<ε:=by dsimp[ε];positivity
  have hek:-actualKernelKappa α s-ε> -1:=by dsimp[ε];linarith
  obtain ⟨P,hP,hPot⟩:=actualLogWeight_potter γ κ τ hε
  let W:=actualLogWeight γ κ τ 1
  have hW:0<W:=actualLogWeight_pos γ κ τ 1
  have HP:=intervalIntegral.intervalIntegrable_rpow' (r:= -actualKernelKappa α s-ε)
    (a:=0) (b:=1/2) hek
  have hCont:ContinuousOn (actualNearKernelMajorant α s γ κ τ) (Ioc (0:ℝ) (1/2)):=
    (actualNearKernelMajorant_continuousOn α s γ κ τ).mono Ioc_subset_Ioi_self
  exact (HP.1.const_mul (P/W)).mono' (hCont.aestronglyMeasurable measurableSet_Ioc) (by
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioc] with r hr
    have hr0:0<r:=hr.1
    have hN:1≤1/r:=(le_div_iff₀ hr0).2 (by linarith [hr.2])
    have H:=hPot 1 (1/r) le_rfl hN
    have hMax:max (((1:ℝ)/(1/r))^ε) (((1/r)/1)^ε)=(1/r)^ε:=by
      rw [div_one,max_eq_right]
      apply Real.rpow_le_rpow (by positivity) _ hε.le
      have H:1/(1/r)=r:=by field_simp
      rw [H]
      exact (hr.2.trans (by norm_num)).trans hN
    rw [hMax] at H
    have HR:(1/r)^ε=r^(-ε):=by rw [one_div,Real.inv_rpow hr0.le,Real.rpow_neg hr0.le]
    rw [HR] at H
    have hR:1/actualLogWeight γ κ τ (1/r)≤P/W*r^(-ε):=by
      have H' : W/actualLogWeight γ κ τ (1/r)≤P*r^(-ε):=H
      have H'' := div_le_div_of_nonneg_right H' hW.le
      refine (le_of_eq ?_).trans (H''.trans_eq ?_)
      · field_simp [hW.ne']
      · ring
    rw [Real.norm_eq_abs,abs_of_pos (actualNearKernelMajorant_pos α s γ κ τ hr0)]
    unfold actualNearKernelMajorant
    calc
      _=r^(-actualKernelKappa α s)*(1/actualLogWeight γ κ τ (1/r)):=by ring
      _≤r^(-actualKernelKappa α s)*(P/W*r^(-ε)):=mul_le_mul_of_nonneg_left hR (Real.rpow_nonneg hr0.le _)
      _=_:=by rw [←mul_assoc,mul_comm (r^(-actualKernelKappa α s)),mul_assoc,←Real.rpow_add hr0];ring)

def actualLogCriticalDensity (γ r:ℝ):ℝ:=r⁻¹*(Real.log (1/r))^(-γ)

theorem actualLogCritical_integrable {γ:ℝ}(hγ:1<γ):
    IntegrableOn (actualLogCriticalDensity γ) (Ioc (0:ℝ) (1/2)):=by
  let F:ℝ→ℝ:=fun r=>(Real.log (1/r))^(1-γ)/(γ-1)
  have hD(r:ℝ)(hr:0<r)(hr1:r<1):HasDerivAt F (actualLogCriticalDensity γ r) r:=by
    have hL:0<Real.log (1/r):=Real.log_pos ((lt_div_iff₀ hr).2 (by simpa using hr1))
    have H:HasDerivAt (fun x:ℝ=>Real.log (1/x)) (-1/r) r:=by
      have H':=(((hasDerivAt_id r).inv hr.ne').log (inv_ne_zero hr.ne'))
      convert H' using 1
      · funext x;simp [one_div]
      · simp only [id_eq,Pi.inv_apply]; field_simp <;> ring
    have HH:=((Real.hasDerivAt_rpow_const (p:=1-γ) (Or.inl hL.ne')).comp r H).div_const (γ-1)
    have H':HasDerivAt F ((1-γ)*(Real.log (1/r))^(1-γ-1)*(-1/r)/(γ-1)) r:=HH
    convert H' using 1
    unfold actualLogCriticalDensity
    rw [show 1-γ-1= -γ by ring]
    field_simp [show γ-1≠0 by linarith] <;> ring
  have hC : ContinuousOn (actualLogCriticalDensity γ) (Ioo (0:ℝ) 1):=by
    unfold actualLogCriticalDensity
    have H:ContinuousOn (fun r:ℝ=>1/r) (Ioo (0:ℝ) 1):=continuousOn_const.div continuousOn_id (fun x hx=>hx.1.ne')
    have H':ContinuousOn (fun r:ℝ=>Real.log (1/r)) (Ioo (0:ℝ) 1):=
      H.log (fun x hx=>(div_pos zero_lt_one hx.1).ne')
    have hId:ContinuousOn (fun x:ℝ=>x) (Ioo 0 1):=continuousOn_id
    exact (hId.inv₀ (fun x hx=>hx.1.ne')).mul
      (H'.rpow_const (fun x hx=>Or.inl (Real.log_pos ((lt_div_iff₀ hx.1).2 (by simpa using hx.2))).ne'))
  let a:ℝ→ℝ:=fun L=>1/(max 2 L)
  have ha0(L:ℝ):0<a L:=one_div_pos.mpr (zero_lt_two.trans_le (le_max_left _ _))
  have ha1(L:ℝ):a L≤1/2:=one_div_le_one_div_of_le (by norm_num) (le_max_left _ _)
  have haT:Tendsto a atTop (𝓝 0):=by
    have hM:Tendsto (fun L:ℝ=>max 2 L) atTop atTop:=tendsto_atTop_mono (fun x=>le_max_right _ _) tendsto_id
    simpa only [a,one_div,Function.comp_def] using tendsto_inv_atTop_zero.comp hM
  apply integrableOn_Ioc_of_intervalIntegral_norm_bounded_left (I:=F (1/2)) (a:=a) (l:=(atTop:Filter ℝ))
  · intro L
    have H:ContinuousOn (actualLogCriticalDensity γ) (Icc (a L) (1/2)):=
      hC.mono (fun x hx=>⟨(ha0 L).trans_le hx.1,hx.2.trans_lt (by norm_num)⟩)
    exact H.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  · exact haT
  · apply Eventually.of_forall
    intro L
    have HC:ContinuousOn (actualLogCriticalDensity γ) (Icc (a L) (1/2)):=(hC.mono (fun x hx=>⟨(ha0 L).trans_le hx.1,hx.2.trans_lt (by norm_num)⟩))
    have hI:IntervalIntegrable (actualLogCriticalDensity γ) volume (a L) (1/2):=HC.intervalIntegrable_of_Icc (ha1 L)
    have hEq:(∫r in a L..1/2,actualLogCriticalDensity γ r)=F (1/2)-F (a L):=by
      apply intervalIntegral.integral_eq_sub_of_hasDerivAt _ hI
      intro r hr
      have hr':r∈Icc (a L) (1/2):=by rw [←uIcc_of_le (ha1 L)];exact hr
      exact hD r ((ha0 L).trans_le hr'.1) (hr'.2.trans_lt (by norm_num))
    have hF:0≤F (a L):=div_nonneg (Real.rpow_nonneg
      (Real.log_nonneg ((le_div_iff₀ (ha0 L)).2 (by linarith [ha1 L]))) _) (by linarith)
    have hEq' : (∫r in Ioc (a L) (1/2),‖actualLogCriticalDensity γ r‖)=∫r in a L..1/2,actualLogCriticalDensity γ r:=by
      rw [intervalIntegral.integral_of_le (ha1 L)]
      apply setIntegral_congr_fun measurableSet_Ioc
      intro r hr
      dsimp only
      rw [Real.norm_eq_abs,abs_of_nonneg]
      unfold actualLogCriticalDensity
      exact mul_nonneg (inv_nonneg.mpr ((ha0 L).trans hr.1).le) (Real.rpow_nonneg
        (Real.log_nonneg ((le_div_iff₀ ((ha0 L).trans hr.1)).2 (by linarith [hr.2]))) _)
    rw [hEq',hEq]
    exact sub_le_self _ hF

theorem actualNearKernelMajorant_integrable_log {α γ:ℝ}(hα:0<α)(hα1:α<1)(hγ:1<γ):
    IntegrableOn (actualNearKernelMajorant α (α/2) γ 0 0) (Ioc (0:ℝ) (1/2)):=by
  have hk:actualKernelKappa α (α/2)=1:=by
    unfold actualKernelKappa
    have H:(1-α/2-α/2)/(1-α)=1:=by rw [show 1-α/2-α/2=1-α by ring,div_self (sub_pos.mpr hα1).ne']
    rw [H,max_eq_right (by linarith)]
  have hCont:ContinuousOn (actualNearKernelMajorant α (α/2) γ 0 0) (Ioc (0:ℝ) (1/2)):=
    (actualNearKernelMajorant_continuousOn α (α/2) γ 0 0).mono Ioc_subset_Ioi_self
  exact (actualLogCritical_integrable hγ).mono' (hCont.aestronglyMeasurable measurableSet_Ioc)
    (by filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioc] with r hr
        have hr0:0<r:=hr.1
        have hN:1≤1/r:=(le_div_iff₀ hr0).2 (by linarith [hr.2])
        have H:Real.log (1/r)≤actualLogLevel 1 (1/r):=actualLogLevel_one_ge_log hN
        have Hpos:0<Real.log (1/r):=Real.log_pos ((lt_div_iff₀ hr0).2 (by linarith [hr.2]))
        rw [Real.norm_eq_abs,abs_of_pos (actualNearKernelMajorant_pos _ _ _ _ _ hr0)]
        unfold actualNearKernelMajorant actualLogCriticalDensity actualLogWeight
        rw [hk,Real.rpow_neg_one,Real.rpow_zero,mul_one,Real.rpow_zero,mul_one]
        rw [div_eq_mul_inv,←Real.rpow_neg (actualLogLevel_pos 1 _).le]
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos Hpos H (by linarith)) (inv_nonneg.mpr hr0.le))

end
end R532
