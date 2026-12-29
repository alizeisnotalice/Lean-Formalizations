module
public import R532.Gliding.JitterSuccess
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section
namespace R532
open MeasureTheory Set Filter Asymptotics
open scoped Classical ENNReal Topology
noncomputable section

def glideRecurrenceM (c N:ℝ):ℕ:=⌊c*Real.log N⌋₊
def glideRecurrenceH (α N:ℝ):ℕ:=⌊N^(α/4)⌋₊
def glideRecurrenceL (c N:ℝ):ℕ:=2*glideRecurrenceM c N+1

theorem glideRecurrenceM_tends {c:ℝ}(hc:0<c):Tendsto (glideRecurrenceM c) atTop atTop:=
  tendsto_nat_floor_atTop.comp (Real.tendsto_log_atTop.const_mul_atTop hc)

theorem glideRecurrenceM_upper {c:ℝ}(hc:0<c)(hc₁:c≤1):
    ∀ᶠ N:ℝ in atTop,(glideRecurrenceM c N:ℝ)≤Real.log N:=by
  filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop 1] with N hN
  unfold glideRecurrenceM
  exact (Nat.floor_le (by positivity : 0≤c*Real.log N)).trans (mul_le_of_le_one_left (by positivity) hc₁)

theorem glideRecurrenceH_tends {α:ℝ}(hα:0<α):Tendsto (glideRecurrenceH α) atTop atTop:=
  tendsto_nat_floor_atTop.comp (tendsto_rpow_atTop (by positivity))

theorem glideRecurrence_truncation_tends {c:ℝ}(hc:0<c):
    Tendsto (fun N:ℝ=>(glideRecurrenceL c N:ℝ)*(glideTestCoeffTotal/(glideRecurrenceM c N:ℝ)^4)) atTop (𝓝 0):=by
  have hM:Tendsto (fun N:ℝ=>(glideRecurrenceM c N:ℝ)) atTop atTop:=tendsto_natCast_atTop_atTop.comp (glideRecurrenceM_tends hc)
  have hT:Tendsto (fun N:ℝ=>3*glideTestCoeffTotal/(glideRecurrenceM c N:ℝ)^3) atTop (𝓝 0):=
    ((tendsto_pow_atTop (by norm_num : (3:ℕ)≠0)).comp hM).const_div_atTop _
  apply squeeze_zero' _ _ hT
  · exact Eventually.of_forall (fun N=>mul_nonneg (by positivity) (div_nonneg glideTestCoeffTotal_nonneg (by positivity)))
  · filter_upwards [hM.eventually_ge_atTop 1] with N hN
    have hm:0<(glideRecurrenceM c N:ℝ):=zero_lt_one.trans_le hN
    have hL:(glideRecurrenceL c N:ℝ)≤3*(glideRecurrenceM c N:ℝ):=by unfold glideRecurrenceL;push_cast;linarith
    calc
      _≤(3*(glideRecurrenceM c N:ℝ))*(glideTestCoeffTotal/(glideRecurrenceM c N:ℝ)^4):=
        mul_le_mul_of_nonneg_right hL (div_nonneg glideTestCoeffTotal_nonneg (by positivity))
      _=_:=by field_simp

theorem glideRecurrence_osc_tends {α β c:ℝ}(hα:0<α)(hβ:0<β)(hc:0<c)(hc₁:c≤1):
    Tendsto (fun N:ℝ=>(glideRecurrenceL c N:ℝ)*glideOscError β (N^(α/2)) (glideRecurrenceM c N)) atTop (𝓝 0):=by
  let C:ℝ:=96*2^(β+1)/β
  have hT:Tendsto (fun N:ℝ=>Real.log N^(β+2)/N^(α/2)) atTop (𝓝 0):=
    (isLittleO_log_rpow_rpow_atTop (β+2) (s:=α/2) (by positivity)).tendsto_div_nhds_zero
  have hTC:Tendsto (fun N:ℝ=>C*(Real.log N^(β+2)/N^(α/2))) atTop (𝓝 0):=by simpa using hT.const_mul C
  apply squeeze_zero' _ _ hTC
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with N hN
    exact mul_nonneg (by positivity) (glideOscError_nonneg hβ (Real.rpow_pos_of_pos hN _) _)
  · filter_upwards [glideRecurrenceM_upper hc hc₁,Real.tendsto_log_atTop.eventually_ge_atTop 1,eventually_gt_atTop (0:ℝ)] with N hM hLog hN
    have hL:(glideRecurrenceL c N:ℝ)≤3*Real.log N:=by unfold glideRecurrenceL;push_cast;linarith
    unfold glideOscError
    calc
      _ ≤ (3*Real.log N)*(32*(2*Real.log N)^(β+1)/(N^(α/2)*β)):=by
        apply mul_le_mul hL _ (by positivity) (by positivity)
        gcongr
        linarith
      _=C*(Real.log N^(β+2)/N^(α/2)):=by
        rw [Real.mul_rpow (by norm_num : (0:ℝ)≤2) (by positivity : 0≤Real.log N)]
        have hP:Real.log N*Real.log N^(β+1)=Real.log N^(β+2):=by
          conv_lhs => lhs;rw [← Real.rpow_one (Real.log N)]
          rw [← Real.rpow_add (zero_lt_one.trans_le hLog)]
          congr 1;ring
        unfold C
        rw [← hP]
        ring

theorem glideRecurrence_error_tends {α β c:ℝ}(hα:0<α)(hβ:0<β)(hc:0<c)(hc₁:c≤1):
    Tendsto (fun N:ℝ=>(glideRecurrenceL c N:ℝ)*glideOneError β (N^(α/2)) (glideRecurrenceM c N)/glideRecurrenceMean) atTop (𝓝 0) ∧
    Tendsto (fun N:ℝ=>(glideRecurrenceL c N:ℝ)*glidePairError β (N^(α/2)) (glideRecurrenceM c N)/glideRecurrenceMean^2) atTop (𝓝 0):=by
  have h₁:=glideRecurrence_truncation_tends hc
  have h₂:=glideRecurrence_osc_tends hα hβ hc hc₁
  constructor
  · have H:= (h₁.add (h₂.const_mul glideTestCoeffTotal)).div_const glideRecurrenceMean
    convert H using 1
    · funext N;unfold glideOneError;ring
    · simp
  · have H:=((h₁.const_mul (1+glideTestCoeffTotal)).add (h₂.const_mul (glideTestCoeffTotal^2))).div_const (glideRecurrenceMean^2)
    convert H using 1
    · funext N;unfold glidePairError;ring
    · simp

theorem glideRecurrence_mean_power {α:ℝ}(hα:0<α):
    ∃c:ℝ,0<c ∧ c≤1 ∧ Tendsto (fun N:ℝ=>(glideRecurrenceH α N:ℝ)*glideRecurrenceMean^glideRecurrenceL c N) atTop atTop:=by
  let q:=glideRecurrenceMean
  have hq:0<q:=glideRecurrenceMean_pos
  have hq₁:q≤1:=glideRecurrenceMean_le_one
  let c:=min 1 (α/(16*(1+|Real.log q|)))
  have hc:0<c:=lt_min zero_lt_one (by positivity)
  have hc₁:c≤1:=min_le_left _ _
  have hC:2*c*(-Real.log q)≤α/8:=by
    have hLog:Real.log q≤0:=Real.log_nonpos hq.le hq₁
    have h:=min_le_right (1:ℝ) (α/(16*(1+|Real.log q|)))
    change c≤_ at h
    have h' := (le_div_iff₀ (show 0<16*(1+|Real.log q|) by positivity)).mp h
    rw [abs_of_nonpos hLog] at h'
    nlinarith
  refine ⟨c,hc,hc₁,?_⟩
  have hH:∀ᶠ N:ℝ in atTop,(1/2)*N^(α/4)≤(glideRecurrenceH α N:ℝ):=by
    filter_upwards [(tendsto_rpow_atTop (show 0<α/4 by positivity)).eventually_ge_atTop 2] with N hN
    have H:=Nat.lt_floor_add_one (N^(α/4))
    unfold glideRecurrenceH
    linarith
  have hT:Tendsto (fun N:ℝ=>(q/2)*N^(α/8)) atTop atTop:=
    (tendsto_rpow_atTop (show 0<α/8 by positivity)).const_mul_atTop (by positivity)
  apply tendsto_atTop_mono' _ _ hT
  filter_upwards [hH,glideRecurrenceM_upper hc hc₁,Real.tendsto_log_atTop.eventually_ge_atTop 0,eventually_gt_atTop (0:ℝ)] with N hH hM hLog hN
  have hm:(glideRecurrenceM c N:ℝ)≤c*Real.log N:=Nat.floor_le (by positivity)
  have hQ:q^glideRecurrenceL c N≥q*N^(-α/8):=by
    have hPow:q^glideRecurrenceL c N=Real.exp ((glideRecurrenceL c N:ℝ)*Real.log q):=by
      rw [← Real.rpow_natCast,Real.rpow_def_of_pos hq,mul_comm]
    rw [hPow,← Real.exp_log hq,Real.rpow_def_of_pos hN,← Real.exp_add]
    apply Real.exp_le_exp.mpr
    unfold glideRecurrenceL
    push_cast
    rw [Real.log_exp]
    have hLogQ:Real.log q≤0:=Real.log_nonpos hq.le hq₁
    have h₁:=mul_le_mul_of_nonpos_right hm hLogQ
    have h₂:=mul_le_mul_of_nonneg_right hC hLog
    linarith
  calc
    _=(1/2*N^(α/4))*(q*N^(-α/8)):=by
      have H:N^(α/4)*N^(-α/8)=N^(α/8):=by rw [← Real.rpow_add hN];congr 1;ring
      linear_combination -(q/2)*H
    _≤_:=mul_le_mul hH hQ (by positivity) (by positivity)

theorem glideRecurrence_budget {α β c:ℝ}(hα:0<α)(hβ:0<β)(hc:0<c)(hc₁:c≤1)
    (hPow:Tendsto (fun N:ℝ=>(glideRecurrenceH α N:ℝ)*glideRecurrenceMean^glideRecurrenceL c N) atTop atTop):
    let x:=fun N:ℝ=>(glideRecurrenceL c N:ℝ)*glideOneError β (N^(α/2)) (glideRecurrenceM c N)/glideRecurrenceMean
    let z:=fun N:ℝ=>(glideRecurrenceL c N:ℝ)*glidePairError β (N^(α/2)) (glideRecurrenceM c N)/glideRecurrenceMean^2
    Tendsto (fun N:ℝ=>Real.exp (x N)/((glideRecurrenceH α N:ℝ)*glideRecurrenceMean^glideRecurrenceL c N*(1-x N)^2)+
      Real.exp (z N)/(1-x N)^2-1) atTop (𝓝 0):=by
  dsimp only
  let x:=fun N:ℝ=>(glideRecurrenceL c N:ℝ)*glideOneError β (N^(α/2)) (glideRecurrenceM c N)/glideRecurrenceMean
  let z:=fun N:ℝ=>(glideRecurrenceL c N:ℝ)*glidePairError β (N^(α/2)) (glideRecurrenceM c N)/glideRecurrenceMean^2
  obtain ⟨hx,hz⟩:=glideRecurrence_error_tends hα hβ hc hc₁
  have hden:Tendsto (fun N:ℝ=>(1-x N)^2) atTop (𝓝 1):=by simpa using ((tendsto_const_nhds (x:=1)).sub hx).pow 2
  have hF:Tendsto (fun N:ℝ=>Real.exp (x N)/(1-x N)^2) atTop (𝓝 1):=by
    have hE:Tendsto (fun N:ℝ=>Real.exp (x N)) atTop (𝓝 (Real.exp 0)) := Real.continuous_exp.continuousAt.tendsto.comp (show Tendsto x atTop (𝓝 0) from hx)
    have hh:=hE.div hden one_ne_zero
    simpa only [Real.exp_zero,div_one,Pi.div_def] using hh
  have hG:Tendsto (fun N:ℝ=>Real.exp (z N)/(1-x N)^2) atTop (𝓝 1):=by
    have hE:Tendsto (fun N:ℝ=>Real.exp (z N)) atTop (𝓝 (Real.exp 0)) := Real.continuous_exp.continuousAt.tendsto.comp (show Tendsto z atTop (𝓝 0) from hz)
    have hh:=hE.div hden one_ne_zero
    simpa only [Real.exp_zero,div_one,Pi.div_def] using hh
  have H:=(hF.mul hPow.inv_tendsto_atTop).add hG |>.sub_const 1
  convert H using 1
  · funext N
    change Real.exp (x N)/((glideRecurrenceH α N:ℝ)*glideRecurrenceMean^glideRecurrenceL c N*(1-x N)^2)+Real.exp (z N)/(1-x N)^2-1=Real.exp (x N)/(1-x N)^2*((glideRecurrenceH α N:ℝ)*glideRecurrenceMean^glideRecurrenceL c N)⁻¹+Real.exp (z N)/(1-x N)^2-1
    rw [div_eq_mul_inv,div_eq_mul_inv,mul_inv_rev];ring
  · norm_num

end
end R532
