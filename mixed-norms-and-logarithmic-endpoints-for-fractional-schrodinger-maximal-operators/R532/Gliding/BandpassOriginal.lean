module
public import R532.Gliding.BandpassL2
public import R532.Gliding.RecurrenceBudget

@[expose] public section
namespace R532
open MeasureTheory Set Filter FourierTransform Finset Asymptotics
open scoped Classical ENNReal Topology BigOperators FourierTransform SchwartzMap ContDiff
noncomputable section

def glidePhysicalStep (α N:ℝ):ℝ:=N^(α-1)
def glideLowBand (α a c N:ℝ):ℝ:=(1/4)*(α*a/((glideRecurrenceM c N:ℝ)+1))^(1/(1-α))
def glideBandHighScale (A N:ℝ):ℝ:=A*N/(2*Real.pi)
def glideBandLowScale (α a c N:ℝ):ℝ:=glideLowBand α a c N*N/(2*Real.pi)

theorem glidePhysicalStep_tends {α:ℝ}(hα₁:α<1):Tendsto (glidePhysicalStep α) atTop (𝓝 0):=by
  unfold glidePhysicalStep
  rw [show α-1=-(1-α) by ring]
  exact tendsto_rpow_neg_atTop (show 0<1-α by linarith)

theorem glideLowBand_tends {α a c:ℝ}(hα:0<α)(hα₁:α<1)(ha:0<a)(hc:0<c):
    Tendsto (glideLowBand α a c) atTop (𝓝 0):=by
  have hM:Tendsto (fun N:ℝ=>(glideRecurrenceM c N:ℝ)+1) atTop atTop:=
    tendsto_atTop_add_const_right _ _ (tendsto_natCast_atTop_atTop.comp (glideRecurrenceM_tends hc))
  have H:Tendsto (fun N:ℝ=>α*a/((glideRecurrenceM c N:ℝ)+1)) atTop (𝓝 0):=hM.const_div_atTop _
  have hr:0<1/(1-α):=by positivity
  have ht:ContinuousAt (fun x:ℝ=>x^(1/(1-α))) 0:=continuous_id.continuousAt.rpow_const (Or.inr hr.le)
  have HH:=ht.tendsto.comp H
  change Tendsto (fun N:ℝ=>(1/4)*(α*a/((glideRecurrenceM c N:ℝ)+1))^(1/(1-α))) atTop (𝓝 0)
  simpa only [Function.comp_apply,Real.zero_rpow hr.ne',mul_zero] using HH.const_mul (1/4:ℝ)

theorem glideLowBandStep_tends {α a c:ℝ}(hα:0<α)(hα₁:α<1)(ha:0<a)(hc:0<c)(hc₁:c≤1):
    Tendsto (fun N:ℝ=>glideBandLowScale α a c N*glidePhysicalStep α N) atTop atTop:=by
  let r:ℝ:=1/(1-α)
  let C:ℝ:=(1/4)*(α*a/2)^r/(2*Real.pi)
  have hr:0<r:=by unfold r;positivity
  have hC:0<C:=by unfold C;positivity
  have hT:Tendsto (fun N:ℝ=>Real.log N^r/N^(α/2)) atTop (𝓝 0):=
    (isLittleO_log_rpow_rpow_atTop r (s:=α/2) (by positivity)).tendsto_div_nhds_zero
  have hB:∀ᶠ N:ℝ in atTop,Real.log N^r≤N^(α/2):=by
    filter_upwards [(isLittleO_log_rpow_rpow_atTop r (s:=α/2) (by positivity)).bound (show (0:ℝ)<1 by norm_num),
      eventually_ge_atTop (1:ℝ)] with N h hN
    simpa only [Real.norm_of_nonneg (Real.rpow_nonneg (Real.log_nonneg hN) _),Real.norm_of_nonneg (Real.rpow_nonneg (zero_le_one.trans hN) _),one_mul] using h
  apply tendsto_atTop_mono' _ _ ((tendsto_rpow_atTop (show 0<α/2 by positivity)).const_mul_atTop hC)
  filter_upwards [hB,glideRecurrenceM_upper hc hc₁,Real.tendsto_log_atTop.eventually_ge_atTop 1,eventually_gt_atTop (0:ℝ)] with N hB hM hLog hN
  have hLB:0<Real.log N:=zero_lt_one.trans_le hLog
  have hD:(glideRecurrenceM c N:ℝ)+1≤2*Real.log N:=by linarith
  have h₁:α*a/(2*Real.log N)≤α*a/((glideRecurrenceM c N:ℝ)+1):=
    div_le_div_of_nonneg_left (by positivity) (by positivity) hD
  have h₂:(α*a/(2*Real.log N))^r≤(α*a/((glideRecurrenceM c N:ℝ)+1))^r:=
    Real.rpow_le_rpow (by positivity) h₁ hr.le
  have hNα:N*N^(α-1)=N^α:=by
    conv_lhs => lhs;rw [← Real.rpow_one N]
    rw [← Real.rpow_add hN];congr 1;ring
  have hLower:C*N^(α/2)≤(1/4)*(α*a/(2*Real.log N))^r*N^α/(2*Real.pi):=by
    have hR:(α*a/(2*Real.log N))^r=(α*a/2)^r/(Real.log N)^r:=by
      rw [show α*a/(2*Real.log N)=α*a/2/Real.log N by ring,Real.div_rpow (by positivity) hLB.le]
    rw [hR]
    have he:N^(α/2)*N^(α/2)=N^α:=by rw [← Real.rpow_add hN];congr 1;ring
    have hDiv:N^(α/2)≤N^α/(Real.log N)^r:=by
      apply (le_div_iff₀ (Real.rpow_pos_of_pos hLB _)).mpr
      exact (mul_le_mul_of_nonneg_left hB (Real.rpow_nonneg hN.le _)).trans_eq he
    unfold C
    have H:=mul_le_mul_of_nonneg_left hDiv (show 0≤(1/4)*(α*a/2)^r/(2*Real.pi) by positivity)
    convert H using 1 <;> ring
  refine hLower.trans ?_
  unfold glideBandLowScale glideLowBand glidePhysicalStep
  change _≤(1/4)*(α*a/((glideRecurrenceM c N:ℝ)+1))^r*N/(2*Real.pi)*N^(α-1)
  rw [show (1/4)*(α*a/((glideRecurrenceM c N:ℝ)+1))^r*N/(2*Real.pi)*N^(α-1)=
      (1/4)*(α*a/((glideRecurrenceM c N:ℝ)+1))^r*(N*N^(α-1))/(2*Real.pi) by ring,hNα]
  gcongr

def glideCenters (B h:ℝ):Finset ℤ:=Finset.Icc (-((⌊(B+2)/h⌋₊:ℕ):ℤ)) ((⌊(B+2)/h⌋₊:ℕ):ℤ)

theorem glideCenters_card {B h:ℝ}(hB:1≤B)(hh:0<h):
    h*(glideCenters B h).card≤2*(B+2)+h:=by
  let K:=⌊(B+2)/h⌋₊
  have hK:(K:ℝ)≤(B+2)/h:=Nat.floor_le (by positivity)
  have H:=Int.card_Icc_of_le (a:= -(K:ℤ)) (b:= (K:ℤ)) (by omega)
  have hc:(glideCenters B h).card=2*K+1:=by
    unfold glideCenters
    change (Finset.Icc (-(K:ℤ)) (K:ℤ)).card=2*K+1
    exact_mod_cast (show ((Finset.Icc (-(K:ℤ)) (K:ℤ)).card:ℤ)=((2*K+1:ℕ):ℤ) by push_cast;omega)
  rw [hc];push_cast
  nlinarith [(le_div_iff₀ hh).mp hK]

theorem glideCenters_mem {B h:ℝ}(hB:1≤B)(hh:0<h)(n:ℤ):
    n∈glideCenters B h ↔ |h*(n:ℝ)|≤B+2:=by
  unfold glideCenters
  rw [Finset.mem_Icc,abs_mul,abs_of_pos hh,← le_div_iff₀' hh,← Int.cast_abs]
  constructor
  · intro H
    have H':|n|≤(⌊(B+2)/h⌋₊:ℕ):=abs_le.mpr H
    exact (by exact_mod_cast H' : ((|n|:ℤ):ℝ)≤⌊(B+2)/h⌋₊).trans (Nat.floor_le (by positivity))
  · intro H
    have H':n.natAbs≤⌊(B+2)/h⌋₊:=Nat.le_floor (by rw [← Int.cast_natCast,Int.natCast_natAbs];exact H)
    have hh':|n|≤(⌊(B+2)/h⌋₊:ℕ):=by rw [← Int.natCast_natAbs];exact_mod_cast H'
    exact abs_le.mp hh'

theorem glideLogWeight_even (γ κ τ x:ℝ):actualLogWeight γ κ τ (-x)=actualLogWeight γ κ τ x:=by
  simp only [actualLogWeight,glideLogLevel_even]

end
end R532
