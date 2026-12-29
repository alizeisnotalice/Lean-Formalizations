module
public import R532.Gliding.TimeSelection
public import Mathlib.Data.Int.Interval
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

@[expose] public section
namespace R532
open MeasureTheory Set Finset Filter Asymptotics
open scoped Classical ENNReal Topology BigOperators
noncomputable section

def glideTimePower (r:ℝ)(t:ℝ):ℝ:=(max 0 t)^r+min 0 t

theorem glideTimePower_pos {r t:ℝ}(ht:0≤t):glideTimePower r t=t^r:=by
  simp [glideTimePower,max_eq_right ht,min_eq_left ht]

theorem glideTimePower_continuous {r:ℝ}(hr:0<r):Continuous (glideTimePower r):=by
  unfold glideTimePower
  exact (continuous_const.max continuous_id |>.rpow_const (fun _=>Or.inr hr.le)).add
    (continuous_const.min continuous_id)

theorem glideTimePower_strictMono {r:ℝ}(hr:0<r):StrictMono (glideTimePower r):=by
  intro x y hxy
  by_cases hx:0 ≤ x
  · rw [glideTimePower_pos hx,glideTimePower_pos (hx.trans hxy.le)]
    exact Real.rpow_lt_rpow hx hxy hr
  · have hx':x<0:=lt_of_not_ge hx
    have hX:glideTimePower r x=x:=by simp [glideTimePower,max_eq_left hx'.le,min_eq_right hx'.le,Real.zero_rpow hr.ne']
    rw [hX]
    by_cases hy:0 ≤ y
    · rw [glideTimePower_pos hy]
      exact hx'.trans_le (Real.rpow_nonneg hy _)
    · have hy':y<0:=lt_of_not_ge hy
      simpa [glideTimePower,max_eq_left hy'.le,min_eq_right hy'.le,Real.zero_rpow hr.ne'] using hxy

def glideTimeFreqs (m:ℕ):Finset ℤ:=Icc (-(m:ℤ)^4) ((m:ℤ)^4)

theorem glideTimeFreqs_card (m:ℕ):(glideTimeFreqs m).card=2*m^4+1:=by
  have H:=Int.card_Icc_of_le (a:=-(m:ℤ)^4) (b:=(m:ℤ)^4) (by
    have hh:0 ≤ (m:ℤ)^4:=by positivity
    omega)
  unfold glideTimeFreqs
  exact_mod_cast (show ((Finset.Icc (-(m:ℤ)^4) ((m:ℤ)^4)).card:ℤ)=((2*m^4+1:ℕ):ℤ) by push_cast;linarith)

theorem glideTimeFreqs_one {m:ℕ}(hm:1≤m):1∈glideTimeFreqs m ∧ -1∈glideTimeFreqs m:=by
  unfold glideTimeFreqs
  have hm':(1:ℤ)≤m:=by exact_mod_cast hm
  have H:1≤(m:ℤ)^4:=one_le_pow₀ hm'
  simp only [Finset.mem_Icc]
  omega

def glideRecurrenceU (α N t:ℝ):ℝ:=
  (1-α)*α^(α/(1-α))*N^α*t^(1/(1-α))

/-- Actual logarithmic-sized coefficient roster and N^(α/4) simultaneous
rational recurrence times. The full pairwise gap is at least N^(α/2). -/
theorem glideTime_original_scale {α a c:ℝ}(hα:0<α)(hα₁:α<1)
    (ha:0<a)(hc:0<c)(hc₁:c≤1):
    ∀ᶠ N:ℝ in atTop,∃T:Finset ℚ,
      T.card=⌊N^(α/4)⌋₊ ∧ (∀t∈T,(t:ℝ)∈Ioo a (2*a)) ∧
      ∀q∈T,∀t∈T,q≠t→∀k∈glideTimeFreqs ⌊c*Real.log N⌋₊,
        ∀l∈glideTimeFreqs ⌊c*Real.log N⌋₊,(k,l)≠(0,0)→
        N^(α/2) < |(k:ℝ)*glideRecurrenceU α N q+(l:ℝ)*glideRecurrenceU α N t|:=by
  let r:ℝ:=1/(1-α)
  let A:ℝ:=(1-α)*α^(α/(1-α))
  let B:ℝ:=A*((2*a)^r-a^r)
  have hr:0<r:=by unfold r;positivity
  have hA:0<A:=by unfold A;positivity
  have hB:0<B:=mul_pos hA (sub_pos.mpr (Real.rpow_lt_rpow ha.le (by linarith) hr))
  have hLog:= (isLittleO_log_rpow_rpow_atTop (8:ℝ) (s:=α/4) (by positivity)).bound (show 0<B/36 by positivity)
  have hN:∀ᶠ N:ℝ in atTop, (A*a^r)*N^(α/2)>1:=
    ((tendsto_rpow_atTop (show 0<α/2 by positivity)).const_mul_atTop (mul_pos hA (Real.rpow_pos_of_pos ha _))).eventually_gt_atTop 1
  filter_upwards [hLog,hN,eventually_ge_atTop (1:ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop (max 1 (1/c))] with N hLog hN hN₁ hl
  let m:ℕ:=⌊c*Real.log N⌋₊
  let H:ℕ:=⌊N^(α/4)⌋₊
  let u:ℝ→ℝ:=fun t=>A*N^α*glideTimePower r t
  have hNp:0<N:=zero_lt_one.trans_le hN₁
  have hLog₁:1≤Real.log N:=(le_max_left _ _).trans hl
  have hM:1≤m:=Nat.le_floor (by rw [Nat.cast_one];simpa [mul_comm] using (div_le_iff₀ hc).mp ((le_max_right (1:ℝ) (1/c)).trans hl))
  have hm:(m:ℝ)≤Real.log N:=(Nat.floor_le (by positivity : 0≤c*Real.log N)).trans (mul_le_of_le_one_left (by positivity) hc₁)
  have hH:(H:ℝ)≤N^(α/4):=Nat.floor_le (Real.rpow_nonneg hNp.le _)
  have hu:Continuous u:=continuous_const.mul (glideTimePower_continuous hr)
  have hum:StrictMono u:=fun x y hxy=>mul_lt_mul_of_pos_left (glideTimePower_strictMono hr hxy) (mul_pos hA (Real.rpow_pos_of_pos hNp _))
  have hU:∀t≥0,u t=glideRecurrenceU α N t:=by intro t ht;unfold u glideRecurrenceU;rw [glideTimePower_pos ht]
  have hUa:N^(α/2)<u a:=by
    unfold u
    rw [glideTimePower_pos ha.le]
    have hh:N^(α/2)*N^(α/2)=N^α:=by rw [← Real.rpow_add hNp];congr 1;ring
    calc
      _ < (A*a^r*N^(α/2))*N^(α/2):=lt_mul_of_one_lt_left (Real.rpow_pos_of_pos hNp _) hN
      _ = _:=by rw [← hh];ring
  have hDiff:u (2*a)-u a=B*N^α:=by
    unfold u B
    rw [glideTimePower_pos ha.le,glideTimePower_pos (by positivity : 0≤2*a)]
    ring
  have hI:((glideTimeFreqs m).card:ℝ) ≤ 3*(Real.log N)^4:=by
    rw [glideTimeFreqs_card];push_cast
    have hh:((m:ℝ)^4)≤(Real.log N)^4:=pow_le_pow_left₀ (by positivity) hm _
    have hi:1≤(Real.log N)^4:=one_le_pow₀ hLog₁
    linarith
  have hL8:(Real.log N)^8 ≤ (B/36)*N^(α/4):=by
    rw [show (8:ℝ)=((8:ℕ):ℝ) by norm_num,Real.rpow_natCast] at hLog
    simpa only [Real.norm_of_nonneg (show 0≤(Real.log N)^8 by positivity),Real.norm_of_nonneg (Real.rpow_nonneg hNp.le _)] using hLog
  have hLen:2*N^(α/2)*(H:ℝ)*((glideTimeFreqs m).card:ℝ)^2<u (2*a)-u a:=by
    rw [hDiff]
    calc
      _ ≤ 2*N^(α/2)*N^(α/4)*(3*(Real.log N)^4)^2:=by gcongr
      _ = 18*N^(α/2)*N^(α/4)*(Real.log N)^8:=by ring
      _ ≤ 18*N^(α/2)*N^(α/4)*((B/36)*N^(α/4)):=by gcongr
      _ = (B/2)*N^α:=by
        have hE:N^(α/2)*N^(α/4)*N^(α/4)=N^α:=by rw [← Real.rpow_add hNp,← Real.rpow_add hNp];congr 1 <;> ring
        linear_combination (B/2)*hE
      _ < _:=mul_lt_mul_of_pos_right (by linarith) (Real.rpow_pos_of_pos hNp _)
  obtain ⟨T,hTc,hTi,hTf⟩:=glideTime_simultaneous u hu hum hUa
    (Real.rpow_pos_of_pos hNp _) (glideTimeFreqs m) (glideTimeFreqs_one hM).1 (glideTimeFreqs_one hM).2 H hLen
  refine ⟨T,hTc,hTi,?_⟩
  intro q hq t ht hne k hk l hl' hnz
  have hh:=hTf q hq t ht hne k hk l hl' hnz
  rw [hU q (ha.trans (hTi q hq).1).le,hU t (ha.trans (hTi t ht).1).le] at hh
  exact hh

end
end R532
