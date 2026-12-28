module
public import R545.ActualLocalContraction

@[expose] public section
namespace R545.Actual

open MeasureTheory Set Metric R543.Actual R543.GroupedConvolution
open scoped ENNReal NNReal Classical BigOperators Pointwise Topology RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 6000000

/-- Finite geometric contraction gives an actual uniform power bound on
the original physical ball, without any mass growth/doubling assumption. -/
theorem perturb_power_receiver {d:ℕ}(μ:Measure (EVec d))(H:EVec d→ℝ)
    {K τ r₀:ℝ}(hK:1≤K)(hτ:0<τ)(hτ4:τ<1/4)
    (hstep:∀z:EVec d,∀s w:ℝ,0<w→w≤r₀→
      μ (perturbTube H z s (τ*w))≤
        (1/2:ℝ≥0∞)*μ (perturbTube H z (s+K*w) ((3*K+2)*w)))
    (z:EVec d){r t:ℝ}(hr:0<r)(hr₀:r≤r₀)(ht:0<t)(ht1:t<1):
    μ (perturbTube H z r (t*r))≤
      ENNReal.ofReal ((4*K/τ)^(Real.log 2/Real.log ((3*K+2)/τ))*
        t^(Real.log 2/Real.log ((3*K+2)/τ)))*μ (ball z (2*r)):=by
  let Q:ℝ:=(3*K+2)/τ
  let ρ:ℝ:=Real.log 2/Real.log Q
  have hQ2:2≤Q:=by dsimp [Q];apply (le_div_iff₀ hτ).mpr;linarith
  have hQ:1<Q:=by linarith
  have hρ:0<ρ:=by dsimp [ρ];exact div_pos (Real.log_pos (by norm_num)) (Real.log_pos hQ)
  have hpow:Q^ρ=2:=by
    rw [Real.rpow_def_of_pos (by linarith : 0<Q)]
    have hlog:(Real.log Q)≠0:=(Real.log_pos hQ).ne'
    rw [show Real.log Q*ρ=Real.log 2 by dsimp[ρ];field_simp]
    exact Real.exp_log (by norm_num)
  let w (i:ℕ):ℝ:=(t*r/τ)*Q^i
  let s (i:ℕ):ℝ:=r+K*(∑j∈Finset.range i,w j)
  have hwpos (i:ℕ):0<w i:=by dsimp[w];positivity
  have hwSucc (i:ℕ):w (i+1)=Q*w i:=by dsimp[w];rw [pow_succ];ring
  have hsSucc (i:ℕ):s (i+1)=s i+K*w i:=by dsimp[s];rw[Finset.sum_range_succ];ring
  have hex:∃n:ℕ,r/(4*K)<w n:=by
    obtain ⟨n,hn⟩:=pow_unbounded_of_one_lt ((r/(4*K))/(t*r/τ)) hQ
    exact ⟨n,by dsimp[w];have hh:= (div_lt_iff₀ (show 0<t*r/τ by positivity)).mp hn;nlinarith⟩
  let n:=Nat.find hex
  have hn:r/(4*K)<w n:=Nat.find_spec hex
  have hpre (i:ℕ)(hi:i<n):w i≤r/(4*K):=le_of_not_gt (Nat.find_min hex hi)
  have hsBound (i:ℕ):s i≤r+K*w i/(Q-1):=by
    induction i with
    | zero =>
      have hnon:0≤K*w 0/(Q-1):=by positivity
      simpa [s] using hnon
    | succ i ih =>
      rw [hsSucc,hwSucc]
      have heq:K*w i/(Q-1)+K*w i=K*(Q*w i)/(Q-1):=by
        field_simp [show Q-1≠0 by linarith] <;> ring
      linarith
  have hsn:s n≤2*r:=by
    by_cases h:n=0
    · rw [h]
      simp [s]
      linarith
    · have hnp:n-1<n:=Nat.sub_lt (Nat.pos_of_ne_zero h) (by norm_num)
      have hnp':n-1+1=n:=Nat.sub_add_cancel (Nat.pos_of_ne_zero h)
      have hwn:w n≤Q*(r/(4*K)):=by
        rw[←hnp',hwSucc];exact mul_le_mul_of_nonneg_left (hpre _ hnp) (by linarith)
      have h1:K*w n/(Q-1)≤r:=by
        apply (div_le_iff₀ (by linarith : 0<Q-1)).mpr
        calc
          _ ≤ K*(Q*(r/(4*K))):=mul_le_mul_of_nonneg_left hwn (by linarith)
          _ = Q*r/4:=by field_simp [show K≠0 by linarith] <;> ring
          _ ≤ r*(Q-1):=by nlinarith
      linarith [hsBound n]
  have hiter (j:ℕ)(hj:j≤n):μ (perturbTube H z r (t*r))≤
      (1/2:ℝ≥0∞)^j*μ (perturbTube H z (s j) (τ*w j)):=by
    induction j with
    | zero =>
      have h0:τ*w 0=t*r:=by dsimp[w];rw[pow_zero,mul_one];field_simp
      simp [s,h0]
    | succ j ih =>
      have hjn:j<n:=lt_of_lt_of_le (Nat.lt_succ_self j) hj
      have hR:r/(4*K)≤r:=(div_le_iff₀ (by positivity : 0<4*K)).mpr (by nlinarith [hr.le])
      have hwj:w j≤r₀:=(hpre j hjn).trans (hR.trans hr₀)
      have hnext:=hstep z (s j) (w j) (hwpos _) hwj
      have hth:τ*w (j+1)=(3*K+2)*w j:=by rw[hwSucc];dsimp[Q];field_simp <;> ring
      rw[←hsSucc,←hth] at hnext
      calc
        _ ≤ _:=ih hjn.le
        _ ≤ (1/2:ℝ≥0∞)^j*((1/2:ℝ≥0∞)*μ (perturbTube H z (s (j+1)) (τ*w (j+1)))):=
          mul_le_mul_right hnext _
        _ = _:=by rw [pow_succ,mul_assoc]
  have hfinal:μ (perturbTube H z (s n) (τ*w n))≤μ (ball z (2*r)):=
    measure_mono (inter_subset_left.trans (ball_subset_ball hsn))
  have hqn:τ/(4*K)<t*Q^n:=by
    calc
      _ = (r/(4*K))*(τ/r):=by field_simp [hr.ne'] <;> ring
      _ < w n*(τ/r):=mul_lt_mul_of_pos_right hn (by positivity)
      _ = _:=by dsimp[w];field_simp [hr.ne',hτ.ne'] <;> ring
  have hp:1<(4*K/τ*t)*(Q^n):=by
    have hh:= (div_lt_iff₀ (show 0<4*K by positivity)).mp hqn
    have hh' : τ < (4*K*t*Q^n):=by nlinarith
    calc
      1 < (4*K*t*Q^n)/τ := (lt_div_iff₀ hτ).mpr (by simpa using hh')
      _ = (4*K/τ*t)*Q^n:=by ring
  have hcoeff:(1/2:ℝ)^n≤(4*K/τ)^ρ*t^ρ:=by
    have hreal:1≤((4*K/τ*t)*Q^n)^ρ:=by
      calc
        _ = (1:ℝ)^ρ:=by simp
        _ ≤ _:=Real.rpow_le_rpow zero_le_one hp.le hρ.le
    rw[Real.mul_rpow (by positivity : 0≤4*K/τ*t) (by positivity : 0≤Q^n),
      Real.mul_rpow (by positivity : 0≤4*K/τ) ht.le,
      ←Real.rpow_natCast_mul (by positivity:0≤Q),mul_comm (n:ℝ) ρ,
      Real.rpow_mul_natCast (by positivity:0≤Q),hpow] at hreal
    rw[div_pow,one_pow]
    exact (div_le_iff₀ (by positivity : 0<(2:ℝ)^n)).mpr hreal
  refine (hiter n le_rfl).trans ((mul_le_mul_right hfinal _).trans ?_)
  apply mul_le_mul_left
  have hh:=ENNReal.ofReal_le_ofReal hcoeff
  rw[ENNReal.ofReal_pow (by norm_num : 0≤(1/2:ℝ))] at hh
  rw[show ENNReal.ofReal (1/2:ℝ)=1/2 by rw [ENNReal.ofReal_div_of_pos (by norm_num)];norm_num] at hh
  simpa [ρ,Q] using hh

end
end R545.Actual
