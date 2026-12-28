module
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section
namespace R545.Actual
open scoped Classical
noncomputable section

/-- Solve the actual dual inequality without any division by a vanishing energy. -/
theorem actual_critical_energy_scalar {q E A S:ℝ}(hq:2<q)(hE:0≤E)(hA:0≤A)(hS:0≤S)
    (h:E≤1+A*Real.sqrt S*E^((q-1)/q)):
    E≤2+(2*A)^q*S^(q/2) := by
  by_cases hSmall:E≤2
  · linarith [Real.rpow_nonneg (by positivity:0≤2*A) q,show 0≤(2*A)^q*S^(q/2) by positivity]
  have hEp:0<E:=by linarith
  have hq0:0<q:=by linarith
  have hExp:0<(q-1)/q:=div_pos (by linarith) hq0
  have hP:0<E^((q-1)/q):=Real.rpow_pos_of_pos hEp _
  have hh:E/2≤A*Real.sqrt S*E^((q-1)/q):=by linarith
  have hh1:E≤2*A*Real.sqrt S*E^((q-1)/q):=by linarith
  have hh2:E^(1/q)≤2*A*Real.sqrt S:=by
    apply (mul_le_mul_iff_right₀ hP).mp
    rw [←Real.rpow_add hEp,show (q-1)/q+1/q=1 by field_simp <;> ring,Real.rpow_one]
    simpa [mul_comm,mul_left_comm,mul_assoc] using hh1
  have hPower:=Real.rpow_le_rpow (Real.rpow_nonneg hE _) hh2 hq0.le
  rw [←Real.rpow_mul hE,show (1/q)*q=1 by field_simp,Real.rpow_one,
    Real.mul_rpow (by positivity) (Real.sqrt_nonneg _),Real.sqrt_eq_rpow,←Real.rpow_mul hS,
    show (1/2:ℝ)*q=q/2 by ring] at hPower
  linarith


def actualBandCount (V:ℝ):ℕ:=Nat.ceil (Real.log (1+V)/Real.log 2)

theorem actualBandCount_tail {V:ℝ}(hV:0≤V):
    (1/2:ℝ)^(actualBandCount V)*V≤1:=by
  have hlog:0<Real.log 2:=Real.log_pos (by norm_num)
  have hV1:0<1+V:=by positivity
  have hN:Real.log (1+V)/Real.log 2≤(actualBandCount V:ℝ):=Nat.le_ceil _
  have h:= (div_le_iff₀ hlog).1 hN
  have hm : 1+V≤(2:ℝ)^(actualBandCount V) := by
    apply (Real.log_le_log_iff hV1 (by positivity)).1
    rw [Real.log_pow]
    exact h
  rw [one_div,inv_pow]
  exact (inv_mul_le_iff₀ (by positivity)).2 (by linarith)

theorem actual_log_power_budget {q η:ℝ}(hq:0<q)(hη:0<η):
    ∃ C:ℝ,0<C ∧ ∀X:ℝ,1≤X→(1+Real.log X)^q≤C*X^η:=by
  let δ:=η/q
  have hδ:0<δ:=div_pos hη hq
  refine ⟨(1+δ⁻¹)^q,by positivity,?_⟩
  intro X hX
  have hXp:0<X:=by linarith
  have hL:0≤Real.log X:=Real.log_nonneg hX
  have hXpow:1≤X^δ:=Real.one_le_rpow hX hδ.le
  have h:1+Real.log X≤(1+δ⁻¹)*X^δ:=by
    have hlog:=Real.log_le_rpow_div hXp.le hδ
    rw [div_eq_mul_inv] at hlog
    nlinarith [mul_nonneg (inv_nonneg.mpr hδ.le) (sub_nonneg.mpr hXpow)]
  have H:=Real.rpow_le_rpow (by linarith:0≤1+Real.log X) h hq.le
  rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hXp.le _),←Real.rpow_mul hXp.le,
    show δ*q=η by dsimp[δ];field_simp] at H
  exact H

theorem actual_band_count_log_budget {q η B:ℝ}(hq:0<q)(hη:0<η)(hB:0≤B)(m:ℕ):
    ∃ C:ℝ,0<C ∧ ∀R L V:ℝ,1≤R→1≤L→0≤V→V≤B*(R*L)^m→
      ((actualBandCount V:ℕ):ℝ)^q*(2*(1+Real.log (2*R*L^2)))≤C*(R*L)^η:=by
  let D:ℝ:=1+Real.log (1+B)/Real.log 2+(m:ℝ)/Real.log 2
  let K:ℝ:=2*(1+Real.log 2+2)
  have hlog:0<Real.log 2:=Real.log_pos (by norm_num)
  have hD:0<D:=by dsimp[D];have h:=Real.log_nonneg (show 1≤1+B by linarith);positivity
  have hK:0<K:=by dsimp[K];positivity
  obtain ⟨C,hC,hLog⟩:=actual_log_power_budget (show 0<q+1 by linarith) hη
  refine ⟨D^q*K*C,by positivity,?_⟩
  intro R L V hR hL hV hVb
  let X:=R*L
  have hX:1≤X:=by dsimp[X];nlinarith [mul_nonneg (sub_nonneg.mpr hR) (sub_nonneg.mpr hL)]
  have hXp:0<X:=by linarith
  have hxlog:0≤Real.log X:=Real.log_nonneg hX
  have hXm:1≤X^m:=one_le_pow₀ hX
  have hVbig:1+V≤(1+B)*X^m:=by
    have H:V≤B*X^m:=hVb
    nlinarith
  have hVlog:=Real.log_le_log (show 0<1+V by positivity) hVbig
  rw [Real.log_mul (by positivity : 1+B≠0) (by positivity:X^m≠0),Real.log_pow] at hVlog
  have hN:((actualBandCount V:ℕ):ℝ)≤D*(1+Real.log X):=by
    have hp:0≤Real.log (1+V)/Real.log 2:=div_nonneg (Real.log_nonneg (by linarith)) hlog.le
    have hc:((actualBandCount V:ℕ):ℝ)<Real.log (1+V)/Real.log 2+1:=Nat.ceil_lt_add_one hp
    have hl:Real.log (1+V)/Real.log 2≤(Real.log (1+B)+(m:ℝ)*Real.log X)/Real.log 2:=
      div_le_div_of_nonneg_right hVlog hlog.le
    have hD1:0≤Real.log (1+B)/Real.log 2:=div_nonneg (Real.log_nonneg (by linarith)) hlog.le
    have hD2:0≤(m:ℝ)/Real.log 2:=by positivity
    rw[add_div] at hl
    dsimp[D]
    nlinarith [mul_nonneg hxlog hD1,mul_nonneg hxlog hD2,
      show (m:ℝ)*Real.log X/Real.log 2=((m:ℝ)/Real.log 2)*Real.log X by ring]
  have hTime:2*(1+Real.log (2*R*L^2))≤K*(1+Real.log X):=by
    have H:2*R*L^2≤2*X^2:=by dsimp[X];nlinarith [mul_nonneg (show 0≤R*L^2 by positivity) (sub_nonneg.mpr hR)]
    have h:=Real.log_le_log (by positivity:0<2*R*L^2) H
    rw[Real.log_mul (by norm_num: (2:ℝ)≠0) (by positivity:X^2≠0),Real.log_pow] at h
    push_cast at h
    dsimp[K];nlinarith [mul_nonneg hlog.le hxlog]
  have hT0:0≤2*(1+Real.log (2*R*L^2)):=by
    have H:1≤2*R*L^2:=by nlinarith [mul_nonneg (sub_nonneg.mpr hR) (sub_nonneg.mpr (show 1≤L^2 by nlinarith))]
    linarith [Real.log_nonneg H]
  calc
    _≤(D*(1+Real.log X))^q*(K*(1+Real.log X)):=mul_le_mul (Real.rpow_le_rpow (by positivity) hN hq.le) hTime hT0 (by positivity)
    _=D^q*K*(1+Real.log X)^(q+1):=by
      rw [Real.mul_rpow hD.le (by linarith:0≤1+Real.log X),
        Real.rpow_add (by linarith:0<1+Real.log X),Real.rpow_one]
      ring
    _≤D^q*K*(C*X^η):=mul_le_mul_of_nonneg_left (hLog X hX) (by positivity)
    _=_:=by dsimp[X];ring

end
end R545.Actual
