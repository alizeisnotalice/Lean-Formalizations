module
public import R532.ActualBlowupBoundedPhase

@[expose] public section
namespace R532
open MeasureTheory Set Filter
open scoped Classical ENNReal NNReal Topology Interval ContDiff
noncomputable section
set_option maxHeartbeats 3000000

def actualBlowupCoefficient (α:ℝ):ℝ:=Real.sqrt (α/(2*Real.pi*(1-α)))

theorem actualBlowupCoefficient_pos {α:ℝ}(hα:0<α)(hα1:α<1):0<actualBlowupCoefficient α:=by
  unfold actualBlowupCoefficient
  positivity

theorem actualBlowup_normalized_time {α t r:ℝ}(hα:0<α)(hα1:α<1)(ht:0<t)(hr:0<r):
    t*(1/r)^α=(α*(actualStarScale α t r)^2)^(1-α)/α:=by
  let N:=actualStarFrequency α t r
  let L:=actualStarScale α t r
  have hN:0<N:=actualStarFrequency_pos hα ht hr
  have hX:r*N=α*L^2:=by
    unfold L actualStarScale
    rw [Real.sq_sqrt (by positivity)]
    exact actualStarFrequency_phase hα hα1 ht hr
  have hP:N^(1-α)=α*t/r:=by
    unfold N actualStarFrequency
    rw [←Real.rpow_mul (by positivity),one_div,
        inv_mul_cancel₀ (sub_pos.mpr hα1).ne',Real.rpow_one]
  rw [←hX,Real.mul_rpow hr.le hN.le,hP]
  have hR:r^(1-α)=r/r^α:=by
    rw [Real.rpow_sub hr,Real.rpow_one]
  rw [hR,one_div,←Real.rpow_neg_eq_inv_rpow,Real.rpow_neg hr.le]
  field_simp [(Real.rpow_pos_of_pos hr α).ne',hα.ne',hr.ne']

theorem actualBlowup_normalized_time_bound {α t r A:ℝ}(hα:0<α)(hα1:α<1)(ht:0≤t)(hr:0<r)
    (hA:1≤A)(hL:actualStarScale α t r≤A):
    t*(1/r)^α≤(α*A^2)^(1-α)/α:=by
  rcases eq_or_lt_of_le ht with rfl|ht
  · rw [zero_mul];positivity
  rw [actualBlowup_normalized_time hα hα1 ht hr]
  apply div_le_div_of_nonneg_right _ hα.le
  apply Real.rpow_le_rpow (by positivity) _ (by linarith)
  have hL0:0≤actualStarScale α t r:=Real.sqrt_nonneg _
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hL0 hL 2) hα.le

/-- Actual integrable low-oscillation bound for the full kernel whenever
the stationary scale is bounded. The constants are uniform in the
critical one-sided smoothness and log-power neighborhoods. -/
theorem actualBlowup_bounded_scale_kernel {α slo D A:ℝ}
    (hα:0<α)(hα1:α<1)(hslo:0<slo)(hslo1:slo≤1/2)(hD:0≤D)(hA:1≤A):
    ∃C:ℝ,0<C∧∀s∈Icc slo (1/2),∀γ∈Icc (-D) D,∀κ∈Icc (-D) D,∀τ∈Icc (-D) D,
      ∀t∈Icc (0:ℝ) 1,∀r∈Ioc (0:ℝ) 1,actualStarScale α t r≤A→
      ‖actualFractionalKernel α s γ κ τ t r‖≤C*r^(s-1)/actualLogWeight γ κ τ (1/r):=by
  let K:ℝ:=(α*A^2)^(1-α)/α
  obtain ⟨B,hB,hRay⟩:=actualBlowup_bounded_ray hα hα1 hslo hslo1 hD (show 0≤K by dsimp[K];positivity)
  refine ⟨B/Real.pi,div_pos hB Real.pi_pos,fun s hs γ hγ κ hκ τ hτ t ht r hr hL=>?_⟩
  let N:=1/r
  let T:=t*N^α
  have hs0:0<s:=hslo.trans_le hs.1
  have hN:1≤N:=(le_div_iff₀ hr.1).2 (by simpa using hr.2)
  have hN0:0<N:=zero_lt_one.trans_le hN
  have hT: T∈Icc (0:ℝ) K:=⟨mul_nonneg ht.1 (Real.rpow_nonneg hN0.le _),actualBlowup_normalized_time_bound hα hα1 ht.1 hr.1 hA hL⟩
  have hX:r*N=1:=by dsimp[N];field_simp [hr.1.ne']
  obtain ⟨P,hP,hEnv⟩:=actualBesselWeight_envelope hs0 (show 0<s/2 by positivity) γ κ τ
  have H:=actualEnvelopePhysicalKernel_exact hα hα1 hs0 (show 0<s/2 by positivity)
    (show s/2<s by linarith) hP hN hT.1 γ κ τ t r rfl hX
    (fun y hy=>(hEnv N hN y (zero_lt_one.trans_le hy)).2 hy)
  have hF:=hRay s hs γ hγ κ hκ τ hτ N hN T hT 1 (Or.inl rfl)
  have hG:=hRay s hs γ hγ κ hκ τ hτ N hN T hT (-1) (Or.inr rfl)
  let W:=actualLogWeight γ κ τ N
  have hW:0<W:=actualLogWeight_pos _ _ _ _
  have hPow:0<N^(s-1):=Real.rpow_pos_of_pos hN0 _
  have H':(N^(s-1)*W)*(2*Real.pi)*‖actualFractionalKernel α s γ κ τ t r‖≤2*B:=by
    have HH:=congrArg norm H
    rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hPow.le hW.le),
      norm_mul,Complex.norm_ofNat,Complex.norm_real,Real.norm_eq_abs,abs_of_pos Real.pi_pos] at HH
    change (N^(s-1)*W)*(2*Real.pi)*‖actualFractionalKernel α s γ κ τ t r‖= _ at HH
    rw [HH]
    exact (norm_add_le _ _).trans (by linarith)
  have hD':0<N^(s-1)*W*(2*Real.pi):=by positivity
  have hI:‖actualFractionalKernel α s γ κ τ t r‖≤2*B/(N^(s-1)*W*(2*Real.pi)):=
    (le_div_iff₀ hD').2 (by rw [mul_comm];exact H')
  refine hI.trans_eq ?_
  have hPow':N^(s-1)*r^(s-1)=1:=by
    dsimp[N]
    rw [one_div,←Real.rpow_neg_eq_inv_rpow,←Real.rpow_add hr.1,show -(s-1)+(s-1)=0 by ring,Real.rpow_zero]
  change _=B/Real.pi*r^(s-1)/W
  field_simp [Real.pi_ne_zero,hPow.ne',hW.ne'] <;> nlinarith

theorem actualBlowup_main_modulus {α s γ κ τ t r:ℝ}
    (hα:0<α)(hα1:α<1)(ht:0<t)(hr:0<r):
    ‖actualFractionalStationaryMain α s γ κ τ t r‖ =
      actualBlowupCoefficient α*Real.sqrt t/r*
       ((actualStarFrequency α t r)^(α/2-s)/actualLogWeight γ κ τ (actualStarFrequency α t r)):=by
  let N:=actualStarFrequency α t r
  have hN:0<N:=actualStarFrequency_pos hα ht hr
  have hW:0<actualLogWeight γ κ τ N:=actualLogWeight_pos _ _ _ _
  have hSq:0<2*Real.pi*α*(1-α)*t:=by positivity
  have hC:=actualBlowupCoefficient_pos hα hα1
  have hX:r*N=α*(t*N^α):=actualStarFrequency_phase hα hα1 ht hr
  have hP:N^(1-s-α/2)*N^α=N^(α/2-s)*N:=by
    calc
      _=N^(1-s-α/2+α):=(Real.rpow_add hN _ _).symm
      _=N^(α/2-s+1):=by congr 1 <;> ring
      _=_:=by rw [Real.rpow_add hN,Real.rpow_one]
  have hCoeff:(actualBlowupCoefficient α*Real.sqrt t/Real.sqrt (2*Real.pi*α*(1-α)*t))=
      1/(2*Real.pi*(1-α)):=by
    apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
    rw [div_pow,mul_pow,Real.sq_sqrt ht.le,Real.sq_sqrt hSq.le]
    unfold actualBlowupCoefficient
    rw [Real.sq_sqrt (by positivity)]
    field_simp [hα.ne',ht.ne',Real.pi_ne_zero,(sub_pos.mpr hα1).ne'] <;> ring
  have hCoeff':actualBlowupCoefficient α*Real.sqrt t*Real.sqrt (2*Real.pi*α*(1-α)*t)=α*t:=by
    apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow,mul_pow,Real.sq_sqrt ht.le,Real.sq_sqrt hSq.le]
    unfold actualBlowupCoefficient
    rw [Real.sq_sqrt (by positivity)]
    field_simp [Real.pi_ne_zero,(sub_pos.mpr hα1).ne'] <;> ring
  unfold actualFractionalStationaryMain
  dsimp only
  rw [norm_mul,norm_div,Complex.norm_exp_ofReal_mul_I,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (Real.sqrt_pos.mpr hSq),Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (div_pos (Real.rpow_pos_of_pos hN _) hW)]
  let S:=Real.sqrt (2*Real.pi*α*(1-α)*t)
  let W:=actualLogWeight γ κ τ N
  have hS:0<S:=Real.sqrt_pos.mpr hSq
  change 1/S*(N^(1-s-α/2)/W)=actualBlowupCoefficient α*Real.sqrt t/r*(N^(α/2-s)/W)
  have H:r*N^(1-s-α/2)=α*t*N^(α/2-s):=by
    apply (mul_left_cancel₀ (Real.rpow_pos_of_pos hN α).ne')
    calc
      _=r*(N^(1-s-α/2)*N^α):=by ring
      _=r*(N^(α/2-s)*N):=by rw [hP]
      _=(r*N)*N^(α/2-s):=by ring
      _=(α*(t*N^α))*N^(α/2-s):=by rw [hX]
      _=_:=by ring
  apply (mul_right_cancel₀ (mul_ne_zero hS.ne' (mul_ne_zero hr.ne' hW.ne')))
  calc
    _=r*N^(1-s-α/2):=by
      field_simp [hS.ne',hW.ne']
      change W/W=1
      exact div_self hW.ne'
    _=α*t*N^(α/2-s):=H
    _=(actualBlowupCoefficient α*Real.sqrt t*S)*N^(α/2-s):=by rw [show actualBlowupCoefficient α*Real.sqrt t*S=α*t from hCoeff']
    _=_:=by
      field_simp [hr.ne',hW.ne'] <;> ring
      change 1=W*W⁻¹
      exact (mul_inv_cancel₀ hW.ne').symm

end
end R532
