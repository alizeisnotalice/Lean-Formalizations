module
public import R532.OtherEdge.ShiftJet
public import R532.CFJLZ36.PhysicalKernel

@[expose] public section
namespace R532.OtherEdge
open MeasureTheory Set Filter CFJLZ36
open scoped Classical ENNReal Topology Interval ContDiff
noncomputable section
set_option maxHeartbeats 4000000

def linearRay (A:ActualAnnulusAmplitude (1/4) 4)(X:ℝ):ℂ:=
  ∫x in (1/4:ℝ)..4,A.A x*shiftPhase X x

theorem linearRay_decay :
    ∃D>0,∀(A:ActualAnnulusAmplitude (1/4) 4)(X:ℝ),‖linearRay A X‖≤D*A.M/(1+|X|)^2:=by
  let P:=actualFractionalPhase (a:=1/4) (b:=4) (by norm_num) (by norm_num) (α:=1/2) (by norm_num) (by norm_num)
  let C:=P.nonstationaryGap⁻¹^2+4*P.M₂*P.nonstationaryGap⁻¹^3+3*P.M₂^2*P.nonstationaryGap⁻¹^4
  let D:=4*(4-1/4)*max 1 C
  have hD:0<D:=by dsimp [D];have h:=le_max_left (1:ℝ) C;positivity
  refine ⟨D,hD,?_⟩
  intro A X
  have H:linearRay A X=P.integral A X 0:=by
    simp only [linearRay,ActualAnnulusPhase.integral,shiftPhase]
    apply intervalIntegral.integral_congr
    intro x hx
    dsimp only
    have h:(fun z:ℝ=>X*z)=P.phase X 0:=by funext z;simp [ActualAnnulusPhase.phase]
    rw [h]
  rw [H]
  have hM:=A.hM
  have hC: P.decayConstant A=(4-1/4)*A.M*C:=by rfl
  by_cases hx:X=0
  · rw [hx,abs_zero,add_zero,one_pow,div_one]
    refine (P.integral_trivial A (by norm_num) 0 0).trans ?_
    dsimp [D]
    nlinarith [mul_le_mul_of_nonneg_left (le_max_left (1:ℝ) C) hM]
  have hx':|(0:ℝ)|<P.lowRatio*|X|:=by rw [abs_zero];exact mul_pos P.lowRatio_pos (abs_pos.mpr hx)
  refine (P.integral_nonstationary A (by norm_num) X 0 (Or.inl hx')).trans ?_
  rw [hC]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  have h0:0≤(4-1/4:ℝ)*A.M:=by positivity
  have h1:4*((4-1/4)*A.M)≤D*A.M:=by dsimp [D];nlinarith [mul_le_mul_of_nonneg_right (le_max_left (1:ℝ) C) h0]
  have h2:4*((4-1/4)*A.M*C)≤D*A.M:=by dsimp [D];nlinarith [mul_le_mul_of_nonneg_right (le_max_right (1:ℝ) C) h0]
  rcases le_total ((4-1/4:ℝ)*A.M) ((4-1/4)*A.M*C) with h|h
  · rw [max_eq_right h];exact h2
  · rw [max_eq_left h];exact h1

theorem linearRay_shift (A:ActualAnnulusAmplitude (1/4) 4)(X u:ℝ)(hu:|u|≤1):
    linearRay A (X+u)-linearRay A X=linearRay (shiftedJet A u hu) X:=by
  unfold linearRay
  have h1:IntervalIntegrable (fun x=>A.A x*shiftPhase (X+u) x) volume (1/4) 4:=(A.hA.mul (shiftPhase_cont (X+u)).continuousOn).intervalIntegrable_of_Icc (by norm_num)
  have h2:IntervalIntegrable (fun x=>A.A x*shiftPhase X x) volume (1/4) 4:=(A.hA.mul (shiftPhase_cont X).continuousOn).intervalIntegrable_of_Icc (by norm_num)
  rw [←intervalIntegral.integral_sub h1 h2]
  apply intervalIntegral.integral_congr
  intro x hx
  have he:shiftPhase (X+u) x=shiftPhase u x*shiftPhase X x:=by
    unfold shiftPhase actualPhaseExp
    rw [←Complex.exp_add]
    congr 1
    push_cast
    ring
  dsimp only
  rw [he]
  change A.A x*(shiftPhase u x*shiftPhase X x)-A.A x*shiftPhase X x=A.A x*(shiftPhase u x-1)*shiftPhase X x
  ring

def lpKernel (s:ℝ)(j:ℕ)(x:ℝ):ℂ:=
  ((((2:ℝ)^j)^s:ℝ):ℂ)*annulusKernel (1/2) s ((2:ℝ)^j) 0 x

theorem lpKernel_scaled (s:ℝ)(j:ℕ)(x:ℝ):
    lpKernel s j x=(((2:ℝ)^j/(2*Real.pi):ℝ):ℂ)*normalizedKernel (1/2) s ((2:ℝ)^j) ((2:ℝ)^j*x) 0:=by
  have hN:1≤(2:ℝ)^j:=one_le_pow₀ (by norm_num)
  have h0:0<(2:ℝ)^j:=by positivity
  unfold lpKernel
  rw [annulusKernel_scaled (by norm_num) hN,mul_zero,←mul_assoc,←Complex.ofReal_mul]
  congr 2
  rw [←mul_div_assoc,←Real.rpow_add h0,show s+(1-s)=1 by ring,Real.rpow_one]

theorem lpKernel_bounds {s:ℝ}(hs:0<s):
    ∃C>0,∀j:ℕ,∀x:ℝ,‖lpKernel s j x‖≤C*(2:ℝ)^j/(1+(2:ℝ)^j*|x|)^2 ∧
      ∀u:ℝ,(2:ℝ)^j*|u|≤1→
        ‖lpKernel s j (x+u)-lpKernel s j x‖≤C*((2:ℝ)^j)^2*|u|/(1+(2:ℝ)^j*|x|)^2:=by
  obtain ⟨M,hM,hB⟩:=annulusA_jet_bound hs
  obtain ⟨D,hD,hRay⟩:=linearRay_decay
  let C:=16*D*M/(2*Real.pi)
  have hC:0<C:=by dsimp [C];positivity [Real.pi_pos]
  refine ⟨C,hC,?_⟩
  intro j x
  let N:ℝ:=(2:ℝ)^j
  have hN:1≤N:=one_le_pow₀ (by norm_num)
  have hN0:0<N:=zero_lt_one.trans_le hN
  let A:=annulusJet hM.le (hB N hN)
  have hA:A.M=M:=rfl
  have he (x:ℝ):lpKernel s j x=((N/(2*Real.pi):ℝ):ℂ)*(linearRay A (N*x)+linearRay A (-(N*x))):=by
    rw [lpKernel_scaled]
    simp only [normalizedKernel,linearRay,shiftPhase,A,annulusJet,zero_mul,add_zero]
    rfl
  have hx:|N*x|=N*|x|:=by rw [abs_mul,abs_of_pos hN0]
  constructor
  · rw [he,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity [Real.pi_pos])]
    refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity [Real.pi_pos])).trans ?_
    have h1:=hRay A (N*x);have h2:=hRay A (-(N*x))
    rw [hA,hx] at h1;rw [hA,abs_neg,hx] at h2
    refine (mul_le_mul_of_nonneg_left (add_le_add h1 h2) (by positivity [Real.pi_pos])).trans ?_
    change N/(2*Real.pi)*(D*M/(1+N*|x|)^2+D*M/(1+N*|x|)^2)≤C*N/(1+N*|x|)^2
    unfold C
    have h0:0<(1+N*|x|)^2:=by positivity
    apply (le_div_iff₀ h0).2
    field_simp [Real.pi_ne_zero,ne_of_gt h0]
    nlinarith [mul_nonneg (mul_nonneg hD.le hM.le) hN0.le]
  intro u hu
  have hu':|N*u|≤1:=by rw [abs_mul,abs_of_pos hN0];exact hu
  have hu'':|-(N*u)|≤1:=by simpa using hu'
  rw [he,he,←mul_sub,show N*(x+u)=N*x+N*u by ring,
    show -(N*x+N*u)=-(N*x)+(-(N*u)) by ring,
    show linearRay A (N*x+N*u)+linearRay A (-(N*x)+ -(N*u))-(linearRay A (N*x)+linearRay A (-(N*x)))=
      (linearRay A (N*x+N*u)-linearRay A (N*x))+(linearRay A (-(N*x)+ -(N*u))-linearRay A (-(N*x))) by ring,
    linearRay_shift A _ _ hu',linearRay_shift A _ _ hu'',norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (by positivity [Real.pi_pos])]
  have h1:=hRay (shiftedJet A (N*u) hu') (N*x)
  have h2:=hRay (shiftedJet A (-(N*u)) hu'') (-(N*x))
  simp only [shiftedJet,hA,abs_neg,hx,abs_mul,abs_of_pos hN0] at h1 h2
  refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity [Real.pi_pos])).trans
    ((mul_le_mul_of_nonneg_left (add_le_add h1 h2) (by positivity [Real.pi_pos])).trans_eq ?_)
  change N/(2*Real.pi)*(D*(8*M*(N*|u|))/(1+N*|x|)^2+D*(8*M*(N*|u|))/(1+N*|x|)^2)=C*N^2*|u|/(1+N*|x|)^2
  unfold C
  ring

end
end R532.OtherEdge
