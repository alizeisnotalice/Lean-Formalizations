module
public import R532.CFJLZ36.AnnulusAmplitude

@[expose] public section
namespace R532.CFJLZ36
open MeasureTheory Set Filter
open scoped Classical ENNReal Topology ContDiff Interval
noncomputable section
set_option maxHeartbeats 3000000

def annulusJet {s N M:ℝ}(hM:0≤M)
    (hB:∀x∈Icc (1/4:ℝ) 4,|annulusA s N x|≤M ∧
      |deriv (annulusA s N) x|≤M ∧ |deriv (deriv (annulusA s N)) x|≤M):
    ActualAnnulusAmplitude (1/4) 4 where
  A:=fun x=>(annulusA s N x:ℂ)
  dA:=fun x=>((deriv (annulusA s N) x:ℝ):ℂ)
  ddA:=fun x=>((deriv (deriv (annulusA s N)) x:ℝ):ℂ)
  M:=M
  hM:=hM
  hA:=(Complex.continuous_ofReal.comp (annulusA_smooth s N).continuous).continuousOn
  hdA:=(Complex.continuous_ofReal.comp ((contDiff_infty_iff_deriv.mp (annulusA_smooth s N)).2.continuous)).continuousOn
  hddA:=(Complex.continuous_ofReal.comp ((contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp (annulusA_smooth s N)).2).2.continuous)).continuousOn
  hDA:=fun x hx=>((annulusA_smooth s N).differentiable (by simp) x).hasDerivAt.ofReal_comp
  hdDA:=fun x hx=>((contDiff_infty_iff_deriv.mp (annulusA_smooth s N)).2.differentiable (by simp) x).hasDerivAt.ofReal_comp
  hAa:=by rw [(annulusA_small s N).eq_of_nhds];simp
  hAb:=by rw [(annulusA_large s N).eq_of_nhds];simp
  hdAa:=by rw [(annulusA_small s N).deriv_eq,deriv_const];simp
  hdAb:=by rw [(annulusA_large s N).deriv_eq,deriv_const];simp
  hNorm:=fun x hx=>by simpa only [Complex.norm_real,Real.norm_eq_abs] using hB x hx

def normalizedKernel (α s N X Y:ℝ):ℂ:=
    (∫x in (1/4:ℝ)..4,(annulusA s N x:ℂ)*actualPhaseExp (fun z=>X*z+Y*z^α) x)+
    (∫x in (1/4:ℝ)..4,(annulusA s N x:ℂ)*actualPhaseExp (fun z=> -X*z+Y*z^α) x)

theorem normalizedKernel_bounds {α s:ℝ}(hα:0<α)(hα1:α<1)(hs:0<s):
    ∃C>0,∃K≥1,∀N≥1,∀X Y:ℝ,
      ‖normalizedKernel α s N X Y‖≤C ∧
      (Y≠0→‖normalizedKernel α s N X Y‖≤C/Real.sqrt |Y|) ∧
      (K*|Y|< |X|→‖normalizedKernel α s N X Y‖≤C/(1+|X|)^2):=by
  obtain ⟨M,hM,hB⟩:=annulusA_jet_bound hs
  let P:=actualFractionalPhase (a:=1/4) (b:=4) (by norm_num) (by norm_num) hα hα1
  let K:=max 1 (1/P.lowRatio)
  have hK:1≤K:=le_max_left _ _
  have hKP:0<P.lowRatio:=P.lowRatio_pos
  let C₁:ℝ:=(4-1/4)*M
  let C₂:ℝ:=10*(4-1/4)*M/Real.sqrt P.m₂
  let C₃:ℝ:=4*max C₁ ((4-1/4)*M*(P.nonstationaryGap⁻¹^2+4*P.M₂*P.nonstationaryGap⁻¹^3+3*P.M₂^2*P.nonstationaryGap⁻¹^4))
  let C:=2*(1+max C₁ (max C₂ C₃))
  have hC₁:0<C₁:=by dsimp [C₁];positivity
  have hC:0<C:=by dsimp [C];have h:0≤max C₁ (max C₂ C₃):=hC₁.le.trans (le_max_left _ _);positivity
  refine ⟨C,hC,K,hK,?_⟩
  intro N hN X Y
  let A:=annulusJet hM.le (hB N hN)
  have he:normalizedKernel α s N X Y=P.integral A X Y+P.integral A (-X) Y:=by rfl
  have h₁ (x:ℝ):‖P.integral A x Y‖≤C₁:=P.integral_trivial A (by norm_num) x Y
  have h₂ (x:ℝ)(hY:Y≠0):‖P.integral A x Y‖≤C₂/Real.sqrt |Y|:=by
    refine (P.integral_curvature A (by norm_num) x Y hY).trans_eq ?_
    rw [Real.sqrt_mul P.hm₂.le]
    dsimp only [C₂,A,annulusJet]
    ring
  have h₃ (x:ℝ)(hx:K*|Y|< |x|):‖P.integral A x Y‖≤C₃/(1+|x|)^2:=by
    have H:(1/P.lowRatio)*|Y|≤K*|Y|:=mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg Y)
    have hdiv:|Y|/P.lowRatio< |x|:=by
      calc
        _=(1/P.lowRatio)*|Y|:=by ring
        _< _:=H.trans_lt hx
    have hh:|Y|< |x| *P.lowRatio:=(div_lt_iff₀ hKP).mp hdiv
    exact P.integral_nonstationary A (by norm_num) x Y (Or.inl (by simpa [mul_comm] using hh))
  have hC1:2*C₁≤C:=by dsimp [C];linarith [le_max_left C₁ (max C₂ C₃)]
  have hC2:2*C₂≤C:=by dsimp [C];linarith [(le_max_left C₂ C₃).trans (le_max_right C₁ (max C₂ C₃))]
  have hC3:2*C₃≤C:=by dsimp [C];linarith [(le_max_right C₂ C₃).trans (le_max_right C₁ (max C₂ C₃))]
  rw [he]
  constructor
  · exact ((norm_add_le _ _).trans (add_le_add (h₁ X) (h₁ (-X)))).trans (by linarith)
  constructor
  · intro hY
    refine ((norm_add_le _ _).trans (add_le_add (h₂ X hY) (h₂ (-X) hY))).trans ?_
    rw [←add_div]
    exact div_le_div_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
  · intro hx
    have hnx:K*|Y|< |-X|:=by rw [abs_neg];exact hx
    refine ((norm_add_le _ _).trans (add_le_add (h₃ X hx) (h₃ (-X) hnx))).trans ?_
    rw [abs_neg,←add_div]
    exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)

end
end R532.CFJLZ36
