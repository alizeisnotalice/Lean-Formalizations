module
public import R532.CFJLZ36.AdjointPointwise
public import R532.CFJLZ36.TimeStrata

@[expose] public section
namespace R532.CFJLZ36
open MeasureTheory Set Filter Metric
open scoped Classical ENNReal Topology ContDiff Interval
noncomputable section
set_option maxHeartbeats 3000000

theorem annulusAdj_split {α s:ℝ}(hα:0<α)(hα1:α<1)(hs:0<s)(σ:ℝ)
    {N:ℝ}(hN:1≤N){T:ℝ→ℝ}(hT:Measurable T){g:ℝ→ℂ}(hg:Measurable g)(hI:Integrable g)
    {F:Set ℝ}(hF:MeasurableSet F)(x:ℝ):
    annulusAdj α s σ N T g x=annulusAdj α s σ N T (F.indicator g) x+
      annulusAdj α s σ N T (Fᶜ.indicator g) x:=by
  have hf:=annulusAdj_integrable hα hα1 hs hN hT (hg.indicator hF) (hI.indicator hF) x
  have hf':=annulusAdj_integrable hα hα1 hs hN hT (hg.indicator hF.compl) (hI.indicator hF.compl) x
  unfold annulusAdj
  rw [←mul_add,←integral_add hf hf']
  congr 1
  apply integral_congr_ae
  filter_upwards [] with y
  by_cases hy:y∈F
  · simp [indicator_of_mem hy,indicator_of_notMem (show y∉Fᶜ from by simp [hy])]
  · simp [indicator_of_notMem hy,indicator_of_mem (show y∈Fᶜ from hy)]

def highB (α:ℝ)(h j:ℕ)(g:ℝ→ℂ)(x:ℝ):ℝ:=truncatedMax (fun y=>‖g y‖) (spatialR α h j) x

theorem highB_measurable (α:ℝ)(h j:ℕ){g:ℝ→ℂ}(hg:Measurable g):Measurable (highB α h j g):=
  truncatedMax_measurable hg.norm _

theorem highB_nonneg (α:ℝ)(h j:ℕ)(g:ℝ→ℂ)(x:ℝ):0≤highB α h j g x:=ENNReal.toReal_nonneg

theorem highB_monotone {α:ℝ}(hα:α<1)(h:ℕ){g:ℝ→ℂ}(hg:Measurable g)
    {B:ℝ}(hB:0≤B)(hb:∀x,‖g x‖≤B)(x:ℝ):Monotone (fun j=>highB α h j g x):=by
  intro i j hij
  exact truncatedMax_mono_radius hg.norm (fun _=>norm_nonneg _) hB hb (spatialR_pos α h j)
    (spatialR_antitone hα h hij) x

theorem highB_le_HL (α:ℝ)(h j:ℕ){g:ℝ→ℂ}(hg:Measurable g)
    {B:ℝ}(hB:0≤B)(hb:∀x,‖g x‖≤B)(x:ℝ):highB α h j g x ≤ shortInteriorCenteredMax (fun y=>‖g y‖) x:=
  truncatedMax_le_HL hg.norm (fun _=>norm_nonneg _) hB hb (spatialR_pos α h j) x

/-- Both local bounds (3.15), (3.16) come from the same physical
annular operator and the same truncated Hardy--Littlewood average. -/
theorem high_adjoint_rows {α s σ:ℝ}(hα:0<α)(hα1:α<1)(hs:0<s):
    ∃A>0,∃K≥1,∀h j:ℕ,(h:ℝ)≤(j:ℝ)*α→
      ∀T:ℝ→ℝ,Measurable T→∀g:ℝ→ℂ,Measurable g→Integrable g→
      ∀B≥0,(∀x,‖g x‖≤B)→(∀y,g y≠0→y∈timeCell T h)→∀x:ℝ,
      ‖annulusAdj α s σ (freqN j) T g x‖≤
        A*(2:ℝ)^(-(h:ℝ)/2)*(2:ℝ)^((j:ℝ)*(α/2-σ))*highB α h j g x ∧
      ∀F:Set ℝ,MeasurableSet F→(∀y∈F,K*spatialR α h j≤dist y x)→
        ‖annulusAdj α s σ (freqN j) T (F.indicator g) x‖≤
          A*(freqN j)^(-σ)/(timeR α h j)*highB α h j g x:=by
  obtain ⟨C,hC,K,hK,H⟩:=annulusKernel_bounds hα hα1 hs
  let A:=4*K*C+16*C/K
  have hA:0<A:=by dsimp [A];positivity
  refine ⟨A,hA,K,hK,?_⟩
  intro h j hj T hT g hg hI B hB hb hSupport x
  let N:=freqN j
  let R:=timeR α h j
  let b:=highB α h j g x
  have hN:1≤N:=freqN_ge_one j
  have hR:1≤R:=timeR_ge_one hj
  have hR0:0<R:=zero_lt_one.trans_le hR
  have hN0:0<N:=zero_lt_one.trans_le hN
  have hK0:0<K:=zero_lt_one.trans_le hK
  have hb0:0≤b:=highB_nonneg _ _ _ _ _
  have hT1:∀y,g y≠0→N^α*|T y|≤R:=fun y hy=>(timeCell_scaled (α:=α) (j:=j) (hSupport y hy)).2
  have hT2:∀y,g y≠0→R/2≤N^α*|T y|:=fun y hy=>(timeCell_scaled (α:=α) (j:=j) (hSupport y hy)).1
  have hFar (F:Set ℝ)(hF:MeasurableSet F)(hFd:∀y∈F,K*R/N≤dist y x):
      ‖annulusAdj α s σ N T (F.indicator g) x‖≤(16*C/K)*N^(-σ)/R*b:=
    annulusAdj_far_from_kernel hα hα1 hs hC hK hN hR hT hg hI hB hb hT1
      (fun t z ht hz=>(H N hN R hR t z).2.2 ht hz) hF x hFd
  constructor
  · let F:=ball x (K*R/N)
    have hF:MeasurableSet F:=measurableSet_ball
    have hNear:=annulusAdj_near_from_kernel hα hα1 hs (σ:=σ) hC hK hN hR
      (Q:=C/Real.sqrt R) (div_nonneg hC.le (Real.sqrt_nonneg _)) hT hg hI hB hb
      (fun y hy z=>by rw [mul_comm (C/Real.sqrt R),←mul_div_assoc,mul_comm (N^(1-s)) C]
                      exact (H N hN R hR (-T y) z).2.1 (by rw [abs_neg];exact hT2 y hy)) x
    have hFar':=hFar Fᶜ hF.compl (fun y hy=>le_of_not_gt (show ¬dist y x<K*R/N from hy))
    have HNorm:=norm_add_le (annulusAdj α s σ N T (F.indicator g) x) (annulusAdj α s σ N T (Fᶜ.indicator g) x)
    rw [←annulusAdj_split hα hα1 hs σ hN hT hg hI hF] at HNorm
    have H':‖annulusAdj α s σ N T g x‖≤ 4*K*(C/Real.sqrt R)*N^(-σ)*R*b+(16*C/K)*N^(-σ)/R*b:=
      HNorm.trans (add_le_add hNear hFar')
    have hS:0<Real.sqrt R:=Real.sqrt_pos.mpr hR0
    have hSq:Real.sqrt R^2=R:=Real.sq_sqrt hR0.le
    have hSr:1≤Real.sqrt R:= (Real.le_sqrt (by norm_num) hR0.le).2 (by simpa using hR)
    have e1:4*K*(C/Real.sqrt R)*N^(-σ)*R*b=(4*K*C)*(N^(-σ)*Real.sqrt R)*b:=by
      field_simp [hS.ne'];exact congrArg (fun v:ℝ=>v*b) hSq.symm
    have e2:(16*C/K)*N^(-σ)/R*b≤(16*C/K)*(N^(-σ)*Real.sqrt R)*b:=by
      have hInv:1/R≤Real.sqrt R:= (div_le_one hR0).2 hR |>.trans hSr
      calc
        _=(16*C/K)*N^(-σ)*(1/R)*b:=by ring
        _≤(16*C/K)*N^(-σ)*Real.sqrt R*b:=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hInv (by positivity)) hb0
        _=_:=by ring
    rw [e1] at H'
    refine (H'.trans (add_le_add_right e2 _)).trans_eq ?_
    change _=A*(2:ℝ)^(-(h:ℝ)/2)*(2:ℝ)^((j:ℝ)*(α/2-σ))*b
    have hE:N^(-σ)*Real.sqrt R=2^(-(h:ℝ)/2)*2^((j:ℝ)*(α/2-σ)):=timeR_sqrt_factor α σ h j
    rw [hE]
    dsimp[A];ring
  · intro F hF hFd
    have hF':∀y∈F,K*R/N≤dist y x:=by
      intro y hy;have hh:=hFd y hy;change K*(R/N)≤dist y x at hh
      simpa [mul_div_assoc] using hh
    exact (hFar F hF hF').trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by dsimp[A];linarith [show 0≤4*K*C by positivity]) (Real.rpow_nonneg hN0.le _)) hR0.le) hb0)

end
end R532.CFJLZ36
