module

public import R324.ActualAdaptiveBregmanLp
public import R324.ActualAngularJumpCost
public import R17.ActualStrongMax
public import Mathlib.Analysis.InnerProductSpace.TwoDim
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! ## R324.ActualAdaptiveAboveTwo -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Finset Real
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 3200000

lemma adaptive_power_young1 {r H C y:ℝ}(hr:1<r)(hH:0≤ H)(hC:0≤ C)(hy:0≤ y):
    H*(C^(r-1)*y)≤(1/4:ℝ)*C^r+(1/4:ℝ)*(4*H)^r*y^r:=by
  let s:=r/(r-1)
  have hs:1≤ s:=(le_div_iff₀ (by linarith:0<r-1)).mpr (by linarith)
  have hrs:r.HolderConjugate s:=Real.HolderConjugate.conjExponent hr
  have h:=Real.young_inequality_of_nonneg (mul_nonneg (mul_nonneg (by norm_num:0≤(4:ℝ)) hH) hy)
    (Real.rpow_nonneg hC (r-1)) hrs
  rw [←Real.rpow_mul hC,show (r-1)*s=r by unfold s;field_simp [show r-1≠0 by linarith],
    Real.mul_rpow (by positivity) hy] at h
  have h1:=(div_le_self (mul_nonneg (Real.rpow_nonneg (by positivity:0≤4*H) r) (Real.rpow_nonneg hy r)) hr.le : (4*H)^r*y^r/r≤(4*H)^r*y^r)
  have h2:=div_le_self (Real.rpow_nonneg hC r) hs
  linarith only [h,h1,h2]
lemma adaptive_power_young2 {r H C G:ℝ}(hr:1<r)(hH:0≤ H)(hC:0≤ C)(hG:0≤ G):
    H*(G^(r-1)*C)≤(1/4:ℝ)*C^r+(1/4:ℝ)*(4*H)^(r/(r-1))*G^r:=by
  let s:=r/(r-1)
  have hs:1≤ s:=(le_div_iff₀ (by linarith:0<r-1)).mpr (by linarith)
  have hrs:r.HolderConjugate s:=Real.HolderConjugate.conjExponent hr
  have h:=Real.young_inequality_of_nonneg hC (mul_nonneg (mul_nonneg (by norm_num:0≤(4:ℝ)) hH) (Real.rpow_nonneg hG (r-1))) hrs
  rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hG _),←Real.rpow_mul hG,
    show (r-1)*s=r by unfold s;field_simp [show r-1≠0 by linarith]] at h
  have h1:=div_le_self (Real.rpow_nonneg hC r) hr.le
  have h2:=(div_le_self (mul_nonneg (Real.rpow_nonneg (by positivity:0≤4*H) s) (Real.rpow_nonneg hG r)) hs : (4*H)^s*G^r/s≤(4*H)^s*G^r)
  change H*(G^(r-1)*C)≤(1/4:ℝ)*C^r+(1/4:ℝ)*(4*H)^s*G^r
  linarith only [h,h1,h2]

variable {X:Type*}[MeasurableSpace X]{μ:Measure X}{f:ℕ→X→ℝ}

lemma adaptiveCompleted_integrable (hm:∀k,Measurable (f k))(hf:∀k,Integrable (f k) μ)
    {M:ℝ}(hM:∀k x,|f k x|≤ M)(c:ℝ)(N:ℕ):
    Integrable (fun x=>adaptiveCompletedEnergy (fun i=>f i x) c N) μ:=by
  let G:=fun x=>runningAbsMax (fun i=>f i x) N
  have hG:Integrable G μ:=runningAbsMax_integrable hm hf N
  have hGb:∀x,|G x|≤ M:=fun x=>by unfold G;rw [abs_of_nonneg (runningAbsMax_nonneg _ _)];exact runningAbsMax_le _ (fun i=>hM i x) _
  have h2:=integrable_sq_of_bounded hG hGb
  apply (h2.const_mul (4*(N+1))).mono' (adaptiveCompletedEnergy_measurable hm c N).aestronglyMeasurable
  exact Eventually.of_forall fun x=>by
    change ‖adaptiveCompletedEnergy (fun i=>f i x) c N‖≤4*(N+1)*G x^2
    rw [Real.norm_of_nonneg (adaptiveCompleted_nonneg _ _ _)]
    exact (adaptiveCompleted_le_absMax _ _ _).trans_eq (by unfold G;ring)

lemma adaptiveTotal_integrable (hm:∀k,Measurable (f k))(hf:∀k,Integrable (f k) μ)
    {M c:ℝ}(hM:∀k x,|f k x|≤ M)(hc:0≤ c)(N:ℕ):
    Integrable (fun x=>adaptiveTotalEnergy (fun i=>f i x) c N) μ:=by
  unfold adaptiveTotalEnergy
  apply (adaptiveCompleted_integrable hm hf hM c N).add
  let G:=fun x=>runningAbsMax (fun i=>f i x) N
  have hG:Integrable G μ:=runningAbsMax_integrable hm hf N
  have hGb:∀x,|G x|≤ M:=fun x=>by unfold G;rw [abs_of_nonneg (runningAbsMax_nonneg _ _)];exact runningAbsMax_le _ (fun i=>hM i x) _
  have h2:=integrable_sq_of_bounded hG hGb
  apply (h2.const_mul (c^2)).mono' ((adaptivePending_measurable hm c N).pow_const 2).aestronglyMeasurable
  exact Eventually.of_forall fun x=>by
    change ‖(adaptivePending (fun i=>f i x) c N)^2‖≤ c^2*G x^2
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have h:=pow_le_pow_left₀ (abs_nonneg _) (adaptivePending_bound (fun i=>f i x) hc N) 2
    rw [sq_abs,mul_pow] at h
    exact h

/-- Above-two actual adaptive energy comparison; predictable positive
weights are the previous completed-energy power. -/
theorem actual_adaptive_weighted_integral_payment (hm:∀k,Measurable (f k))(hf:∀k,Integrable (f k) μ)
    {M c r:ℝ}(hM0:0≤ M)(hM:∀k x,|f k x|≤ M)(hc:0≤ c)(hr:1<r)(N:ℕ)
    (hCross:∀k,(∫x,(adaptiveCompletedEnergy (fun i=>f i x) c k)^(r-1)*adaptivePending (fun i=>f i x) c k*
      (f (k+1) x-f k x) ∂μ)=0)
    (hCrossF:∀k,(∫x,(adaptiveCompletedEnergy (fun i=>f i x) c k)^(r-1)*f k x*
      (f (k+1) x-f k x) ∂μ)=0):
    (∫x,∑k∈Finset.range N,(adaptiveCompletedEnergy (fun i=>f i x) c k)^(r-1)*adaptiveResetSquare (fun i=>f i x) c (k+1) ∂μ)≤
      ∫x,(adaptiveCompletedEnergy (fun i=>f i x) c N)^(r-1)*(f N x)^2 ∂μ:=by
  let a:=fun x i=>f i x
  let C:=fun k x=>adaptiveCompletedEnergy (a x) c k
  let W:=fun k x=>(C k x)^(r-1)
  let E:=fun k x=>adaptiveTotalEnergy (a x) c k
  let P:=fun k x=>adaptivePending (a x) c k
  let D:=fun k x=>f (k+1) x-f k x
  let R:=fun k x=>adaptiveResetSquare (a x) c (k+1)
  let T:=fun k x=> W k x*(E (k+1) x-E k x)
  let F:=fun k x=> W k x*((f (k+1) x)^2-(f k x)^2)
  let Wb:=fun k=>((k+1:ℝ)*(4*M^2))^(r-1)
  have hW0:∀k x,0≤ W k x:=fun k x=>Real.rpow_nonneg (adaptiveCompleted_nonneg _ _ _) _
  have hWm:∀k,Measurable (W k):=fun k=>(adaptiveCompletedEnergy_measurable hm c k).pow_const _
  have hWb:∀k x,‖W k x‖≤ Wb k:=by
    intro k x
    rw [Real.norm_of_nonneg (hW0 k x)]
    apply Real.rpow_le_rpow (adaptiveCompleted_nonneg _ _ _) _ (by linarith)
    refine (adaptiveCompleted_le_absMax _ _ _).trans ?_
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (runningAbsMax_nonneg _ _)
      (runningAbsMax_le _ (fun j=>hM j x) _) 2) (by norm_num)) (by positivity)
  have hEI:∀k,Integrable (E k) μ:=fun k=>adaptiveTotal_integrable hm hf hM hc k
  have hRI:∀k,Integrable (R k) μ:=fun k=>by
    have hC1:=adaptiveCompleted_integrable hm hf hM c (k+1)
    have hC0:=adaptiveCompleted_integrable hm hf hM c k
    exact (hC1.sub hC0).congr (Eventually.of_forall fun x=>by change C (k+1) x-C k x=R k x;rw [show C (k+1) x=C k x+R k x from adaptiveCompleted_step _ _ _];ring)
  have hTI:∀k,Integrable (T k) μ:=fun k=>by
    simpa only [T,Pi.sub_apply,mul_comm] using ((hEI (k+1)).sub (hEI k)).bdd_mul_uniform (hWm k).aestronglyMeasurable ⟨Wb k,hWb k⟩
  have hRIW:∀k,Integrable (fun x=>W k x*R k x) μ:=fun k=>by
    simpa only [mul_comm] using (hRI k).bdd_mul_uniform (hWm k).aestronglyMeasurable ⟨Wb k,hWb k⟩
  have hF2:∀k,Integrable (fun x=>(f k x)^2) μ:=fun k=>integrable_sq_of_bounded (hf k) (hM k)
  have hFI:∀k,Integrable (F k) μ:=fun k=>by
    simpa only [F,Pi.sub_apply,mul_comm] using ((hF2 (k+1)).sub (hF2 k)).bdd_mul_uniform (hWm k).aestronglyMeasurable ⟨Wb k,hWb k⟩
  have hFN:Integrable (fun x=>W N x*(f N x)^2) μ:=by
    simpa only [mul_comm] using (hF2 N).bdd_mul_uniform (hWm N).aestronglyMeasurable ⟨Wb N,hWb N⟩
  have hD:∀k,Integrable (D k) μ:=fun k=>(hf _).sub (hf _)
  have hWPI:∀k,Integrable (fun x=>W k x*P k x*D k x) μ:=fun k=>by
    simpa only [P,Pi.mul_apply,mul_comm,mul_left_comm,mul_assoc] using (hD k).bdd_mul_uniform ((hWm k).mul (adaptivePending_measurable hm c k)).aestronglyMeasurable
      ⟨Wb k*(c*M),fun x=>by
        change ‖W k x*P k x‖≤_
        rw [norm_mul,Real.norm_eq_abs (P k x)]
        exact mul_le_mul (hWb k x) ((adaptivePending_bound _ hc _).trans (mul_le_mul_of_nonneg_left
          (runningAbsMax_le _ (fun j=>hM j x) _) hc)) (abs_nonneg _) (by unfold Wb;positivity)⟩
  have hWFI:∀k,Integrable (fun x=>W k x*f k x*D k x) μ:=fun k=>by
    simpa only [P,Pi.mul_apply,mul_comm,mul_left_comm,mul_assoc] using (hD k).bdd_mul_uniform ((hWm k).mul (hm k)).aestronglyMeasurable
      ⟨Wb k*M,fun x=>by
        change ‖W k x*f k x‖≤_
        rw [norm_mul,Real.norm_eq_abs (f k x)]
        exact mul_le_mul (hWb k x) (hM k x) (abs_nonneg _) (by unfold Wb;positivity)⟩
  have hEq:∀k,(∫x,T k x ∂μ)=∫x,F k x ∂μ:=by
    intro k
    have he:∀x,T k x=F k x+2*(W k x*P k x*D k x)-2*(W k x*f k x*D k x):=by
      intro x
      unfold T F D
      rw [show E (k+1) x=E k x+(f (k+1) x-f k x)^2+2*P k x*(f (k+1) x-f k x) from adaptiveTotalEnergy_step _ _ _]
      ring
    simp_rw [he]
    have h1:=integral_sub ((hFI k).add ((hWPI k).const_mul 2)) ((hWFI k).const_mul 2)
    simp only [Pi.add_apply,Pi.sub_apply] at h1
    rw [h1,integral_add (hFI k) ((hWPI k).const_mul 2),integral_const_mul,integral_const_mul,
      show (∫x,W k x*P k x*D k x ∂μ)=0 from hCross k,
      show (∫x,W k x*f k x*D k x ∂μ)=0 from hCrossF k]
    simp
  have h1:(∫x,∑k∈Finset.range N,W k x*R k x ∂μ)≤∫x,∑k∈Finset.range N,T k x ∂μ:=
    integral_mono (integrable_finsetSum _ (fun k _=>hRIW k)) (integrable_finsetSum _ (fun k _=>hTI k))
      (fun x=>adaptive_weighted_completed_le_total (a x) c r N)
  have h2:(∫x,∑k∈Finset.range N,T k x ∂μ)=∫x,∑k∈Finset.range N,F k x ∂μ:=by
    rw [integral_finsetSum _ (fun k _=>hTI k),integral_finsetSum _ (fun k _=>hFI k)]
    simp_rw [hEq]
  have h3:(∫x,∑k∈Finset.range N,F k x ∂μ)≤∫x,W N x*(f N x)^2 ∂μ:=
    integral_mono (integrable_finsetSum _ (fun k _=>hFI k)) hFN (fun x=>
      weighted_increasing_square_payment (fun k=>W k x) (fun k=>f k x)
        (fun i j hij=>Real.rpow_le_rpow (adaptiveCompleted_nonneg _ _ _) (adaptiveCompleted_mono _ _ hij) (by linarith))
        (fun k=>hW0 k x) N)
  exact h1.trans (h2.trans_le h3)
end
end R324

end

/-! ## R324.ActualAdaptiveAboveLp -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Finset Real
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 3600000
def adaptiveHighH (r:ℝ):ℝ:=r*2^(r-1)
def adaptiveHighC1 (r:ℝ):ℝ:=(4*adaptiveHighH r)^r
def adaptiveHighC2 (r:ℝ):ℝ:=(4*adaptiveHighH r)^(r/(r-1))*4^r
def heatAdaptiveHighC (r:ℝ):ℝ≥0∞:=ENNReal.ofReal (adaptiveHighC1 r)+ENNReal.ofReal (adaptiveHighC2 r)*heatMaxLpC (2*r)
variable {X:Type*}[MeasurableSpace X]{μ:Measure X}{f:ℕ→X→ℝ}
lemma adaptiveCompleted_bounded (a:ℕ→ℝ){M:ℝ}(hM:∀k,|a k|≤ M)(hM0:0≤ M)(c:ℝ)(N:ℕ):
    adaptiveCompletedEnergy a c N≤(N+1:ℝ)*(4*M^2):=
  (adaptiveCompleted_le_absMax _ _ _).trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (runningAbsMax_nonneg _ _) (runningAbsMax_le _ hM _) 2) (by norm_num)) (by positivity))

/-- Genuine high exponent adaptive reset energy on a measure space with
predictable payments; constants are independent of reset coefficient/depth. -/
theorem actual_adaptive_completed_Lp_above_two (hm:∀k,Measurable (f k))(hf:∀k,Integrable (f k) μ)
    {M c r:ℝ}(hM0:0≤ M)(hM:∀k x,|f k x|≤ M)(hc:0≤ c)(hr:1<r)(N:ℕ)
    (hCross:∀k,(∫x,(adaptiveCompletedEnergy (fun i=>f i x) c k)^(r-1)*adaptivePending (fun i=>f i x) c k*
      (f (k+1) x-f k x) ∂μ)=0)
    (hCrossF:∀k,(∫x,(adaptiveCompletedEnergy (fun i=>f i x) c k)^(r-1)*f k x*
      (f (k+1) x-f k x) ∂μ)=0)
    (hMax:(∫⁻x,ENNReal.ofReal ((runningAbsMax (fun i=>f i x) N)^(2*r)) ∂μ)≤
      heatMaxLpC (2*r)*(∫⁻x,ENNReal.ofReal (|f N x|^(2*r)) ∂μ)):
    (∫⁻x,ENNReal.ofReal ((adaptiveCompletedEnergy (fun i=>f i x) c N)^r) ∂μ)≤
      heatAdaptiveHighC r*(∫⁻x,ENNReal.ofReal (|f N x|^(2*r)) ∂μ):=by
  let a:=fun x i=>f i x
  let C:=fun x=>adaptiveCompletedEnergy (a x) c N
  let G:=fun x=>runningAbsMax (a x) N
  let H:=adaptiveHighH r
  let A:=adaptiveHighC1 r
  let B:=adaptiveHighC2 r
  let W:=fun x=>(C x)^(r-1)*(f N x)^2
  let V:=fun x=>(4*(G x)^2)^(r-1)*C x
  let P:=fun x=>∑k∈Finset.range N,(adaptiveCompletedEnergy (a x) c k)^(r-1)*adaptiveResetSquare (a x) c (k+1)
  have hH:0≤ H:=by unfold H adaptiveHighH;positivity
  have hA:0≤ A:=Real.rpow_nonneg (by positivity:0≤4*H) _
  have hB:0≤ B:=mul_nonneg (Real.rpow_nonneg (by positivity:0≤4*H) _) (Real.rpow_nonneg (by norm_num) _)
  have hC0:∀x,0≤ C x:=fun x=>adaptiveCompleted_nonneg _ _ _
  have hG0:∀x,0≤ G x:=fun x=>runningAbsMax_nonneg _ _
  have hCb:∀x,|C x|≤(N+1:ℝ)*(4*M^2):=fun x=>by rw [abs_of_nonneg (hC0 x)];exact adaptiveCompleted_bounded _ (fun k=>hM k x) hM0 _ _
  have hGb:∀x,|G x|≤ M:=fun x=>by rw [abs_of_nonneg (hG0 x)];exact runningAbsMax_le _ (fun k=>hM k x) _
  have hCm:Measurable C:=adaptiveCompletedEnergy_measurable hm _ _
  have hGm:Measurable G:=runningAbsMax_measurable hm _
  have hCI:Integrable C μ:=adaptiveCompleted_integrable hm hf hM _ _
  have hGI:Integrable G μ:=runningAbsMax_integrable hm hf _
  have hCp:Integrable (fun x=>(C x)^r) μ:=(integrable_power_of_bounded (p:=r) hCI hCb (by positivity) hr.le).congr
    (Eventually.of_forall fun x=>by change |C x|^r=C x^r;rw [abs_of_nonneg (hC0 x)])
  have hGp:Integrable (fun x=>(G x)^(2*r)) μ:=(integrable_power_of_bounded (p:=2*r) hGI hGb hM0 (by linarith)).congr
    (Eventually.of_forall fun x=>by change |G x|^(2*r)=G x^(2*r);rw [abs_of_nonneg (hG0 x)])
  have hFp:Integrable (fun x=>|f N x|^(2*r)) μ:=integrable_power_of_bounded (hf N) (hM N) hM0 (by linarith)
  have hWI:Integrable W μ:=by
    simpa only [W,mul_comm] using (integrable_sq_of_bounded (hf N) (hM N)).bdd_mul_uniform
      (hCm.pow_const (r-1)).aestronglyMeasurable
      ⟨((N+1:ℝ)*(4*M^2))^(r-1),fun x=>by
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (hC0 x) _)]
        exact Real.rpow_le_rpow (hC0 x) ((le_abs_self _).trans (hCb x)) (by linarith)⟩
  have hVI:Integrable V μ:=by
    simpa only [V,mul_comm,Pi.mul_apply] using hCI.bdd_mul_uniform ((measurable_const.mul (hGm.pow_const (2:ℕ))).pow_const (r-1)).aestronglyMeasurable
      ⟨(4*M^2)^(r-1),fun x=>by
        change ‖(4*(G x)^2)^(r-1)‖ ≤ _
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (mul_nonneg (by norm_num) (sq_nonneg (G x))) _)]
        apply Real.rpow_le_rpow (mul_nonneg (by norm_num) (sq_nonneg (G x))) _ (by linarith)
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hG0 x) ((le_abs_self _).trans (hGb x)) 2) (by norm_num)⟩
  have hPI:Integrable P μ:=by
    apply integrable_finsetSum
    intro k hk
    let Z:=fun x=>adaptiveCompletedEnergy (a x) c k
    let D:=fun x=>adaptiveResetSquare (a x) c (k+1)
    have hDI:Integrable D μ:=((adaptiveCompleted_integrable hm hf hM c (k+1)).sub
      (adaptiveCompleted_integrable hm hf hM c k)).congr (Eventually.of_forall fun x=>by
        change adaptiveCompletedEnergy (a x) c (k+1)-Z x=D x
        rw [adaptiveCompleted_step];ring)
    simpa only [Z,D,mul_comm] using hDI.bdd_mul_uniform ((adaptiveCompletedEnergy_measurable hm c k).pow_const (r-1)).aestronglyMeasurable
      ⟨((k+1:ℝ)*(4*M^2))^(r-1),fun x=>by
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (adaptiveCompleted_nonneg _ _ _) _)]
        exact Real.rpow_le_rpow (adaptiveCompleted_nonneg _ _ _) (adaptiveCompleted_bounded _ (fun j=>hM j x) hM0 _ _) (by linarith)⟩
  have hBudget:(∫x,C x^r ∂μ)≤ H*((∫x,W x ∂μ)+(∫x,V x ∂μ)):=by
    have h0:=integral_mono hCp ((hPI.add hVI).const_mul H)
      (fun x=>adaptive_completed_power_budget (a x) c hr N)
    simp only [Pi.add_apply] at h0
    rw [integral_const_mul,integral_add hPI hVI] at h0
    exact h0.trans (mul_le_mul_of_nonneg_left (add_le_add_left
      (actual_adaptive_weighted_integral_payment hm hf hM0 hM hc hr N hCross hCrossF) _) hH)
  have hWpay:H*(∫x,W x ∂μ)≤(1/4:ℝ)*(∫x,C x^r ∂μ)+(1/4:ℝ)*A*(∫x,|f N x|^(2*r) ∂μ):=by
    have hPt:∀x,H*W x≤(1/4:ℝ)*(C x)^r+((1/4:ℝ)*A)*|f N x|^(2*r):=by
      intro x
      have h:=adaptive_power_young1 hr hH (hC0 x) (sq_nonneg (f N x))
      rw [←sq_abs,←Real.rpow_natCast,←Real.rpow_mul (abs_nonneg _)] at h
      norm_num at h
      exact h
    have h:=integral_mono (hWI.const_mul H) ((hCp.const_mul (1/4:ℝ)).add (hFp.const_mul ((1/4:ℝ)*A))) hPt
    simp only [Pi.add_apply] at h
    rw [integral_add (hCp.const_mul _) (hFp.const_mul _),integral_const_mul,integral_const_mul,integral_const_mul] at h
    exact h
  have hVpay:H*(∫x,V x ∂μ)≤(1/4:ℝ)*(∫x,C x^r ∂μ)+(1/4:ℝ)*B*(∫x,(G x)^(2*r) ∂μ):=by
    have hPt:∀x,H*V x≤(1/4:ℝ)*(C x)^r+((1/4:ℝ)*B)*(G x)^(2*r):=by
      intro x
      have h:=adaptive_power_young2 hr hH (hC0 x) (by positivity:0≤4*(G x)^2)
      have hPow:(4*(G x)^2)^r=(4:ℝ)^r*(G x)^(2*r):=by
        rw [Real.mul_rpow (by norm_num) (sq_nonneg _),←Real.rpow_natCast,←Real.rpow_mul (hG0 x)]
        norm_num
      rw [hPow] at h
      change H*V x≤_
      convert h using 1
      unfold B adaptiveHighC2 H
      ring
    have h:=integral_mono (hVI.const_mul H) ((hCp.const_mul (1/4:ℝ)).add (hGp.const_mul ((1/4:ℝ)*B))) hPt
    simp only [Pi.add_apply] at h
    rw [integral_add (hCp.const_mul _) (hGp.const_mul _),integral_const_mul,integral_const_mul,integral_const_mul] at h
    exact h
  have hPay:(∫x,C x^r ∂μ)≤ A*(∫x,|f N x|^(2*r) ∂μ)+B*(∫x,(G x)^(2*r) ∂μ):=by
    nlinarith only [hBudget,hWpay,hVpay,
      mul_nonneg hA (integral_nonneg (μ:=μ) fun x=>Real.rpow_nonneg (abs_nonneg (f N x)) (2*r)),
      mul_nonneg hB (integral_nonneg (μ:=μ) fun x=>Real.rpow_nonneg (hG0 x) (2*r))]
  change (∫⁻x,ENNReal.ofReal ((C x)^r) ∂μ)≤_
  rw [←ofReal_integral_eq_lintegral_ofReal hCp (Eventually.of_forall fun x=>Real.rpow_nonneg (hC0 x) _)]
  refine (ENNReal.ofReal_le_ofReal hPay).trans ?_
  rw [ENNReal.ofReal_add (mul_nonneg hA (integral_nonneg (μ:=μ) fun x=>Real.rpow_nonneg (abs_nonneg (f N x)) _))
      (mul_nonneg hB (integral_nonneg (μ:=μ) fun x=>Real.rpow_nonneg (hG0 x) _)),
    ENNReal.ofReal_mul hA,ENNReal.ofReal_mul hB,
    ofReal_integral_eq_lintegral_ofReal hFp (Eventually.of_forall fun _=>Real.rpow_nonneg (abs_nonneg _) _),
    ofReal_integral_eq_lintegral_ofReal hGp (Eventually.of_forall fun x=>Real.rpow_nonneg (hG0 x) _)]
  exact (add_le_add_right (mul_le_mul_right hMax (ENNReal.ofReal B)) _).trans_eq (by unfold heatAdaptiveHighC A B;ring)

lemma adaptiveCompleted_prefix_congr {a b:ℕ→ℝ}(c:ℝ)(k:ℕ)(h:∀j≤ k,a j=b j):
    adaptiveCompletedEnergy a c k=adaptiveCompletedEnergy b c k:=by
  induction k with
  | zero=>simp [adaptiveCompleted_zero]
  | succ k ih=>
    rw [adaptiveCompleted_step,adaptiveCompleted_step,ih (fun j hj=>h j (hj.trans (Nat.le_succ _)))]
    congr 1
    unfold adaptiveResetSquare
    simp only [Nat.succ_ne_zero,if_false,Nat.add_sub_cancel]
    rw [h (k+1) le_rfl,runningAbsMax_prefix_congr _ h,
      adaptiveHeld_prefix_congr c k (fun j hj=>h j (hj.trans (Nat.le_succ _)))]

theorem actual_heatPath_adaptive_completed_Lp_above_two {n:ℕ}(s:ℕ→ℝ≥0)(hs:Antitone s){g:Plane→ℝ}
    (hmg:Measurable g)(hg:Integrable g){M c r:ℝ}(hM:∀x,|g x|≤ M)(hc:0≤ c)(hr:1<r):
    (∫⁻z,ENNReal.ofReal ((adaptiveCompletedEnergy (fun i=>heatPath s g i z) c (n+1))^r) ∂gaussianPathMeasure n s)≤
      heatAdaptiveHighC r*(∫⁻z,ENNReal.ofReal (|heatPath s g (n+1) z|^(2*r)) ∂gaussianPathMeasure n s):=by
  let f:=fun k=>heatPath (n:=n) s g k
  have hM0:0≤ M:=(abs_nonneg (g 0)).trans (hM 0)
  have hm:∀k,Measurable (f k):=fun k=>heatPath_measurable s hmg k
  have hfm:∀k z,|f k z|≤ M:=heatPath_bound s hmg hM
  apply actual_adaptive_completed_Lp_above_two hm (fun k=>heatPath_integrable s hmg hg hM k) hM0 hfm hc hr (n+1) _ _
    (actual_heatPath_max_Lp s hs hmg hg hM (by linarith))
  · intro k
    let B:=fun z=>(adaptiveCompletedEnergy (fun j=>f j z) c k)^(r-1)*adaptivePending (fun j=>f j z) c k
    apply actual_heatPath_cross_zero s hs hmg hg hM k B
      (((adaptiveCompletedEnergy_measurable hm c k).pow_const (r-1)).mul (adaptivePending_measurable hm c k))
      (fun z=>by
        unfold B
        rw [abs_mul,abs_of_nonneg (Real.rpow_nonneg (adaptiveCompleted_nonneg _ _ _) _)]
        exact mul_le_mul
          (Real.rpow_le_rpow (adaptiveCompleted_nonneg _ _ _) (adaptiveCompleted_bounded _ (fun j=>hfm j z) hM0 _ _) (by linarith))
          ((adaptivePending_bound _ hc _).trans (mul_le_mul_of_nonneg_left (runningAbsMax_le _ (fun j=>hfm j z) _) hc))
          (abs_nonneg _) (Real.rpow_nonneg (by positivity) _))
    intro i hi x z t
    unfold B
    have he:∀j≤ k,f j (x,Function.update z i t)=f j (x,z):=fun j hj=>heatPath_update_before s g x z i t (hj.trans_eq hi.symm)
    rw [adaptiveCompleted_prefix_congr c k he,adaptivePending_prefix_congr c k he]
  · intro k
    let B:=fun z=>(adaptiveCompletedEnergy (fun j=>f j z) c k)^(r-1)*f k z
    apply actual_heatPath_cross_zero s hs hmg hg hM k B
      (((adaptiveCompletedEnergy_measurable hm c k).pow_const (r-1)).mul (hm k))
      (fun z=>by
        unfold B
        rw [abs_mul,abs_of_nonneg (Real.rpow_nonneg (adaptiveCompleted_nonneg _ _ _) _)]
        exact mul_le_mul
          (Real.rpow_le_rpow (adaptiveCompleted_nonneg _ _ _) (adaptiveCompleted_bounded _ (fun j=>hfm j z) hM0 _ _) (by linarith))
          (hfm k z) (abs_nonneg _) (Real.rpow_nonneg (by positivity) _))
    intro i hi x z t
    unfold B
    have he:∀j≤ k,f j (x,Function.update z i t)=f j (x,z):=fun j hj=>heatPath_update_before s g x z i t (hj.trans_eq hi.symm)
    rw [adaptiveCompleted_prefix_congr c k he,he k le_rfl]
end
end R324

end

/-! ## R324.ActualAdaptiveAllLp -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Finset Real
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 3200000

def heatAdaptiveLpC (p:ℝ):ℝ≥0∞:=if p≤2 then ENNReal.ofReal (2/(p*(p-1)))+heatMaxLpC p else heatAdaptiveHighC (p/2)
lemma heatMaxLpC_ne_top (p:ℝ):heatMaxLpC p≠⊤:=ENNReal.ofReal_ne_top
lemma heatAdaptiveLpC_ne_top (p:ℝ):heatAdaptiveLpC p≠⊤:=by
  unfold heatAdaptiveLpC
  split_ifs
  · exact ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top,heatMaxLpC_ne_top _⟩
  · exact ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top,ENNReal.mul_ne_top ENNReal.ofReal_ne_top (heatMaxLpC_ne_top _)⟩
theorem actual_heatPath_adaptive_completed_Lp {n:ℕ}(s:ℕ→ℝ≥0)(hs:Antitone s){g:Plane→ℝ}
    (hmg:Measurable g)(hg:Integrable g){M c p:ℝ}(hM:∀x,|g x|≤ M)(hc:0≤ c)(hp:1<p):
    (∫⁻z,ENNReal.ofReal ((adaptiveCompletedEnergy (fun i=>heatPath s g i z) c (n+1))^(p/2)) ∂gaussianPathMeasure n s)≤
      heatAdaptiveLpC p*(∫⁻z,ENNReal.ofReal (|heatPath s g (n+1) z|^p) ∂gaussianPathMeasure n s):=by
  unfold heatAdaptiveLpC
  split_ifs with h
  · exact actual_heatPath_adaptive_completed_Lp_below_two s hs hmg hg hM hp h
  · have ht:=actual_heatPath_adaptive_completed_Lp_above_two (n:=n) s hs hmg hg hM hc (r:=p/2) (by linarith)
    rw [show 2*(p/2)=p by ring] at ht
    exact ht

lemma ennreal_rpow_add_coarse (a b:ℝ≥0∞){r:ℝ}(hr:0≤ r):
    (a+b)^r≤(2:ℝ≥0∞)^r*(a^r+b^r):=by
  rcases le_total a b with h|h
  · calc
      _≤(b+b)^r:=ENNReal.rpow_le_rpow (add_le_add_left h _) hr
      _=(2:ℝ≥0∞)^r*b^r:=by rw [←two_mul,ENNReal.mul_rpow_of_nonneg _ _ hr]
      _≤_:=mul_le_mul_right le_add_self _
  · calc
      _≤(a+a)^r:=ENNReal.rpow_le_rpow (add_le_add_right h _) hr
      _=(2:ℝ≥0∞)^r*a^r:=by rw [←two_mul,ENNReal.mul_rpow_of_nonneg _ _ hr]
      _≤_:=mul_le_mul_right le_self_add _

/-- Splitting geometric weights in half avoids any need for a separate
concave/convex summation proof or an exponent-dependent depth bound. -/
lemma geometric_square_weights_power (v b:ℕ→ℝ≥0∞){r:ℝ}(hr:0<r):
    (∑'m,v m*v m*b m)^r≤(∑'m,v m)^r*(∑'m,(v m)^r*(b m)^r):=by
  let B:=∑'m,(v m)^r*(b m)^r
  have hPt:∀m,v m*b m≤ B^(1/r):=by
    intro m
    have h: (v m*b m)^r≤ B:=by
      rw [ENNReal.mul_rpow_of_nonneg _ _ hr.le]
      exact le_tsum (fun i=>v i^r*b i^r) m
    have ht:=ENNReal.rpow_le_rpow h (by positivity:0≤1/r)
    rw [←ENNReal.rpow_mul,show r*(1/r)=1 by field_simp,ENNReal.rpow_one] at ht
    exact ht
  have h:(∑'m,v m*v m*b m)≤(∑'m,v m)*B^(1/r):=by
    rw [←ENNReal.tsum_mul_right]
    exact ENNReal.tsum_le_tsum fun m=>by rw [mul_assoc];exact mul_le_mul_right (hPt m) _
  refine (ENNReal.rpow_le_rpow h hr.le).trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ hr.le,←ENNReal.rpow_mul,show 1/r*r=1 by field_simp,ENNReal.rpow_one]

def adaptiveHalfWeight (q:ℝ)(m:ℕ):ℝ≥0∞:=ENNReal.ofReal ((adaptiveLevel m)^((q-2)/2))
lemma adaptiveHalfWeight_sq {q:ℝ}(hq:2<q)(m:ℕ):
    adaptiveHalfWeight q m*adaptiveHalfWeight q m=ENNReal.ofReal ((adaptiveLevel m)^(q-2)):=by
  unfold adaptiveHalfWeight
  rw [←ENNReal.ofReal_mul (Real.rpow_nonneg (adaptiveLevel_pos m).le _),←Real.rpow_add (adaptiveLevel_pos m)]
  congr 2
  ring
lemma adaptiveHalfWeight_sum (q:ℝ):
    (∑'m,adaptiveHalfWeight q m)=adaptiveGeom (2+(q-2)/2):=by
  unfold adaptiveGeom adaptiveHalfWeight
  congr 1
  funext m
  congr 2
  ring
lemma adaptiveHalfWeight_power_sum (q:ℝ){r:ℝ}(hr:0<r):
    (∑'m,(adaptiveHalfWeight q m)^r)=adaptiveGeom (2+(q-2)/2*r):=by
  unfold adaptiveGeom adaptiveHalfWeight
  congr 1
  funext m
  rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (adaptiveLevel_pos m).le _) hr.le,←Real.rpow_mul (adaptiveLevel_pos m).le]
  congr 2
  ring

lemma actual_adaptiveVarEnergy_power_budget {X:Type*}[MeasurableSpace X]{μ:Measure X}{f:ℕ→X→ℝ}
    (hm:∀k,Measurable (f k)){q r:ℝ}(hq:2<q)(hr:0<r)(N:ℕ)(B:ℝ≥0∞)
    (hB:∀m,(∫⁻x,ENNReal.ofReal ((adaptiveCompletedEnergy (fun i=>f i x) (adaptiveLevel m) N)^r) ∂μ)≤ B):
    (∫⁻x,(adaptiveVarEnergy (fun i=>f i x) q N)^r ∂μ)≤
      (adaptiveGeom (2+(q-2)/2))^r*adaptiveGeom (2+(q-2)/2*r)*B:=by
  let v:=adaptiveHalfWeight q
  let b:=fun x m=>ENNReal.ofReal (adaptiveCompletedEnergy (fun i=>f i x) (adaptiveLevel m) N)
  have he:∀x,adaptiveVarEnergy (fun i=>f i x) q N=∑'m,v m*v m*b x m:=by
    intro x;unfold adaptiveVarEnergy;congr 1;funext m;rw [show v m*v m=ENNReal.ofReal ((adaptiveLevel m)^(q-2)) from adaptiveHalfWeight_sq hq m]
  have hb:∀m,Measurable (fun x=>b x m):=fun m=>(adaptiveCompletedEnergy_measurable hm _ _).ennreal_ofReal
  have hbPow:∀m x,(b x m)^r=ENNReal.ofReal ((adaptiveCompletedEnergy (fun i=>f i x) (adaptiveLevel m) N)^r):=
    fun m x=>(ENNReal.ofReal_rpow_of_nonneg (adaptiveCompleted_nonneg _ _ _) hr.le)
  have hPt:∀x,(adaptiveVarEnergy (fun i=>f i x) q N)^r≤
      (adaptiveGeom (2+(q-2)/2))^r*(∑'m,(v m)^r*(b x m)^r):=by
    intro x
    rw [he]
    exact (geometric_square_weights_power v (b x) hr).trans_eq (by rw [show (∑'m,v m)=_ from adaptiveHalfWeight_sum q])
  refine (lintegral_mono hPt).trans ?_
  rw [lintegral_const_mul _ (f:=fun x=>∑'m,(v m)^r*(b x m)^r) (Measurable.tsum fun m=>measurable_const.mul ((hb m).pow_const r)),
    lintegral_tsum (f:=fun m x=>(v m)^r*(b x m)^r) (fun m=>(measurable_const.mul ((hb m).pow_const r)).aemeasurable)]
  simp_rw [lintegral_const_mul _ ((hb _).pow_const r),hbPow]
  rw [mul_assoc,←adaptiveHalfWeight_power_sum q hr,←ENNReal.tsum_mul_right]
  exact mul_le_mul_right (ENNReal.tsum_le_tsum fun m=>mul_le_mul_right (hB m) _) _

def heatVarLpC (p q:ℝ):ℝ≥0∞:=
  (adaptiveMomentC q)^(p/2)*2^(p/2)*(heatMaxLpC p+
    (adaptiveGeom (2+(q-2)/2))^(p/2)*adaptiveGeom (2+(q-2)/2*(p/2))*heatAdaptiveLpC p)
lemma heatVarLpC_ne_top {p q:ℝ}(hp:1<p)(hq:2<q):heatVarLpC p q≠⊤:=by
  unfold heatVarLpC
  apply ENNReal.mul_ne_top (ENNReal.mul_ne_top
    (ENNReal.rpow_ne_top_of_nonneg (by positivity) (adaptiveMomentC_ne_top hq))
    (ENNReal.rpow_ne_top_of_nonneg (by positivity) (by norm_num)))
  apply ENNReal.add_ne_top.mpr
  refine ⟨heatMaxLpC_ne_top _,?_⟩
  exact ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by positivity)
    (adaptiveGeom_ne_top (by linarith))) (adaptiveGeom_ne_top (by nlinarith))) (heatAdaptiveLpC_ne_top _)

theorem actual_adaptive_variation_Lp {X:Type*}[MeasurableSpace X]{μ:Measure X}{f:ℕ→X→ℝ}
    (hm:∀k,Measurable (f k)){p q:ℝ}(hp:1<p)(hq:2<q)(N:ℕ)(B:ℝ≥0∞)
    (hMax:(∫⁻x,ENNReal.ofReal ((runningAbsMax (fun i=>f i x) N)^p) ∂μ)≤ heatMaxLpC p*B)
    (hMore:∀m,(∫⁻x,ENNReal.ofReal ((adaptiveCompletedEnergy (fun i=>f i x) (adaptiveLevel m) N)^(p/2)) ∂μ)≤ heatAdaptiveLpC p*B):
    (∫⁻x,(finiteVariationPower (fun i:Time N=>f i.val x) q)^(p/q) ∂μ)≤ heatVarLpC p q*B:=by
  have hp0:0<p:=by linarith
  let r:=p/2
  let C:=adaptiveMomentC q
  let G:=fun x=>ENNReal.ofReal ((runningAbsMax (fun i=>f i x) N)^p)
  let Y:=fun x=>(adaptiveVarEnergy (fun i=>f i x) q N)^r
  have hPt:∀x,(finiteVariationPower (fun i:Time N=>f i.val x) q)^(p/q)≤ C^r*2^r*(G x+Y x):=by
    intro x
    have h:=ENNReal.rpow_le_rpow (actual_adaptive_variation_squared_bound (fun i=>f i x) hq N) (show 0≤ r by unfold r;positivity)
    rw [←ENNReal.rpow_mul,show 2/q*r=p/q by unfold r;ring,ENNReal.mul_rpow_of_nonneg _ _ (show 0≤ r by unfold r;positivity)] at h
    refine h.trans (mul_le_mul_right (ennreal_rpow_add_coarse _ _ (show 0≤ r by unfold r;positivity)) _)|>.trans_eq ?_
    have hG:0≤ runningAbsMax (fun i=>f i x) N:=runningAbsMax_nonneg _ _
    have he:(ENNReal.ofReal ((runningAbsMax (fun i=>f i x) N)^2))^r=G x:=by
      rw [ENNReal.ofReal_rpow_of_nonneg (sq_nonneg _) (show 0≤ r by unfold r;positivity),←Real.rpow_natCast,←Real.rpow_mul hG]
      unfold G r
      congr 2
      norm_num
      ring
    rw [he,←mul_assoc]
  have hmG:Measurable G:=((runningAbsMax_measurable hm N).pow_const p).ennreal_ofReal
  have hmY:Measurable Y:=(adaptiveVarEnergy_measurable hm q N).pow_const r
  refine (lintegral_mono hPt).trans ?_
  rw [lintegral_const_mul _ (f:=fun x=>G x+Y x) (hmG.add hmY),lintegral_add_left hmG]
  have hy:=actual_adaptiveVarEnergy_power_budget hm hq (r:=r) (by unfold r;positivity) N (heatAdaptiveLpC p*B) hMore
  exact (mul_le_mul_right (add_le_add hMax hy) _).trans_eq (by unfold heatVarLpC C r;ring)
end
end R324

end

/-! ## R324.ActualSquareAverageLp -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Finset Real
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 2400000
variable {I Y E:Type*}[Fintype I][MeasurableSpace Y][NormedAddCommGroup E][NormedSpace ℝ E][CompleteSpace E]
  [MeasurableSpace E][BorelSpace E][SecondCountableTopology E]

def squareMoment (a:I→E)(p:ℝ):ℝ≥0∞:=(∑i,ENNReal.ofReal (‖a i‖^2))^(p/2)
lemma squareMoment_measurable (a:Y→I→E)(ha:∀i,Measurable (fun y=>a y i))(p:ℝ):
    Measurable (fun y=>squareMoment (a y) p):=
  (Finset.measurable_sum _ (fun i _=>((ha i).norm.pow_const (2:ℕ)).ennreal_ofReal)).pow_const _
lemma actual_squareMoment_average (ν:Measure Y)[IsProbabilityMeasure ν]
    (a:Y→I→E)(ha:∀i,Measurable (fun y=>a y i))(hi:∀i,Integrable (fun y=>a y i) ν)
    {p:ℝ}(hp:1≤ p):
    squareMoment (fun i=>∫y,a y i ∂ν) p≤∫⁻y,squareMoment (a y) p ∂ν:=by
  let L:=PiLp (2:ℝ≥0∞) (fun _:I=>E)
  let eqv:L≃L[ℝ](I→E):=PiLp.continuousLinearEquiv 2 ℝ (fun _:I=>E)
  haveI : CompleteSpace L:=(completeSpace_congr (e:=eqv.toEquiv) eqv.isUniformEmbedding).mpr inferInstance
  let f:Y→L:=fun y=>(WithLp.equiv 2 (I→E)).symm (a y)
  let g:L:=(WithLp.equiv 2 (I→E)).symm (fun i=>∫y,a y i ∂ν)
  have hf:Integrable f ν:=by
    have hpi:Integrable a ν:=by
      have he:a=fun y=>∑i:I,Pi.single i (a y i):=by funext y i;simp [Finset.sum_apply,Pi.single_apply]
      rw [he]
      apply integrable_finsetSum
      intro i hi'
      exact ((ContinuousLinearMap.single ℝ (fun _:I=>E) i).integrable_comp (hi i))
    exact eqv.symm.toContinuousLinearMap.integrable_comp hpi
  have hG:g=∫y,f y ∂ν:=by
    apply (WithLp.equiv 2 (I→E)).injective
    funext i
    exact (PiLp.proj (𝕜:=ℝ) 2 (fun _:I=>E) i).integral_comp_comm hf
  have he:∀(u:L)(p:ℝ),squareMoment ((WithLp.equiv 2 (I→E)) u) p=(ENNReal.ofReal ‖u‖)^p:=by
    intro u p
    rw [PiLp.norm_eq_sum (by norm_num:0<(2:ℝ≥0∞).toReal)]
    norm_num
    unfold squareMoment
    rw [←ENNReal.ofReal_rpow_of_nonneg (Finset.sum_nonneg fun i hi=>sq_nonneg _) (by norm_num),
      ←ENNReal.rpow_mul,show (1/2:ℝ)*p=p/2 by ring,ENNReal.ofReal_sum_of_nonneg (fun i hi=>sq_nonneg _)] <;> rfl
  have hmf:Measurable (fun y=>ENNReal.ofReal ‖f y‖):=by
    have h:=squareMoment_measurable a ha 1
    have hEq:∀y,squareMoment (a y) 1=ENNReal.ofReal ‖f y‖:=fun y=>by have h1:=he (f y) 1;simpa [f] using h1
    simp_rw [hEq] at h
    exact h
  have hJ:=lintegral_prob_power_le ν (fun y=>ENNReal.ofReal ‖f y‖) hmf hp
  have hM:=ENNReal.rpow_le_rpow (enorm_integral_le_lintegral_enorm (μ:=ν) f) (by linarith:0≤ p)
  simp_rw [←ofReal_norm] at hM
  exact (show squareMoment (fun i=>∫y,a y i ∂ν) p=(ENNReal.ofReal ‖g‖)^p from he g p).le.trans
    ((by rw [hG];exact hM.trans hJ : (ENNReal.ofReal ‖g‖)^p≤∫⁻y,(ENNReal.ofReal ‖f y‖)^p ∂ν).trans_eq
      (lintegral_congr (fun y=>(he (f y) p).symm)))
end
end R324

end

/-! ## R324.ActualHeatPathSquareLp -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Finset Real
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 3000000

lemma adaptiveHeld_zero (a:ℕ→ℝ)(k:ℕ):adaptiveHeld a 0 k=a k:=by
  induction k with
  | zero=>rfl
  | succ k ih=>
    rw [adaptiveHeld,zero_mul,ih]
    split_ifs with h
    · rfl
    · exact (sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm (le_of_not_gt h) (abs_nonneg _)))).symm
lemma adaptiveResetSquare_zero (a:ℕ→ℝ)(k:ℕ):
    adaptiveResetSquare a 0 (k+1)=(a (k+1)-a k)^2:=by
  unfold adaptiveResetSquare
  rw [if_neg (by omega),Nat.add_sub_cancel,adaptiveHeld_zero,zero_mul]
  split_ifs with h
  · rfl
  · rw [abs_eq_zero.mp (le_antisymm (le_of_not_gt h) (abs_nonneg _))]
    norm_num
lemma adaptiveCompleted_zero_coeff (a:ℕ→ℝ)(N:ℕ):
    adaptiveCompletedEnergy a 0 N=∑k∈Finset.range N,(a (k+1)-a k)^2:=by
  induction N with
  | zero=>simp [adaptiveCompleted_zero]
  | succ N ih=>rw [adaptiveCompleted_step,ih,adaptiveResetSquare_zero,Finset.sum_range_succ]
lemma actual_step_squareMoment (a:ℕ→ℝ)(N:ℕ){p:ℝ}(hp:0≤ p):
    squareMoment (fun i:Fin N=>a (i.val+1)-a i.val) p=ENNReal.ofReal ((adaptiveCompletedEnergy a 0 N)^(p/2)):=by
  unfold squareMoment
  rw [adaptiveCompleted_zero_coeff,←ENNReal.ofReal_sum_of_nonneg (fun i _=>sq_nonneg _),ENNReal.ofReal_rpow_of_nonneg (Finset.sum_nonneg fun i _=>sq_nonneg _) (by positivity)]
  congr 2
  rw [Finset.sum_range]
  simp [Real.norm_eq_abs,sq_abs]
theorem actual_heatPath_square_Lp {n:ℕ}(s:ℕ→ℝ≥0)(hs:Antitone s){g:Plane→ℝ}
    (hmg:Measurable g)(hg:Integrable g){M p:ℝ}(hM:∀x,|g x|≤ M)(hp:1<p):
    (∫⁻z,squareMoment (fun i:Fin (n+1)=>heatPath s g (i.val+1) z-heatPath s g i.val z) p ∂gaussianPathMeasure n s)≤
      heatAdaptiveLpC p*(∫⁻z,ENNReal.ofReal (|heatPath s g (n+1) z|^p) ∂gaussianPathMeasure n s):=by
  have he:∀z:Plane×(Fin (n+1)→Plane),squareMoment (fun i:Fin (n+1)=>heatPath s g (i.val+1) z-heatPath s g i.val z) p=
      ENNReal.ofReal ((adaptiveCompletedEnergy (fun i=>heatPath s g i z) 0 (n+1))^(p/2)):=
    fun z=>actual_step_squareMoment (fun i=>heatPath s g i z) (n+1) (show 0≤ p by linarith)
  simp_rw [he]
  exact actual_heatPath_adaptive_completed_Lp s hs hmg hg hM (c:=0) (by norm_num) hp

end
end R324

end

/-! ## R324.ActualHeatSquareLp -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Finset Real
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 3000000

set_option maxHeartbeats 2000000 in
theorem actual_heatReal_long_square_Lp {n:ℕ}(s:ℕ→ℝ≥0)(hs:Antitone s)(hEnd:s (n+1)=0)
    {g:Plane→ℝ}(hmg:Measurable g)(hg:Integrable g){M p:ℝ}(hM:∀x,|g x|≤ M)(hp:1<p):
    (∫⁻x,squareMoment (fun i:Fin (n+1)=>
      heatReal (s (i.val+1)+s (i.val+1)) g x-heatReal (s i.val+s i.val) g x) p)≤
      heatAdaptiveLpC p*(∫⁻x,ENNReal.ofReal (|g x|^p)):=by
  let ν:=gaussianNoise n s
  let a:(Fin (n+1)→Plane)×Plane→ℕ→ℝ:=fun z k=>rootedHeatPath (n:=n) s g k z
  let b:((Fin (n+1)→Plane)×Plane)→Fin (n+1)→ℝ:=fun z i=>a z (i.val+1)-a z i.val
  have ha:∀k,Measurable (fun z=>a z k):=fun k=>rootedHeatPath_measurable (n:=n) s hmg k
  have hb:∀i,Measurable (fun z=>b z i):=fun i=>(ha (i.val+1)).sub (ha i.val)
  have hi:∀x k,Integrable (fun z=>a (z,x) k) ν:=fun x k=>(integrable_const M).mono'
    ((ha k).comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
    (Eventually.of_forall fun z=>by simpa only [a,rootedHeatPath,Real.norm_eq_abs] using heatPath_bound (n:=n) s hmg hM k (x+(∑i:Fin (n+1),z i),z))
  have hPt:∀x,squareMoment (fun i:Fin (n+1)=>
      heatReal (s (i.val+1)+s (i.val+1)) g x-heatReal (s i.val+s i.val) g x) p≤
        ∫⁻z,squareMoment (b (z,x)) p ∂ν:=by
    intro x
    have he:∀i:Fin (n+1),heatReal (s (i.val+1)+s (i.val+1)) g x-heatReal (s i.val+s i.val) g x=(∫z,b (z,x) i ∂ν):=by
      intro i
      exact congrArg₂ (·-·) ((actual_rootedHeatPath_average (n:=n) s hs hEnd hmg hM (by omega:i.val+1≤ n+1) x).symm)
        ((actual_rootedHeatPath_average (n:=n) s hs hEnd hmg hM (by omega:i.val≤ n+1) x).symm) |>.trans
        ((integral_sub (hi x (i.val+1)) (hi x i.val)).symm)
    simp_rw [he]
    exact actual_squareMoment_average (I:=Fin (n+1)) (E:=ℝ) (Y:=Fin (n+1)→Plane) ν (fun z=>b (z,x)) (fun i=>(hb i).comp (measurable_id.prodMk measurable_const))
      (fun i=>(hi x (i.val+1)).sub (hi x i.val)) hp.le
  refine (lintegral_mono hPt).trans ?_
  rw [←lintegral_prod_symm _ (squareMoment_measurable (I:=Fin (n+1)) (E:=ℝ) b hb p).aemeasurable]
  let F:Plane×(Fin (n+1)→Plane)→ℝ≥0∞:=fun z=>squareMoment (fun i:Fin (n+1)=>heatPath (n:=n) s g (i.val+1) z-heatPath (n:=n) s g i.val z) p
  have hF:Measurable F:=squareMoment_measurable (I:=Fin (n+1)) (E:=ℝ) _ (fun i=>(heatPath_measurable (n:=n) s hmg (i.val+1)).sub (heatPath_measurable (n:=n) s hmg i.val)) _
  change (∫⁻z,F (z.2+(∑i:Fin (n+1),z.1 i),z.1) ∂ν.prod volume)≤_
  rw [actual_shifted_path_lintegral (n:=n) s F hF,←actual_terminal_path_energy_Lp (n:=n) s hEnd g hmg p]
  exact actual_heatPath_square_Lp (n:=n) s hs hmg hg hM hp
end
end R324

end

/-! ## R324.ActualHeatSquareSequenceLp -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Finset Real Complex
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 2600000
variable {N:ℕ}
theorem actual_heatReal_monotone_square_Lp (t:Time N→ℝ≥0)(ht:Monotone t)
    {g:Plane→ℝ}(hmg:Measurable g)(hg:Integrable g){M p:ℝ}(hM:∀x,|g x|≤ M)(hp:1<p):
    (∫⁻x,squareMoment (fun i:Fin N=>heatReal (t i.succ) g x-heatReal (t i.castSucc) g x) p)≤
      heatAdaptiveLpC p*(∫⁻x,ENNReal.ofReal (|g x|^p)):=by
  let u:Time N→ℝ≥0:=fun i=>t i.rev
  have hu:Antitone u:=fun i j hij=>ht (Fin.rev_le_rev.mpr hij)
  let s:=reversedHalfTimes u
  have h:=actual_heatReal_long_square_Lp (n:=N) s (reversedHalfTimes_antitone hu) (reversedHalfTimes_end u) hmg hg hM hp
  refine (lintegral_mono (fun x=>?_)).trans h
  unfold squareMoment
  apply ENNReal.rpow_le_rpow _ (by positivity:p/2≥0)
  let b:Fin (N+1)→ℝ≥0∞:=fun j=>ENNReal.ofReal (‖heatReal (s (j.val+1)+s (j.val+1)) g x-heatReal (s j.val+s j.val) g x‖^2)
  have he:∀i:Fin N,ENNReal.ofReal (‖heatReal (t i.succ) g x-heatReal (t i.castSucc) g x‖^2)=b i.rev.castSucc:=by
    intro i
    have h1:s i.rev.val+s i.rev.val=t i.succ:=by
      change reversedHalfTimes u i.rev.castSucc.val+reversedHalfTimes u i.rev.castSucc.val=_
      rw [reversedHalfTimes_twice]
      simp [u,←Fin.rev_succ]
    have h2:s (i.rev.val+1)+s (i.rev.val+1)=t i.castSucc:=by
      change reversedHalfTimes u i.rev.succ.val+reversedHalfTimes u i.rev.succ.val=_
      rw [reversedHalfTimes_twice]
      simp [u,←Fin.rev_castSucc]
    unfold b
    change _=ENNReal.ofReal (‖heatReal (s (i.rev.val+1)+s (i.rev.val+1)) g x-heatReal (s i.rev.val+s i.rev.val) g x‖^2)
    rw [h1,h2,norm_sub_rev]
  simp_rw [he]
  change (∑i:Fin N,b i.rev.castSucc)≤∑j:Fin (N+1),b j
  rw [show (∑i:Fin N,b i.rev.castSucc)=∑i:Fin N,b i.castSucc from Equiv.sum_comp (Fin.revPerm (n:=N)) (fun i=>b i.castSucc),
    ←Finset.sum_image (f:=b) (fun i _ j _ h=>Fin.castSucc_injective _ h)]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _=>bot_le)

theorem actual_complex_heat_monotone_square_Lp (t:Time N→ℝ≥0)(ht:Monotone t)
    {g:Plane→ℂ}(hmg:Measurable g)(hg:Integrable g){M p:ℝ}(hM:∀x,‖g x‖≤ M)(hp:1<p):
    (∫⁻x,squareMoment (fun i:Fin N=>heatConvolution (t i.succ) g x-heatConvolution (t i.castSucc) g x) p)≤
      2*2^(p/2)*heatAdaptiveLpC p*(∫⁻x,ENNReal.ofReal (‖g x‖^p)):=by
  let fr:Plane→ℝ:=fun x=>(g x).re
  let fi:Plane→ℝ:=fun x=>(g x).im
  have hmr:Measurable fr:=Complex.continuous_re.measurable.comp hmg
  have hmi:Measurable fi:=Complex.continuous_im.measurable.comp hmg
  have hr:Integrable fr:=Complex.reCLM.integrable_comp hg
  have hi:Integrable fi:=Complex.imCLM.integrable_comp hg
  have hMr:∀x,|fr x|≤ M:=fun x=>(Complex.abs_re_le_norm _).trans (hM _)
  have hMi:∀x,|fi x|≤ M:=fun x=>(Complex.abs_im_le_norm _).trans (hM _)
  let R:Plane→ℝ≥0∞:=fun x=>squareMoment (fun i:Fin N=>heatReal (t i.succ) fr x-heatReal (t i.castSucc) fr x) p
  let I:Plane→ℝ≥0∞:=fun x=>squareMoment (fun i:Fin N=>heatReal (t i.succ) fi x-heatReal (t i.castSucc) fi x) p
  have hPt:∀x,squareMoment (fun i:Fin N=>heatConvolution (t i.succ) g x-heatConvolution (t i.castSucc) g x) p≤
      2^(p/2)*(R x+I x):=by
    intro x
    unfold squareMoment R I
    have hEq:∀i:Fin N,ENNReal.ofReal (‖heatConvolution (t i.succ) g x-heatConvolution (t i.castSucc) g x‖^2)=
      ENNReal.ofReal (‖heatReal (t i.succ) fr x-heatReal (t i.castSucc) fr x‖^2)+
      ENNReal.ofReal (‖heatReal (t i.succ) fi x-heatReal (t i.castSucc) fi x‖^2):=by
      intro i
      rw [←Complex.normSq_eq_norm_sq,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,heatConvolution_re _ hmg hM,heatConvolution_re _ hmg hM,
        heatConvolution_im _ hmg hM,heatConvolution_im _ hmg hM]
      simp only [Real.norm_eq_abs,sq_abs]
      rw [←ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
      congr 1
      ring
    simp_rw [hEq,Finset.sum_add_distrib]
    exact ennreal_rpow_add_coarse _ _ (by positivity)
  have hmR:Measurable R:=squareMoment_measurable _ (fun i=>(heatReal_measurable _ hmr).sub (heatReal_measurable _ hmr)) _
  have hmI:Measurable I:=squareMoment_measurable _ (fun i=>(heatReal_measurable _ hmi).sub (heatReal_measurable _ hmi)) _
  have hR:=actual_heatReal_monotone_square_Lp t ht hmr hr hMr hp
  have hI:=actual_heatReal_monotone_square_Lp t ht hmi hi hMi hp
  have hBr:(∫⁻x,ENNReal.ofReal (|fr x|^p))≤∫⁻x,ENNReal.ofReal (‖g x‖^p):=
    lintegral_mono fun x=>ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (abs_nonneg _) (Complex.abs_re_le_norm _) (by linarith))
  have hBi:(∫⁻x,ENNReal.ofReal (|fi x|^p))≤∫⁻x,ENNReal.ofReal (‖g x‖^p):=
    lintegral_mono fun x=>ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (abs_nonneg _) (Complex.abs_im_le_norm _) (by linarith))
  refine (lintegral_mono hPt).trans ?_
  rw [lintegral_const_mul _ (f:=fun x=>R x+I x) (hmR.add hmI),lintegral_add_left hmR]
  exact (mul_le_mul_right (add_le_add (hR.trans (mul_le_mul_right hBr _)) (hI.trans (mul_le_mul_right hBi _))) _).trans_eq (by ring)

theorem actual_heatDifference_square_Lp (S:Finset ℤ){g:Plane→ℂ}(hmg:Measurable g)(hg:Integrable g){M p:ℝ}
    (hM:∀x,‖g x‖≤ M)(hp:1<p):
    (∫⁻x,(∑j∈S,ENNReal.ofReal (‖heatDifference j g x‖^2))^(p/2))≤
      2*2^(p/2)*heatAdaptiveLpC p*(∫⁻x,ENNReal.ofReal (‖g x‖^p)):=by
  by_cases hs:S.Nonempty
  · let a:=S.min' hs
    let b:=S.max' hs
    let n:ℕ:=(b-a+1).toNat
    have hn:(n:ℤ)=b-a+1:=Int.toNat_of_nonneg (by linarith [Finset.min'_le S b (Finset.max'_mem _ _)])
    let t:Time n→ℝ≥0:=fun i=>heatScale (a+(i.val:ℤ))
    have ht:Monotone t:=fun i j hij=>heatScale_mono (by change a+(i.val:ℤ)≤ a+(j.val:ℤ);exact add_le_add_right (by exact_mod_cast hij) _)
    have h:=actual_complex_heat_monotone_square_Lp t ht hmg hg hM hp
    refine (lintegral_mono (fun x=>?_)).trans h
    unfold squareMoment
    apply ENNReal.rpow_le_rpow _ (by positivity:p/2≥0)
    have he:∀i:Fin n,ENNReal.ofReal (‖heatConvolution (t i.succ) g x-heatConvolution (t i.castSucc) g x‖^2)=
      ENNReal.ofReal (‖heatDifference (a+(i.val:ℤ)) g x‖^2):=by
      intro i
      unfold t heatDifference
      simp only [Fin.val_succ,Nat.cast_add,Nat.cast_one]
      change ENNReal.ofReal (‖heatConvolution (heatScale (a+((i.val:ℤ)+1))) g x-heatConvolution (heatScale (a+(i.val:ℤ))) g x‖^2)=_
      rw [norm_sub_rev,add_assoc]
    simp_rw [he]
    let e:=fun i:Fin n=>a+(i.val:ℤ)
    have hInject:Function.Injective e:=fun i j h=>Fin.ext (by unfold e at h;exact_mod_cast add_left_cancel h)
    change (∑j∈S,ENNReal.ofReal (‖heatDifference j g x‖^2))≤∑i:Fin n,ENNReal.ofReal (‖heatDifference (e i) g x‖^2)
    rw [←Finset.sum_image (f:=fun j=>ENNReal.ofReal (‖heatDifference j g x‖^2)) hInject.injOn]
    apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun _ _ _=>bot_le)
    intro j hj
    have hja:=Finset.min'_le S j hj
    have hjb:=Finset.le_max' S j hj
    have hej:a+((j-a).toNat:ℤ)=j:=by rw [Int.toNat_of_nonneg (sub_nonneg.mpr hja)];ring
    have hjn:(j-a).toNat<n:=by
      rw [←Int.ofNat_lt,Int.toNat_of_nonneg (sub_nonneg.mpr hja),hn];linarith
    exact Finset.mem_image.mpr ⟨⟨(j-a).toNat,hjn⟩,Finset.mem_univ _,hej⟩
  · rw [Finset.not_nonempty_iff_eq_empty.mp hs]
    simp [ENNReal.zero_rpow_of_pos (show 0<p/2 by linarith)]
end
end R324

end

/-! ## R324.ActualLineChart -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Real Complex Finset
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 2400000

def realLineIso : ℝ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 1) where
  toLinearEquiv:=(LinearEquiv.funUnique (Fin 1) ℝ ℝ).symm.trans (EuclideanSpace.equiv (Fin 1) ℝ).toLinearEquiv.symm
  norm_map' r:=by
    rw [EuclideanSpace.norm_eq]
    simp [LinearEquiv.funUnique,EuclideanSpace.equiv]
    rw [Real.sqrt_sq_eq_abs] <;> rfl
lemma realLineIso_zero_coord (t:ℝ):realLineIso t 0=t:=rfl
lemma realLineIso_measurePreserving:MeasurePreserving realLineIso volume volume:=realLineIso.measurePreserving

def complexCircleRotation (z:Circle):ℂ ≃ₗᵢ[ℝ] ℂ:=by
  letI : Fact (Module.finrank ℝ ℂ=2):=⟨Complex.finrank_real_complex⟩
  exact Complex.orientation.rotation ((z:ℂ).arg:Real.Angle)
lemma complexCircleRotation_apply (z:Circle)(w:ℂ):complexCircleRotation z w=(z:ℂ)*w:=by
  unfold complexCircleRotation
  rw [Complex.rotation]
  congr 1
  rw [Real.Angle.toCircle_coe,Circle.exp_arg]
def circleLineChart (z:Circle):ℝ×ℝ ≃ᵐ Plane:=
  (Complex.measurableEquivRealProd.symm.trans (complexCircleRotation z).toMeasurableEquiv).trans
    Complex.orthonormalBasisOneI.repr.toMeasurableEquiv
lemma circleLineChart_preserving (z:Circle):MeasurePreserving (circleLineChart z) (volume.prod volume) volume:=by
  exact (Complex.orthonormalBasisOneI.repr.measurePreserving.comp
    ((complexCircleRotation z).measurePreserving.comp (Complex.volume_preserving_equiv_real_prod.symm _)))
lemma circleLineChart_eq (z:Circle)(u v:ℝ):
    circleLineChart z (u,v)=Complex.orthonormalBasisOneI.repr ((z:ℂ)*((u:ℂ)+(v:ℂ)*Complex.I)):=by
  change Complex.orthonormalBasisOneI.repr (complexCircleRotation z (Complex.measurableEquivRealProd.symm (u,v)))=_
  rw [complexCircleRotation_apply]
  have he:Complex.measurableEquivRealProd.symm (u,v)=(u:ℂ)+(v:ℂ)*Complex.I:=by
    apply Complex.ext <;> simp [Complex.measurableEquivRealProd]
  rw [he]
lemma euclideanCircle_repr (z:Circle):euclideanCircle z=Complex.orthonormalBasisOneI.repr z:=by
  change (WithLp.equiv 2 (Fin 2→ℝ)).symm ![(z:ℂ).re,(z:ℂ).im] = Complex.orthonormalBasisOneI.repr (z:ℂ)
  apply (WithLp.equiv 2 (Fin 2→ℝ)).injective
  rw [Equiv.apply_symm_apply]
  exact (Complex.orthonormalBasisOneI_repr_apply (z:ℂ)).symm
lemma circleLineChart_add (z:Circle)(u v t:ℝ):
    circleLineChart z (u+t,v)=circleLineChart z (u,v)+t•euclideanCircle z:=by
  rw [circleLineChart_eq,circleLineChart_eq,euclideanCircle_repr,←map_smul,←map_add]
  congr 1
  push_cast
  rw [Complex.real_smul]
  ring
lemma circleLineChart_sub (z:Circle)(u v t:ℝ):
    circleLineChart z (u-t,v)=circleLineChart z (u,v)-t•euclideanCircle z:=by
  rw [sub_eq_add_neg,circleLineChart_add,neg_smul,sub_eq_add_neg]

lemma realLineIso_ball (x:ℝ){r:ℝ}(hr:0<r):
    realLineIso ⁻¹' Metric.ball (realLineIso x) r=Ioo (x-r) (x+r):=by
  ext y
  change dist (realLineIso y) (realLineIso x)<r ↔ _
  rw [realLineIso.isometry.dist_eq,Real.dist_eq,abs_lt]
  constructor <;> intro h <;> constructor <;> linarith [h.1,h.2]
lemma realLineIso_ball_volume (x:ℝ){r:ℝ}(hr:0<r):
    volume (Metric.ball (realLineIso x) r)=ENNReal.ofReal (2*r):=by
  rw [←realLineIso_measurePreserving.measure_preimage Metric.isOpen_ball.measurableSet.nullMeasurableSet,
    realLineIso_ball x hr,Real.volume_Ioo]
  congr 1
  ring
end
end R324

end

/-! ## R324.ActualRealCenteredStrong -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Real Finset Metric
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 1200000

def realCenteredMax (h:ℝ→ℝ)(u:ℝ):ℝ≥0∞:=
  R136.posMax 0 (fun z=>ENNReal.ofReal (h (realLineIso.symm z))) (realLineIso u)
def realCenteredStrongC (p:ℝ):ℝ≥0∞:=ENNReal.ofReal ((2*3)*p*2^(p-1)/(p-1))
lemma realCenteredMax_measurable {h:ℝ→ℝ}(hm:Measurable h):Measurable (realCenteredMax h):=
  (R136.posMax_measurable (d:=1) (show 0≤(0:ℝ) from le_rfl) (fun z=>ENNReal.ofReal (h (realLineIso.symm z)))).comp realLineIso.continuous.measurable
lemma realCenteredMax_bound {h:ℝ→ℝ}{M:ℝ}(hM:∀u,h u≤ M)(u:ℝ):realCenteredMax h u≤ ENNReal.ofReal M:=by
  unfold realCenteredMax R136.posMax R136.posApertureAvg
  apply iSup_le
  intro r
  apply iSup_le
  intro y
  split_ifs with hY
  · refine le_trans ?_ (R17.posBallAvg_const (d:=1) (ENNReal.ofReal M) y hY.1).le
    unfold R136.posBallAvg
    exact ENNReal.div_le_div_right (lintegral_mono (fun _=>ENNReal.ofReal_le_ofReal (hM _))) _
  · exact bot_le

theorem realCenteredMax_strong {h:ℝ→ℝ}(hm:Measurable h)(hi:Integrable h volume)(hn:∀u,0≤ h u)
    {M p:ℝ}(hb:∀x,h x≤ M)(hp:1<p):
    (∫⁻u,(realCenteredMax h u)^p)≤ realCenteredStrongC p*(∫⁻u,ENNReal.ofReal ((h u)^p)):=by
  let g:EuclideanSpace ℝ (Fin 1)→ℝ:=fun z=>h (realLineIso.symm z)
  have hmg:Measurable g:=hm.comp realLineIso.symm.continuous.measurable
  have hig:Integrable g volume:=(realLineIso.symm.measurePreserving.integrable_comp hm.aestronglyMeasurable).2 hi
  have hnG:∀z,0≤ g z:=fun z=>hn _
  have H:=R17.actual_maximal_strong_rpow (d:=1) hmg hig hnG (α:=0) (by norm_num) hp
  have he:∀u,ENNReal.ofReal ((R17.maxReal 0 g (realLineIso u))^p)=(realCenteredMax h u)^p:=by
    intro u
    unfold R17.maxReal
    change ENNReal.ofReal ((realCenteredMax h u).toReal^p)=_
    rw [←ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by linarith),ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (realCenteredMax_bound hb u))]
  have hgM:Measurable (fun z=>ENNReal.ofReal ((R17.maxReal 0 g z)^p)):=
    (((R136.posMax_measurable (d:=1) (show 0≤(0:ℝ) from le_rfl) (fun z=>ENNReal.ofReal (g z))).ennreal_toReal).pow_const p).ennreal_ofReal
  rw [←realLineIso_measurePreserving.lintegral_comp hgM] at H
  simp_rw [he] at H
  rw [←realLineIso_measurePreserving.lintegral_comp (hmg.pow_const p).ennreal_ofReal] at H
  simpa [g,realCenteredStrongC] using H

end
end R324

end

/-! ## R324.ActualLineStrongMax -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Real Finset Metric
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 1200000

lemma realCenteredAvg_compare {h:ℝ→ℝ}(hm:Measurable h)(u:ℝ){r:ℝ}(hr:0<r):
    (∫⁻y in Ioo (u-r) (u+r),ENNReal.ofReal (h y))/ENNReal.ofReal (2*r)≤ realCenteredMax h u:=by
  let g:EuclideanSpace ℝ (Fin 1)→ℝ≥0∞:=fun z=>ENNReal.ofReal (h (realLineIso.symm z))
  have hI:∫⁻y in Ioo (u-r) (u+r),ENNReal.ofReal (h y) =
      ∫⁻z in Metric.ball (realLineIso u) r,g z:=by
    have h:=realLineIso_measurePreserving.restrict_preimage_emb realLineIso.toMeasurableEquiv.measurableEmbedding
      (Metric.ball (realLineIso u) r)
    rw [realLineIso_ball u hr] at h
    simpa [g] using (h.lintegral_comp (hm.comp realLineIso.symm.continuous.measurable).ennreal_ofReal)
  rw [hI,←realLineIso_ball_volume u hr]
  exact R136.posAvg_le_max (d:=1) hr (by simp)

lemma annularLineAvg_bound {h:ℝ→ℝ}(hm:Measurable h)(u:ℝ){R:ℝ}(hR:0<R):
    (∫⁻t in Ioc (1:ℝ) 2,ENNReal.ofReal (h (u+R*t)))≤6*realCenteredMax h u:=by
  let I:=Ioo (u-3*R) (u+3*R)
  let G:ℝ→ℝ≥0∞:=I.indicator (fun y=>ENNReal.ofReal (h y))
  have hmG:Measurable G:=hm.ennreal_ofReal.indicator measurableSet_Ioo
  have hPt:(∫⁻t in Ioc (1:ℝ) 2,ENNReal.ofReal (h (u+R*t)))≤∫⁻t,G (u+R*t):=by
    rw [←lintegral_indicator measurableSet_Ioc]
    apply lintegral_mono
    intro t
    by_cases ht:t∈Ioc (1:ℝ) 2
    · have ht':u+R*t∈I:=⟨by nlinarith [ht.1,ht.2],by nlinarith [ht.1,ht.2]⟩
      simp only [indicator_of_mem ht,G,indicator_of_mem ht']
      exact le_rfl
    · rw [indicator_of_notMem ht];exact bot_le
  have hMap:Measure.map (fun t:ℝ=>u+R*t) volume=ENNReal.ofReal R⁻¹•volume:=by
    have he:(fun t:ℝ=>u+R*t)=(fun y:ℝ=>y+u)∘(fun t:ℝ=>R*t):=by funext t;simp [add_comm]
    rw [he,←Measure.map_map (measurable_add_const u) (measurable_const_mul R),Real.map_volume_mul_left hR.ne',
      abs_of_pos (inv_pos.mpr hR),Measure.map_smul _ (measurable_add_const u).aemeasurable,(measurePreserving_add_right volume u).map_eq]
  refine hPt.trans ?_
  rw [←lintegral_map hmG (show Measurable (fun t:ℝ=>u+R*t) from measurable_const.add (measurable_const.mul measurable_id)),hMap,lintegral_smul_measure]
  unfold G
  rw [lintegral_indicator measurableSet_Ioo]
  have hAvg:=realCenteredAvg_compare hm u (r:=3*R) (by positivity)
  refine le_trans ?_ (mul_le_mul_right hAvg 6)
  rw [div_eq_mul_inv]
  change ENNReal.ofReal R⁻¹ * _ ≤ _
  have he:ENNReal.ofReal R⁻¹=6*(ENNReal.ofReal (2*(3*R)))⁻¹:=by
    rw [←ENNReal.ofReal_inv_of_pos (by positivity:0<2*(3*R)),←ENNReal.ofReal_ofNat (n:=6),
      ←ENNReal.ofReal_mul (by norm_num:0≤(6:ℝ))]
    congr 1
    field_simp [hR.ne']
    <;> ring
  rw [he]
  exact le_of_eq (by ac_rfl)

end
end R324

end

/-! ## R324.ActualDirectionalMaxLp -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Real Finset
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 2400000
variable {I:Type*}[Fintype I]

def directionalPositiveAvg (R:ℝ)(h:Plane→ℝ)(z:Circle)(x:Plane):ℝ≥0∞:=
  ∫⁻t in Ioc (1:ℝ) 2,ENNReal.ofReal (h (x+(R*t)•euclideanCircle z))
def directionalPositiveMax (r:I→ℝ)(h:Plane→ℝ)(z:Circle)(x:Plane):ℝ≥0∞:=
  Finset.univ.sup (fun i=>directionalPositiveAvg (r i) h z x)
lemma directionalPositiveAvg_measurable (R:ℝ){h:Plane→ℝ}(hm:Measurable h):
    Measurable (fun zx:Circle×Plane=>directionalPositiveAvg R h zx.1 zx.2):=by
  let f:(Circle×Plane)×ℝ→ℝ≥0∞:=fun p=>ENNReal.ofReal (h (p.1.2+annulusShift R (p.1.1,p.2)))
  have hf:Measurable f:=(hm.comp ((measurable_snd.comp measurable_fst).add
    ((annulusShift_measurable R).comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)))).ennreal_ofReal
  exact hf.lintegral_prod_right'
lemma directionalPositiveMax_measurable (r:I→ℝ){h:Plane→ℝ}(hm:Measurable h):
    Measurable (fun zx:Circle×Plane=>directionalPositiveMax r h zx.1 zx.2):=by
  unfold directionalPositiveMax
  have hS:∀S:Finset I,Measurable (fun zx:Circle×Plane=>S.sup (fun i=>directionalPositiveAvg (r i) h zx.1 zx.2)):=by
    intro S
    induction S using Finset.induction_on with
    | empty=>simpa using (measurable_const:Measurable (fun _:Circle×Plane=>(0:ℝ≥0∞)))
    | @insert i S hi ih=>simp_rw [Finset.sup_insert];exact (directionalPositiveAvg_measurable _ hm).max ih
  exact hS Finset.univ

lemma directionalMax_chart_bound (r:I→ℝ)(hr:∀i,0<r i){h:Plane→ℝ}(hm:Measurable h)
    (z:Circle)(u v:ℝ):
    directionalPositiveMax r h z (circleLineChart z (u,v))≤6*realCenteredMax (fun y=>h (circleLineChart z (y,v))) u:=by
  unfold directionalPositiveMax
  apply Finset.sup_le
  intro i hi
  unfold directionalPositiveAvg
  simp_rw [←circleLineChart_add]
  exact annularLineAvg_bound (hm.comp ((circleLineChart z).measurable.comp (measurable_id.prodMk measurable_const))) u (hr i)

theorem actual_directional_max_Lp (r:I→ℝ)(hr:∀i,0<r i){h:Plane→ℝ}(hm:Measurable h)(hi:Integrable h volume)
    (hn:∀x,0≤ h x){M p:ℝ}(hB:∀x,h x≤ M)(hp:1<p)(z:Circle):
    (∫⁻x,(directionalPositiveMax r h z x)^p)≤
      (6:ℝ≥0∞)^p*realCenteredStrongC p*(∫⁻x,ENNReal.ofReal ((h x)^p)):=by
  let A:=circleLineChart z
  let H:ℝ×ℝ→ℝ:=fun uv=>h (A uv)
  let D:ℝ×ℝ→ℝ≥0∞:=fun uv=>(directionalPositiveMax r h z (A uv))^p
  have hA:=circleLineChart_preserving z
  have hH:Measurable H:=hm.comp A.measurable
  have hD:Measurable D:=(((directionalPositiveMax_measurable r hm).comp (measurable_const.prodMk A.measurable))).pow_const p
  have hHI:Integrable H (volume.prod volume):=(hA.integrable_comp hm.aestronglyMeasurable).2 hi
  obtain ⟨hF,_⟩:=(integrable_prod_iff' hHI.aestronglyMeasurable).mp hHI
  have hPt:∀ᵐv:ℝ ∂volume,(∫⁻u,D (u,v))≤
      (6:ℝ≥0∞)^p*realCenteredStrongC p*(∫⁻u,ENNReal.ofReal ((H (u,v))^p)):=by
    filter_upwards [hF] with v hv
    have hM:Measurable (fun u=>H (u,v)):=hH.comp (measurable_id.prodMk measurable_const)
    have hh:=realCenteredMax_strong hM hv (fun u=>hn _) (fun u=>hB _) hp
    have hPoint:∀u,D (u,v)≤(6:ℝ≥0∞)^p*(realCenteredMax (fun y=>H (y,v)) u)^p:=by
      intro u
      exact (ENNReal.rpow_le_rpow (directionalMax_chart_bound r hr hm z u v) (by linarith:0≤ p)).trans_eq
        (ENNReal.mul_rpow_of_nonneg _ _ (by linarith))
    refine (lintegral_mono hPoint).trans ?_
    rw [lintegral_const_mul _ ((realCenteredMax_measurable hM).pow_const p)]
    exact (mul_le_mul_right hh _).trans_eq (by ring)
  have hm1:Measurable (fun x:Plane=>(directionalPositiveMax r h z x)^p):=
    ((directionalPositiveMax_measurable r hm).comp (measurable_const.prodMk measurable_id)).pow_const p
  have hm2:Measurable (fun x:Plane=>ENNReal.ofReal ((h x)^p)):=(hm.pow_const p).ennreal_ofReal
  rw [←hA.lintegral_comp hm1,←hA.lintegral_comp hm2]
  change (∫⁻uv,D uv ∂volume.prod volume)≤_* (∫⁻uv,ENNReal.ofReal ((H uv)^p) ∂volume.prod volume)
  rw [lintegral_prod_symm _ hD.aemeasurable,lintegral_prod_symm _ ((hH.pow_const p).ennreal_ofReal).aemeasurable]
  have hMe:Measurable (fun v:ℝ=>∫⁻u,ENNReal.ofReal ((H (u,v))^p)):=((hH.pow_const p).ennreal_ofReal).lintegral_prod_left'
  rw [←lintegral_const_mul _ hMe]
  exact lintegral_mono_ae hPt
end
end R324

end

/-! ## R324.ActualMassHolder -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Real
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 1900000
variable {Y:Type*}[MeasurableSpace Y]
lemma lintegral_power_le_mass (ν:Measure Y)(f:Y→ℝ≥0∞)(hf:Measurable f){p:ℝ}(hp:1<p):
    (∫⁻y,f y ∂ν)^p≤(ν univ)^(p-1)*(∫⁻y,(f y)^p ∂ν):=by
  have hq:=Real.HolderConjugate.conjExponent hp
  have hh:=ENNReal.lintegral_mul_le_Lp_mul_Lq ν hq hf.aemeasurable (g:=fun _=>1) measurable_const.aemeasurable
  simp only [Pi.mul_apply,mul_one,ENNReal.one_rpow,lintegral_const,one_mul] at hh
  have hR:=ENNReal.rpow_le_rpow hh (by linarith:0≤ p)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by linarith:0≤ p),←ENNReal.rpow_mul,one_div_mul_cancel (by linarith:p≠0),ENNReal.rpow_one,
    ←ENNReal.rpow_mul,Real.conjExponent,show 1/(p/(p-1))*p=p-1 by field_simp <;> ring,mul_comm] at hR
  exact hR
end
end R324

end

/-! ## R324.ActualAngularDirectionalMax -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Real Finset
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 2400000
variable {I:Type*}[Fintype I]
def angularAbsMeasure (K:Circle→ℂ):Measure Circle:=circleProb.withDensity (fun z=>ENNReal.ofReal ‖K z‖)
def angularMass (K:Circle→ℂ):ℝ≥0∞:=∫⁻z,ENNReal.ofReal ‖K z‖ ∂circleProb
lemma angularMass_ne_top {K:Circle→ℂ}(hK:Integrable K circleProb):angularMass K≠⊤:=by
  unfold angularMass
  exact ((hasFiniteIntegral_iff_norm K).mp hK.hasFiniteIntegral).ne
lemma angularAbsMeasure_mass {K:Circle→ℂ}(hmK:Measurable K):angularAbsMeasure K univ=angularMass K:=by
  unfold angularAbsMeasure angularMass
  calc
    _=∫⁻_z:Circle,(1:ℝ≥0∞) ∂circleProb.withDensity (fun z=>ENNReal.ofReal ‖K z‖):=by simp
    _=_:=by rw [lintegral_withDensity_eq_lintegral_mul circleProb hmK.norm.ennreal_ofReal measurable_const];simp
lemma angularAbsMeasure_finite {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb):IsFiniteMeasure (angularAbsMeasure K):=by
  constructor
  rw [angularAbsMeasure_mass hmK]
  exact lt_top_iff_ne_top.mpr (angularMass_ne_top hK)
def angularDirectionalMax (K:Circle→ℂ)(r:I→ℝ)(h:Plane→ℝ)(x:Plane):ℝ≥0∞:=
  ∫⁻z,directionalPositiveMax r h z x ∂angularAbsMeasure K
lemma angularDirectionalMax_measurable {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (r:I→ℝ){h:Plane→ℝ}(hm:Measurable h):Measurable (angularDirectionalMax K r h):=by
  letI:=angularAbsMeasure_finite hmK hK
  exact (directionalPositiveMax_measurable r hm).lintegral_prod_left'
theorem actual_angular_directional_max_Lp {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (r:I→ℝ)(hr:∀i,0<r i){h:Plane→ℝ}(hm:Measurable h)(hi:Integrable h volume)
    (hn:∀x,0≤ h x){M p:ℝ}(hB:∀x,h x≤ M)(hp:1<p):
    (∫⁻x,(angularDirectionalMax K r h x)^p)≤
      (angularMass K)^p*(6:ℝ≥0∞)^p*realCenteredStrongC p*(∫⁻x,ENNReal.ofReal ((h x)^p)):=by
  let ν:=angularAbsMeasure K
  letI:IsFiniteMeasure ν:=angularAbsMeasure_finite hmK hK
  let D:=fun zx:Circle×Plane=>directionalPositiveMax r h zx.1 zx.2
  have hmD:Measurable D:=directionalPositiveMax_measurable r hm
  have hPt:∀x,(angularDirectionalMax K r h x)^p≤(angularMass K)^(p-1)*
      (∫⁻z,(D (z,x))^p ∂ν):=by
    intro x
    exact (lintegral_power_le_mass ν (fun z=>D (z,x)) (hmD.comp (measurable_id.prodMk measurable_const)) hp).trans_eq
      (by rw [show ν univ=angularMass K from angularAbsMeasure_mass hmK])
  refine (lintegral_mono hPt).trans ?_
  rw [lintegral_const_mul _ ((hmD.pow_const p).lintegral_prod_left'),
    ←lintegral_prod_symm _ (hmD.pow_const p).aemeasurable,lintegral_prod _ (hmD.pow_const p).aemeasurable]
  have hBd:∀z:Circle,(∫⁻x,(D (z,x))^p)≤(6:ℝ≥0∞)^p*realCenteredStrongC p*(∫⁻x,ENNReal.ofReal ((h x)^p)):=
    fun z=>actual_directional_max_Lp r hr hm hi hn hB hp z
  refine (mul_le_mul_right (lintegral_mono hBd) _).trans_eq ?_
  rw [lintegral_const,show ν univ=angularMass K from angularAbsMeasure_mass hmK]
  -- use a single power rewrite rather than changing every occurrence of W
  have he:(angularMass K)^(p-1)*angularMass K=(angularMass K)^p:=by
    calc
      _=(angularMass K)^(p-1)*(angularMass K)^(1:ℝ):=by rw [ENNReal.rpow_one]
      _=(angularMass K)^(p-1+1):=(ENNReal.rpow_add_of_nonneg (x:=angularMass K) (p-1) 1 (by linarith) (by norm_num)).symm
      _=_:=by congr 1;ring
  calc
    _=((angularMass K)^(p-1)*angularMass K)*((6:ℝ≥0∞)^p*realCenteredStrongC p*(∫⁻x,ENNReal.ofReal ((h x)^p))):=by ring
    _=_:=by rw [he];ring
end
end R324

end

/-! ## R324.ActualPositiveAnnulusTransport -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Real Finset
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 2600000

local instance : SigmaFinite annulusParamMeasure := by unfold annulusParamMeasure;infer_instance

def radialUnitMeasure:Measure ℝ:=volume.restrict (Ioc (1:ℝ) 2)
lemma radialUnitMeasure_mass:radialUnitMeasure univ=1:=by
  unfold radialUnitMeasure
  rw [Measure.restrict_apply_univ,Real.volume_Ioc]
  norm_num
instance radialUnitMeasure_probability:IsProbabilityMeasure radialUnitMeasure:=⟨radialUnitMeasure_mass⟩

def annularAbsMeasure (K:Circle→ℂ):Measure (Circle×ℝ):=(angularAbsMeasure K).prod radialUnitMeasure
lemma annularAbsMeasure_mass {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb):
    annularAbsMeasure K univ=angularMass K:=by
  letI:=angularAbsMeasure_finite hmK hK
  unfold annularAbsMeasure
  rw [←Set.univ_prod_univ,Measure.prod_prod,angularAbsMeasure_mass hmK,radialUnitMeasure_mass,mul_one]
lemma annularAbsMeasure_finite {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb):
    IsFiniteMeasure (annularAbsMeasure K):=by
  constructor
  rw [annularAbsMeasure_mass hmK hK]
  exact lt_top_iff_ne_top.mpr (angularMass_ne_top hK)
lemma annularAbsMeasure_lintegral {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    {F:Circle×ℝ→ℝ≥0∞}(hF:Measurable F):
    (∫⁻p,F p ∂annularAbsMeasure K)=∫⁻p,ENNReal.ofReal ‖K p.1‖*F p ∂annulusParamMeasure:=by
  letI:=angularAbsMeasure_finite hmK hK
  unfold annularAbsMeasure annulusParamMeasure
  have hWF:Measurable (fun p:Circle×ℝ=>ENNReal.ofReal ‖K p.1‖*F p):=((hmK.norm.ennreal_ofReal).comp measurable_fst).mul hF
  rw [lintegral_prod _ hF.aemeasurable,lintegral_prod _ hWF.aemeasurable]
  change (∫⁻z,∫⁻t,F (z,t) ∂radialUnitMeasure ∂angularAbsMeasure K)=_
  rw [angularAbsMeasure,lintegral_withDensity_eq_lintegral_mul circleProb hmK.norm.ennreal_ofReal hF.lintegral_prod_right']
  apply lintegral_congr
  intro z
  have hMe:Measurable (fun t:ℝ=>F (z,t)):=hF.comp (measurable_const.prodMk measurable_id)
  change ENNReal.ofReal ‖K z‖*(∫⁻t,F (z,t) ∂radialUnitMeasure)=∫⁻t,ENNReal.ofReal ‖K z‖*F (z,t) ∂radialUnitMeasure
  exact (lintegral_const_mul _ hMe).symm

def positiveAnnulus (K:Circle→ℂ)(R:ℝ)(F:Plane→ℝ≥0∞)(x:Plane):ℝ≥0∞:=
  ∫⁻p,F (x-annulusShift R p) ∂annularAbsMeasure K

lemma positiveAnnulus_measurable {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (R:ℝ){F:Plane→ℝ≥0∞}(hF:Measurable F):Measurable (positiveAnnulus K R F):=by
  letI : IsFiniteMeasure (annularAbsMeasure K):=annularAbsMeasure_finite hmK hK
  letI : SigmaFinite (annularAbsMeasure K):=IsFiniteMeasure.toSigmaFinite _
  exact (hF.comp (measurable_fst.sub ((annulusShift_measurable R).comp measurable_snd)) :
    Measurable (fun p:Plane×(Circle×ℝ)=>F (p.1-annulusShift R p.2))).lintegral_prod_right'

lemma actual_positiveAnnulus_pair {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (R:ℝ){F:Plane→ℝ≥0∞}(hF:Measurable F){h:Plane→ℝ}(hm:Measurable h):
    (∫⁻x,positiveAnnulus K R F x*ENNReal.ofReal (h x))=
      ∫⁻x,F x*(∫⁻p,ENNReal.ofReal (h (x+annulusShift R p)) ∂annularAbsMeasure K):=by
  let ν:=annularAbsMeasure K
  letI:IsFiniteMeasure ν:=annularAbsMeasure_finite hmK hK
  letI : SigmaFinite ν:=IsFiniteMeasure.toSigmaFinite _
  let A:Plane×(Circle×ℝ)→ℝ≥0∞:=fun p=>F (p.1-annulusShift R p.2)*ENNReal.ofReal (h p.1)
  let B:Plane×(Circle×ℝ)→ℝ≥0∞:=fun p=>F p.1*ENNReal.ofReal (h (p.1+annulusShift R p.2))
  have hmA:Measurable A:=(hF.comp (measurable_fst.sub ((annulusShift_measurable R).comp measurable_snd))).mul
    (hm.ennreal_ofReal.comp measurable_fst)
  have hmB:Measurable B:=(hF.comp measurable_fst).mul
    (hm.ennreal_ofReal.comp (measurable_fst.add ((annulusShift_measurable R).comp measurable_snd)))
  calc
    _=∫⁻p,A p ∂volume.prod ν:=by
      rw [lintegral_prod _ hmA.aemeasurable]
      apply lintegral_congr
      intro x
      unfold positiveAnnulus A
      have hMe:Measurable (fun p=>F (x-annulusShift R p)):=hF.comp (measurable_const.sub (annulusShift_measurable R))
      change (∫⁻p,F (x-annulusShift R p) ∂ν)*ENNReal.ofReal (h x)=∫⁻p,F (x-annulusShift R p)*ENNReal.ofReal (h x) ∂ν
      exact (lintegral_mul_const _ hMe).symm
    _=∫⁻p,B p ∂volume.prod ν:=by
      rw [lintegral_prod_symm _ hmA.aemeasurable,lintegral_prod_symm _ hmB.aemeasurable]
      apply lintegral_congr
      intro p
      have hM:=measurePreserving_add_right (volume:Measure Plane) (annulusShift R p)
      have hMe:Measurable (fun x:Plane=>A (x,p)):=hmA.comp (measurable_id.prodMk measurable_const)
      have hEq:=hM.lintegral_comp hMe
      simp only [A,B,add_sub_cancel_right] at hEq
      exact hEq.symm
    _=_:=by
      rw [lintegral_prod _ hmB.aemeasurable]
      apply lintegral_congr
      intro x
      unfold B
      have hMe:Measurable (fun p=>ENNReal.ofReal (h (x+annulusShift R p))):=hm.ennreal_ofReal.comp (measurable_const.add (annulusShift_measurable R))
      change (∫⁻p,F x*ENNReal.ofReal (h (x+annulusShift R p)) ∂ν)=F x*(∫⁻p,ENNReal.ofReal (h (x+annulusShift R p)) ∂ν)
      exact lintegral_const_mul _ hMe

lemma positiveAnnulus_adjoint_le_max {I:Type*}[Fintype I]{K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (r:I→ℝ)(i:I){h:Plane→ℝ}(hm:Measurable h)(x:Plane):
    (∫⁻p,ENNReal.ofReal (h (x+annulusShift (r i) p)) ∂annularAbsMeasure K)≤ angularDirectionalMax K r h x:=by
  letI:=angularAbsMeasure_finite hmK hK
  unfold annularAbsMeasure angularDirectionalMax
  have hMe:Measurable (fun p:Circle×ℝ=>ENNReal.ofReal (h (x+annulusShift (r i) p))):=hm.ennreal_ofReal.comp (measurable_const.add (annulusShift_measurable (r i)))
  rw [lintegral_prod _ hMe.aemeasurable]
  exact lintegral_mono fun z=>Finset.le_sup (f:=fun j=>directionalPositiveAvg (r j) h z x) (Finset.mem_univ i)

def actualAnnulusAt (K:Circle→ℂ)(R:ℝ)(f:Plane→ℂ):Plane→ℂ:=
  shiftConvolution annulusParamMeasure (annulusWeight K) (annulusShift R) f
lemma actualAnnulusAt_measurable {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (R:ℝ){f:Plane→ℂ}(hmf:Measurable f):Measurable (actualAnnulusAt K R f):=by
  unfold actualAnnulusAt shiftConvolution
  let F:Plane×(Circle×ℝ)→ℂ:=fun p=>annulusWeight K p.2*f (p.1-annulusShift R p.2)
  have hF:Measurable F:=((annulusWeight_measurable hmK).comp measurable_snd).mul
    (hmf.comp (measurable_fst.sub ((annulusShift_measurable R).comp measurable_snd)))
  exact hF.stronglyMeasurable.integral_prod_right'.measurable

lemma actualAnnulusAt_square_majorize {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (R:ℝ){f:Plane→ℂ}(hmf:Measurable f)(x:Plane):
    ENNReal.ofReal (‖actualAnnulusAt K R f x‖^2)≤ angularMass K*
      positiveAnnulus K R (fun y=>ENNReal.ofReal (‖f y‖^2)) x:=by
  let ν:=annularAbsMeasure K
  letI : IsFiniteMeasure (annularAbsMeasure K):=annularAbsMeasure_finite hmK hK
  letI : SigmaFinite (annularAbsMeasure K):=IsFiniteMeasure.toSigmaFinite _
  let F:Circle×ℝ→ℝ≥0∞:=fun p=>ENNReal.ofReal ‖f (x-annulusShift R p)‖
  have hmF:Measurable F:=(hmf.comp (measurable_const.sub (annulusShift_measurable R))).norm.ennreal_ofReal
  have hN:ENNReal.ofReal ‖actualAnnulusAt K R f x‖≤∫⁻p,F p ∂ν:=by
    unfold actualAnnulusAt shiftConvolution
    rw [ofReal_norm,annularAbsMeasure_lintegral hmK hK hmF]
    refine (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono_ae ?_)
    have hp:∀ᵐp:Circle×ℝ ∂annulusParamMeasure,p.2∈Ioc (1:ℝ) 2:=by
      unfold annulusParamMeasure
      exact (Measure.ae_prod_iff_ae_ae (measurable_snd measurableSet_Ioc)).2 (Eventually.of_forall fun _=>ae_restrict_mem measurableSet_Ioc)
    filter_upwards [hp] with p hp'
    rw [←ofReal_norm,norm_mul,ENNReal.ofReal_mul (norm_nonneg _)]
    apply mul_le_mul_left
    unfold annulusWeight
    rw [norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by linarith [hp'.1])]
    exact ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right (norm_nonneg _) (inv_le_one_of_one_le₀ hp'.1.le))
  have h2:=ENNReal.rpow_le_rpow hN (show 0≤(2:ℝ) by norm_num)
  rw [ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num:0≤(2:ℝ)),Real.rpow_two] at h2
  have h3:=lintegral_power_le_mass ν F hmF (p:=2) (by norm_num)
  refine (h2.trans h3).trans_eq ?_
  rw [show ν univ=angularMass K from annularAbsMeasure_mass hmK hK,show (2:ℝ)-1=1 by norm_num,ENNReal.rpow_one]
  simp_rw [F,ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num:0≤(2:ℝ)),Real.rpow_two]
  rfl
end
end R324

end

/-! ## R324.ActualPositiveDualLp -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Real Metric
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 3100000

lemma real_conjExponent_id {r:ℝ}(hr:1<r):1/r+1/(r/(r-1))=1:=by field_simp [show r≠0 by linarith,show r-1≠0 by linarith] <;> ring
lemma ennreal_power_dual_absorb {L D:ℝ≥0∞}{r:ℝ}(hr:1<r)(hL:L≠⊤)
    (h:L≤ D*L^(1/(r/(r-1)))):L≤ D^r:=by
  by_cases h0:L=0
  · simp [h0]
  let s:=r/(r-1)
  have hs:0<s:=div_pos (by linarith) (by linarith)
  have hl:0<L^(1/s):=ENNReal.rpow_pos (pos_iff_ne_zero.mpr h0) hL
  have hlt:L^(1/s)≠⊤:=ENNReal.rpow_ne_top_of_nonneg (by positivity) hL
  have he:L^(1/r)*L^(1/s)=L:=by
    rw [←ENNReal.rpow_add _ _ h0 hL,show 1/r+1/s=1 from real_conjExponent_id hr,ENNReal.rpow_one]
  have h':L^(1/r)*L^(1/s)≤ D*L^(1/s):=he.le.trans h
  have h1:L^(1/r)≤ D:=(ENNReal.mul_le_mul_iff_left hl.ne' hlt).1 h'
  have h2:=ENNReal.rpow_le_rpow h1 (by linarith:0≤ r)
  rwa [←ENNReal.rpow_mul,one_div_mul_cancel (by linarith:r≠0),ENNReal.rpow_one] at h2

/-- Actual positive L^r duality with bounded integrable real test functions.
Only boundedness of F is needed; no L^r integrability is postulated. -/
theorem actual_positive_dual_moment {F:Plane→ℝ≥0∞}(hmF:Measurable F){B:ℝ≥0∞}
    (hB:B≠⊤)(hFb:∀x,F x≤ B){r:ℝ}(hr:1<r)(D:ℝ≥0∞)
    (hTest:∀(h:Plane→ℝ),Measurable h→Integrable h volume→(∀x,0≤ h x)→(∃M:ℝ,∀x,h x≤ M)→
      (∫⁻x,F x*ENNReal.ofReal (h x))≤ D*(∫⁻x,ENNReal.ofReal ((h x)^(r/(r-1))))^(1/(r/(r-1)))):
    (∫⁻x,(F x)^r)≤ D^r:=by
  let s:=r/(r-1)
  have hs:0<s:=div_pos (by linarith) (by linarith)
  let U:=fun n:ℕ=>Metric.ball (0:Plane) (n+1:ℝ)
  let f:=fun x=>(F x).toReal
  have hf:Measurable f:=hmF.ennreal_toReal
  have hf0:∀x,0≤ f x:=fun _=>ENNReal.toReal_nonneg
  have hfB:∀x,f x≤ B.toReal:=fun x=>ENNReal.toReal_mono hB (hFb x)
  have hFin:∀x,F x≠⊤:=fun x=>ne_top_of_le_ne_top hB (hFb x)
  have hAux:∀n,(∫⁻x in U n,(F x)^r)≤ D^r:=by
    intro n
    let h:Plane→ℝ:=(U n).indicator (fun x=>f x^(r-1))
    have hm:Measurable h:=(hf.pow_const (r-1)).indicator measurableSet_ball
    have hn:∀x,0≤ h x:=fun x=>by
      by_cases hx:x∈U n
      · rw [show h x=f x^(r-1) from indicator_of_mem hx _];positivity
      · rw [show h x=0 from indicator_of_notMem hx _]
    have hM:∀x,h x≤ B.toReal^(r-1):=by
      intro x
      by_cases hx:x∈U n
      · rw [show h x=f x^(r-1) from indicator_of_mem hx _];exact Real.rpow_le_rpow (hf0 x) (hfB x) (by linarith)
      · rw [show h x=0 from indicator_of_notMem hx _];positivity
    have hi:Integrable h volume:=by
      apply (integrable_indicator_iff measurableSet_ball).2
      letI : IsFiniteMeasure (volume.restrict (U n)):=⟨by rw [Measure.restrict_apply_univ];exact measure_ball_lt_top⟩
      apply (integrable_const (B.toReal^(r-1))).mono' (hf.pow_const (r-1)).aestronglyMeasurable
      exact Eventually.of_forall fun x=>by
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (hf0 x) _)]
        exact Real.rpow_le_rpow (hf0 x) (hfB x) (by linarith)
    let L:=∫⁻x in U n,(F x)^r
    have hL:L≠⊤:=by
      apply ne_top_of_le_ne_top (b:=B^r*volume (U n))
      · exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by linarith) hB) measure_ball_lt_top.ne
      · unfold L
        refine (lintegral_mono (fun x=>ENNReal.rpow_le_rpow (hFb x) (by linarith:0≤ r))).trans_eq ?_
        rw [lintegral_const,Measure.restrict_apply_univ]
    have hE1:(∫⁻x,F x*ENNReal.ofReal (h x))=L:=by
      have he:∀x,F x*ENNReal.ofReal (h x)=(U n).indicator (fun x=>(F x)^r) x:=by
        intro x
        by_cases hx:x∈U n
        · rw [show h x=f x^(r-1) from indicator_of_mem hx _,indicator_of_mem hx,
            ←ENNReal.ofReal_rpow_of_nonneg (hf0 x) (by linarith),show ENNReal.ofReal (f x)=F x from ENNReal.ofReal_toReal (hFin x)]
          have heq:(F x)*(F x)^(r-1)=(F x)^r:=by
            calc
              _=(F x)^(1:ℝ)*(F x)^(r-1):=by rw [ENNReal.rpow_one]
              _=(F x)^(1+(r-1)):=(ENNReal.rpow_add_of_nonneg 1 (r-1) (by norm_num) (by linarith)).symm
              _=_:=by congr 1;ring
          simpa using heq
        · rw [show h x=0 from indicator_of_notMem hx _,indicator_of_notMem hx,ENNReal.ofReal_zero,mul_zero]
      simp_rw [he]
      exact lintegral_indicator measurableSet_ball _
    have hE2:(∫⁻x,ENNReal.ofReal ((h x)^s))=L:=by
      have he:∀x,ENNReal.ofReal ((h x)^s)=(U n).indicator (fun x=>(F x)^r) x:=by
        intro x
        by_cases hx:x∈U n
        · rw [show h x=f x^(r-1) from indicator_of_mem hx _,indicator_of_mem hx,←Real.rpow_mul (hf0 x),
            show (r-1)*s=r by unfold s;field_simp [show r-1≠0 by linarith],
            ←ENNReal.ofReal_rpow_of_nonneg (hf0 x) (by linarith),show ENNReal.ofReal (f x)=F x from ENNReal.ofReal_toReal (hFin x)]
        · rw [show h x=0 from indicator_of_notMem hx _,indicator_of_notMem hx,Real.zero_rpow hs.ne',ENNReal.ofReal_zero]
      simp_rw [he]
      exact lintegral_indicator measurableSet_ball _
    have hP:=hTest h hm hi hn ⟨_,hM⟩
    rw [hE1,show (r/(r-1))=s from rfl,hE2] at hP
    exact ennreal_power_dual_absorb hr hL hP
  have hMo:Monotone U:=fun i j hij=>Metric.ball_subset_ball (by exact_mod_cast Nat.succ_le_succ hij)
  let V:=fun n:ℕ=>(U n).indicator (fun x=>(F x)^r)
  have hmV:∀n,Measurable (V n):=fun n=>(hmF.pow_const r).indicator measurableSet_ball
  have hMv:Monotone V:=by
    intro i j hij x
    by_cases hx:x∈U i
    · have hxj:=hMo hij hx
      simp only [V,indicator_of_mem hx,indicator_of_mem hxj];exact le_rfl
    · simp only [V,indicator_of_notMem hx];exact bot_le
  have he:∀x,(F x)^r=⨆n,V n x:=by
    intro x
    apply le_antisymm
    · obtain ⟨n,hn⟩:=exists_nat_gt (dist x (0:Plane))
      have hx:x∈U n:=by change dist x (0:Plane)<(n:ℝ)+1;linarith
      exact (show (F x)^r=V n x by unfold V;rw [indicator_of_mem hx]).le.trans (le_iSup (fun k=>V k x) n)
    · apply iSup_le
      intro n
      by_cases hx:x∈U n <;> simp [V,hx]
  simp_rw [he]
  rw [lintegral_iSup hmV hMv]
  apply iSup_le
  intro n
  unfold V
  rw [lintegral_indicator measurableSet_ball]
  exact hAux n
end
end R324

end

/-! ## R324.ActualAnnulusVectorAboveTwo -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Real Finset
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 3500000
variable {I:Type*}[Fintype I]
def vectorSq (f:I→Plane→ℂ)(x:Plane):ℝ≥0∞:=∑i,ENNReal.ofReal (‖f i x‖^2)
lemma vectorSq_measurable {f:I→Plane→ℂ}(hf:∀i,Measurable (f i)):Measurable (vectorSq f):=
  Finset.measurable_sum _ (fun i _=>((hf i).norm.pow_const 2).ennreal_ofReal)
lemma actual_vector_positive_payment {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (r:I→ℝ)(f:I→Plane→ℂ)(hf:∀i,Measurable (f i)){h:Plane→ℝ}(hm:Measurable h):
    (∫⁻x,vectorSq (fun i=>actualAnnulusAt K (r i) (f i)) x*ENNReal.ofReal (h x))≤
      angularMass K*(∫⁻x,vectorSq f x*angularDirectionalMax K r h x):=by
  let W:=angularMass K
  let t:=fun i=>actualAnnulusAt K (r i) (f i)
  let G:=fun i x=>ENNReal.ofReal (‖f i x‖^2)
  let A:=angularDirectionalMax K r h
  let H:=fun x=>ENNReal.ofReal (h x)
  have hmG:∀i,Measurable (G i):=fun i=>((hf i).norm.pow_const 2).ennreal_ofReal
  have hmt:∀i,Measurable (t i):=fun i=>actualAnnulusAt_measurable hmK hK _ (hf i)
  have hmA:Measurable A:=angularDirectionalMax_measurable hmK hK r hm
  have hmH:Measurable H:=hm.ennreal_ofReal
  have hPay:∀i,(∫⁻x,ENNReal.ofReal (‖t i x‖^2)*H x)≤ W*(∫⁻x,G i x*A x):=by
    intro i
    have hPt:∀x,ENNReal.ofReal (‖t i x‖^2)*H x≤ W*(positiveAnnulus K (r i) (G i) x*H x):=fun x=>
      (mul_le_mul_left (actualAnnulusAt_square_majorize hmK hK (r i) (hf i) x) _).trans_eq (by ring)
    refine (lintegral_mono hPt).trans ?_
    rw [lintegral_const_mul _ (f:=fun x=>positiveAnnulus K (r i) (G i) x*H x) ((positiveAnnulus_measurable hmK hK (r i) (hmG i)).mul hmH)]
    unfold H
    rw [actual_positiveAnnulus_pair hmK hK (r i) (hmG i) hm]
    exact mul_le_mul_right (lintegral_mono fun x=>mul_le_mul_right (positiveAnnulus_adjoint_le_max hmK hK r i hm x) _) _
  change (∫⁻x,vectorSq t x*H x)≤ W*(∫⁻x,vectorSq f x*A x)
  unfold vectorSq
  simp_rw [Finset.sum_mul]
  rw [lintegral_finsetSum (f:=fun i x=>ENNReal.ofReal (‖t i x‖^2)*H x) _ (fun i _=>(((hmt i).norm.pow_const 2).ennreal_ofReal.mul hmH)),
    lintegral_finsetSum (f:=fun i x=>G i x*A x) _ (fun i _=>(hmG i).mul hmA)]
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _=>hPay i

def vectorAnnularHighC (K:Circle→ℂ)(r:ℝ):ℝ≥0∞:=
  (angularMass K)^2*6*(realCenteredStrongC (r/(r-1)))^(1/(r/(r-1)))

/-- Genuine finite vector ℓ² annular convolution for all p>2, uniform
in the radii and cardinality. Proof: positive directional test adjoint,
true one-dimensional centered strong type and Hölder duality. -/
theorem actual_annular_vector_above_two {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (r:I→ℝ)(hr:∀i,0<r i)(f:I→Plane→ℂ)(hf:∀i,Measurable (f i)){M q:ℝ}
    (hM:∀i x,‖f i x‖≤ M)(hM0:0≤ M)(hq:1<q):
    (∫⁻x,(vectorSq (fun i=>actualAnnulusAt K (r i) (f i)) x)^q)≤
      (vectorAnnularHighC K q)^q*(∫⁻x,(vectorSq f x)^q):=by
  let W:=angularMass K
  let s:=q/(q-1)
  let C:=vectorAnnularHighC K q
  let T:=fun i=>actualAnnulusAt K (r i) (f i)
  let F:=vectorSq T
  let G:=vectorSq f
  let D:=C*(∫⁻x,(G x)^q)^(1/q)
  have hs:1<s:=(lt_div_iff₀ (by linarith:0<q-1)).2 (by linarith)
  have hmt:∀i,Measurable (T i):=fun i=>actualAnnulusAt_measurable hmK hK _ (hf i)
  have hmF:Measurable F:=vectorSq_measurable hmt
  have hmG:Measurable G:=vectorSq_measurable hf
  let B:ℝ≥0∞:=(Fintype.card I:ℝ≥0∞)*W^2*ENNReal.ofReal (M^2)
  have hW:W≠⊤:=angularMass_ne_top hK
  have hB:B≠⊤:=ENNReal.mul_ne_top (ENNReal.mul_ne_top (by norm_num) (ENNReal.pow_ne_top hW)) ENNReal.ofReal_ne_top
  have hFb:∀x,F x≤ B:=by
    intro x
    have hi:∀i,ENNReal.ofReal (‖T i x‖^2)≤ W^2*ENNReal.ofReal (M^2):=by
      intro i
      refine (actualAnnulusAt_square_majorize hmK hK (r i) (hf i) x).trans ?_
      unfold positiveAnnulus
      have hPt:∀p:Circle×ℝ,ENNReal.ofReal (‖f i (x-annulusShift (r i) p)‖^2)≤ ENNReal.ofReal (M^2):=
        fun p=>ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) (hM i _) _)
      refine (mul_le_mul_right (lintegral_mono hPt) W).trans_eq ?_
      rw [lintegral_const,annularAbsMeasure_mass hmK hK]
      ring
    unfold F vectorSq
    refine (Finset.sum_le_sum (fun i _=>hi i)).trans_eq ?_
    unfold B
    simp [nsmul_eq_mul,mul_assoc]
  have hTest:∀(h:Plane→ℝ),Measurable h→Integrable h volume→(∀x,0≤ h x)→(∃M:ℝ,∀x,h x≤ M)→
      (∫⁻x,F x*ENNReal.ofReal (h x))≤ D*(∫⁻x,ENNReal.ofReal ((h x)^s))^(1/s):=by
    intro h hm hi hn hBound
    obtain ⟨H,hH⟩:=hBound
    let A:=angularDirectionalMax K r h
    have hmA:Measurable A:=angularDirectionalMax_measurable hmK hK r hm
    have hPay:=actual_vector_positive_payment hmK hK r f hf hm
    refine hPay.trans ?_
    have hh:=ENNReal.lintegral_mul_le_Lp_mul_Lq volume (Real.HolderConjugate.conjExponent hq) hmG.aemeasurable hmA.aemeasurable
    have hA:=actual_angular_directional_max_Lp hmK hK r hr hm hi hn hH hs
    have hA':(∫⁻x,(A x)^s)^(1/s)≤(W^s*6^s*realCenteredStrongC s*(∫⁻x,ENNReal.ofReal ((h x)^s)))^(1/s):=
      ENNReal.rpow_le_rpow hA (by positivity)
    refine (mul_le_mul_right (hh.trans (mul_le_mul_right hA' _)) W).trans_eq ?_
    have hs0:0<s:=by linarith
    simp_rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity:0≤1/s),←ENNReal.rpow_mul,
      show s*(1/s)=1 by field_simp,ENNReal.rpow_one]
    unfold D C vectorAnnularHighC W
    ring
  have hP:=actual_positive_dual_moment hmF hB hFb hq D hTest
  refine hP.trans_eq ?_
  unfold D
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by linarith),←ENNReal.rpow_mul,one_div_mul_cancel (by linarith:q≠0),ENNReal.rpow_one]
end
end R324

end

/-! ## R324.ActualPositiveAnnulusPairGeneral -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Real Finset
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 2400000
lemma actual_positiveAnnulus_pair_ennreal {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (R:ℝ){F:Plane→ℝ≥0∞}(hF:Measurable F){h:Plane→ℝ≥0∞}(hm:Measurable h):
    (∫⁻x,positiveAnnulus K R F x*h x)=
      ∫⁻x,F x*(∫⁻p,h (x+annulusShift R p) ∂annularAbsMeasure K):=by
  let ν:=annularAbsMeasure K
  letI:IsFiniteMeasure ν:=annularAbsMeasure_finite hmK hK
  letI : SigmaFinite ν:=IsFiniteMeasure.toSigmaFinite _
  let A:Plane×(Circle×ℝ)→ℝ≥0∞:=fun p=>F (p.1-annulusShift R p.2)*h p.1
  let B:Plane×(Circle×ℝ)→ℝ≥0∞:=fun p=>F p.1*h (p.1+annulusShift R p.2)
  have hmA:Measurable A:=(hF.comp (measurable_fst.sub ((annulusShift_measurable R).comp measurable_snd))).mul
    (hm.comp measurable_fst)
  have hmB:Measurable B:=(hF.comp measurable_fst).mul
    (hm.comp (measurable_fst.add ((annulusShift_measurable R).comp measurable_snd)))
  calc
    _=∫⁻p,A p ∂volume.prod ν:=by
      rw [lintegral_prod _ hmA.aemeasurable]
      apply lintegral_congr
      intro x
      unfold positiveAnnulus A
      have hMe:Measurable (fun p=>F (x-annulusShift R p)):=hF.comp (measurable_const.sub (annulusShift_measurable R))
      change (∫⁻p,F (x-annulusShift R p) ∂ν)*h x=∫⁻p,F (x-annulusShift R p)*h x ∂ν
      exact (lintegral_mul_const _ hMe).symm
    _=∫⁻p,B p ∂volume.prod ν:=by
      rw [lintegral_prod_symm _ hmA.aemeasurable,lintegral_prod_symm _ hmB.aemeasurable]
      apply lintegral_congr
      intro p
      have hM:=measurePreserving_add_right (volume:Measure Plane) (annulusShift R p)
      have hMe:Measurable (fun x:Plane=>A (x,p)):=hmA.comp (measurable_id.prodMk measurable_const)
      have hEq:=hM.lintegral_comp hMe
      simp only [A,B,add_sub_cancel_right] at hEq
      exact hEq.symm
    _=_:=by
      rw [lintegral_prod _ hmB.aemeasurable]
      apply lintegral_congr
      intro x
      unfold B
      have hMe:Measurable (fun p=>h (x+annulusShift R p)):=hm.comp (measurable_const.add (annulusShift_measurable R))
      change (∫⁻p,F x*h (x+annulusShift R p) ∂ν)=F x*(∫⁻p,h (x+annulusShift R p) ∂ν)
      exact lintegral_const_mul _ hMe


lemma positiveAnnulus_bound {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (R:ℝ){F:Plane→ℝ≥0∞}{B:ℝ≥0∞}(hB:∀x,F x≤ B)(x:Plane):
    positiveAnnulus K R F x≤ angularMass K*B:=by
  unfold positiveAnnulus
  refine (lintegral_mono (fun p=>hB _)).trans_eq ?_
  rw [lintegral_const,annularAbsMeasure_mass hmK hK,mul_comm]
lemma positiveAnnulus_square_majorize {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (R:ℝ){F:Plane→ℝ≥0∞}(hmF:Measurable F)(x:Plane):
    (positiveAnnulus K R F x)^2≤ angularMass K*positiveAnnulus K R (fun y=>F y^2) x:=by
  unfold positiveAnnulus
  have hm:Measurable (fun p:Circle×ℝ=>F (x-annulusShift R p)):=hmF.comp (measurable_const.sub (annulusShift_measurable R))
  have h:=lintegral_power_le_mass (annularAbsMeasure K) _ hm (p:=2) (by norm_num)
  rw [annularAbsMeasure_mass hmK hK,show (2:ℝ)-1=1 by norm_num,ENNReal.rpow_one] at h
  simpa only [show (2:ℝ)=((2:ℕ):ℝ) by norm_num,ENNReal.rpow_natCast] using h
end
end R324

end

/-! ## R324.ActualPositiveAnnulusVectorAboveTwo -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Real Finset
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 3500000
variable {I:Type*}[Fintype I]
def vectorPosSq (f:I→Plane→ℝ≥0∞)(x:Plane):ℝ≥0∞:=∑i,(f i x)^2
lemma vectorPosSq_measurable {f:I→Plane→ℝ≥0∞}(hf:∀i,Measurable (f i)):Measurable (vectorPosSq f):=
  Finset.measurable_sum _ (fun i _=>(hf i).pow_const (2:ℕ))
lemma actual_vector_positive_full_payment {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (r:I→ℝ)(f:I→Plane→ℝ≥0∞)(hf:∀i,Measurable (f i)){h:Plane→ℝ}(hm:Measurable h):
    (∫⁻x,vectorPosSq (fun i=>positiveAnnulus K (r i) (f i)) x*ENNReal.ofReal (h x))≤
      angularMass K*(∫⁻x,vectorPosSq f x*angularDirectionalMax K r h x):=by
  let W:=angularMass K
  let t:=fun i=>positiveAnnulus K (r i) (f i)
  let G:=fun i x=>(f i x)^2
  let A:=angularDirectionalMax K r h
  let H:=fun x=>ENNReal.ofReal (h x)
  have hmG:∀i,Measurable (G i):=fun i=>(hf i).pow_const (2:ℕ)
  have hmt:∀i,Measurable (t i):=fun i=>positiveAnnulus_measurable hmK hK _ (hf i)
  have hmA:Measurable A:=angularDirectionalMax_measurable hmK hK r hm
  have hmH:Measurable H:=hm.ennreal_ofReal
  have hPay:∀i,(∫⁻x,(t i x)^2*H x)≤ W*(∫⁻x,G i x*A x):=by
    intro i
    have hPt:∀x,(t i x)^2*H x≤ W*(positiveAnnulus K (r i) (G i) x*H x):=fun x=>
      (mul_le_mul_left (positiveAnnulus_square_majorize hmK hK (r i) (hf i) x) _).trans_eq (by ring)
    refine (lintegral_mono hPt).trans ?_
    rw [lintegral_const_mul _ (f:=fun x=>positiveAnnulus K (r i) (G i) x*H x) ((positiveAnnulus_measurable hmK hK (r i) (hmG i)).mul hmH)]
    unfold H
    rw [actual_positiveAnnulus_pair hmK hK (r i) (hmG i) hm]
    exact mul_le_mul_right (lintegral_mono fun x=>mul_le_mul_right (positiveAnnulus_adjoint_le_max hmK hK r i hm x) _) _
  change (∫⁻x,vectorPosSq t x*H x)≤ W*(∫⁻x,vectorPosSq f x*A x)
  unfold vectorPosSq
  simp_rw [Finset.sum_mul]
  rw [lintegral_finsetSum (f:=fun i x=>t i x^2*H x) _ (fun i _=>(((hmt i).pow_const (2:ℕ)).mul hmH)),
    lintegral_finsetSum (f:=fun i x=>G i x*A x) _ (fun i _=>(hmG i).mul hmA)]
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _=>hPay i

/-- Genuine finite vector ℓ² annular convolution for all p>2, uniform
in the radii and cardinality. Proof: positive directional test adjoint,
true one-dimensional centered strong type and Hölder duality. -/
theorem actual_positive_annular_vector_above_two {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (r:I→ℝ)(hr:∀i,0<r i)(f:I→Plane→ℝ≥0∞)(hf:∀i,Measurable (f i)){M:ℝ≥0∞}{q:ℝ}
    (hM:∀i x,f i x≤ M)(hM0:M≠⊤)(hq:1<q):
    (∫⁻x,(vectorPosSq (fun i=>positiveAnnulus K (r i) (f i)) x)^q)≤
      (vectorAnnularHighC K q)^q*(∫⁻x,(vectorPosSq f x)^q):=by
  let W:=angularMass K
  let s:=q/(q-1)
  let C:=vectorAnnularHighC K q
  let T:=fun i=>positiveAnnulus K (r i) (f i)
  let F:=vectorPosSq T
  let G:=vectorPosSq f
  let D:=C*(∫⁻x,(G x)^q)^(1/q)
  have hs:1<s:=(lt_div_iff₀ (by linarith:0<q-1)).2 (by linarith)
  have hmt:∀i,Measurable (T i):=fun i=>positiveAnnulus_measurable hmK hK _ (hf i)
  have hmF:Measurable F:=vectorPosSq_measurable hmt
  have hmG:Measurable G:=vectorPosSq_measurable hf
  let B:ℝ≥0∞:=(Fintype.card I:ℝ≥0∞)*W^2*M^2
  have hW:W≠⊤:=angularMass_ne_top hK
  have hB:B≠⊤:=ENNReal.mul_ne_top (ENNReal.mul_ne_top (by norm_num) (ENNReal.pow_ne_top hW)) (ENNReal.pow_ne_top hM0)
  have hFb:∀x,F x≤ B:=by
    intro x
    have hi:∀i,(T i x)^2≤ W^2*M^2:=by
      intro i
      refine (positiveAnnulus_square_majorize hmK hK (r i) (hf i) x).trans ?_
      exact (mul_le_mul_right (positiveAnnulus_bound hmK hK (r i) (fun y=>pow_le_pow_left' (hM i y) 2) x) W).trans_eq (by ring)
    unfold F vectorPosSq
    refine (Finset.sum_le_sum (fun i _=>hi i)).trans_eq ?_
    unfold B
    simp [nsmul_eq_mul,mul_assoc]
  have hTest:∀(h:Plane→ℝ),Measurable h→Integrable h volume→(∀x,0≤ h x)→(∃M:ℝ,∀x,h x≤ M)→
      (∫⁻x,F x*ENNReal.ofReal (h x))≤ D*(∫⁻x,ENNReal.ofReal ((h x)^s))^(1/s):=by
    intro h hm hi hn hBound
    obtain ⟨H,hH⟩:=hBound
    let A:=angularDirectionalMax K r h
    have hmA:Measurable A:=angularDirectionalMax_measurable hmK hK r hm
    have hPay:=actual_vector_positive_full_payment hmK hK r f hf hm
    refine hPay.trans ?_
    have hh:=ENNReal.lintegral_mul_le_Lp_mul_Lq volume (Real.HolderConjugate.conjExponent hq) hmG.aemeasurable hmA.aemeasurable
    have hA:=actual_angular_directional_max_Lp hmK hK r hr hm hi hn hH hs
    have hA':(∫⁻x,(A x)^s)^(1/s)≤(W^s*6^s*realCenteredStrongC s*(∫⁻x,ENNReal.ofReal ((h x)^s)))^(1/s):=
      ENNReal.rpow_le_rpow hA (by positivity)
    refine (mul_le_mul_right (hh.trans (mul_le_mul_right hA' _)) W).trans_eq ?_
    have hs0:0<s:=by linarith
    simp_rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity:0≤1/s),←ENNReal.rpow_mul,
      show s*(1/s)=1 by field_simp,ENNReal.rpow_one]
    unfold D C vectorAnnularHighC W
    ring
  have hP:=actual_positive_dual_moment hmF hB hFb hq D hTest
  refine hP.trans_eq ?_
  unfold D
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by linarith),←ENNReal.rpow_mul,one_div_mul_cancel (by linarith:q≠0),ENNReal.rpow_one]
end
end R324

end

/-! ## R324.ActualPositiveVectorDual -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Real Finset Metric
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 3600000
variable {I:Type*}[Fintype I]

lemma vectorPosSq_le_bound {f:I→Plane→ℝ≥0∞}{B:ℝ≥0∞}(hB:∀i x,f i x≤ B)(x:Plane):
    vectorPosSq f x≤(Fintype.card I:ℝ≥0∞)*B^2:=by
  unfold vectorPosSq
  exact (Finset.sum_le_sum (fun i _=>pow_le_pow_left' (hB i x) 2)).trans_eq (by simp [nsmul_eq_mul])
lemma vectorPosSq_coord_bound (f:I→Plane→ℝ≥0∞)(x:Plane)(i:I):
    f i x≤(vectorPosSq f x)^(1/2:ℝ):=by
  have h:(f i x)^2≤ vectorPosSq f x:=Finset.single_le_sum (f:=fun j=>(f j x)^2) (fun _ _=>bot_le) (Finset.mem_univ i)
  have hh:=ENNReal.rpow_le_rpow h (by norm_num:0≤(1/2:ℝ))
  rw [←ENNReal.rpow_natCast,←ENNReal.rpow_mul,show (2:ℕ)*(1/2:ℝ)=1 by norm_num,ENNReal.rpow_one] at hh
  exact hh
lemma vectorPosSq_zero {f:I→Plane→ℝ≥0∞}{x:Plane}(h:vectorPosSq f x=0)(i:I):f i x=0:=by
  have hh:=vectorPosSq_coord_bound f x i
  rw [h,ENNReal.zero_rpow_of_pos (by norm_num:0<(1/2:ℝ))] at hh
  exact le_antisymm hh bot_le
lemma ennreal_rpow_add_nonzero {a:ℝ≥0∞}(ha:a≠0)(ht:a≠⊤)(u v:ℝ):
    a^u*a^v=a^(u+v):=(ENNReal.rpow_add _ _ ha ht).symm

/-- Positive finite vector ℓ² duality on the actual Euclidean space,
using explicit bounded measurable norming tests on exhausting balls. -/
theorem actual_positive_vector_dual {f:I→Plane→ℝ≥0∞}(hmf:∀i,Measurable (f i))
    {B:ℝ≥0∞}(hBt:B≠⊤)(hB:∀i x,f i x≤ B){p:ℝ}(hp:1<p)(D:ℝ≥0∞)
    (hTest:∀(g:I→Plane→ℝ≥0∞),(∀i,Measurable (g i))→(∃A:ℝ≥0∞,A≠⊤∧∀i x,g i x≤ A)→
      (∫⁻x,∑i,f i x*g i x)≤ D*(∫⁻x,(vectorPosSq g x)^(p/(p-1)/2))^(1/(p/(p-1)))):
    (∫⁻x,(vectorPosSq f x)^(p/2))≤ D^p:=by
  let s:=p/(p-1)
  have hs:1<s:=(lt_div_iff₀ (by linarith:0<p-1)).2 (by linarith)
  let S:=vectorPosSq f
  let E:ℝ≥0∞:=(Fintype.card I:ℝ≥0∞)*B^2
  have hEt:E≠⊤:=ENNReal.mul_ne_top (by norm_num) (ENNReal.pow_ne_top hBt)
  have hSE:∀x,S x≤ E:=vectorPosSq_le_bound hB
  have hmS:Measurable S:=vectorPosSq_measurable hmf
  have hSt:∀x,S x≠⊤:=fun x=>ne_top_of_le_ne_top hEt (hSE x)
  let U:=fun n:ℕ=>Metric.ball (0:Plane) (n+1:ℝ)
  have hAux:∀n,(∫⁻x in U n,(S x)^(p/2))≤ D^p:=by
    intro n
    let g:I→Plane→ℝ≥0∞:=fun i x=>if x∈U n∧S x≠0 then f i x*(S x)^(p/2-1) else 0
    have hmG:∀i,Measurable (g i):=fun i=>
      Measurable.ite (MeasurableSet.inter measurableSet_ball (hmS (measurableSet_singleton (0:ℝ≥0∞)) |>.compl))
        ((hmf i).mul (hmS.pow_const (p/2-1))) measurable_const
    have hGb:∀i x,g i x≤ E^((p-1)/2):=by
      intro i x
      unfold g
      split_ifs with hx
      · refine (mul_le_mul_left (vectorPosSq_coord_bound f x i) _).trans ?_
        rw [ennreal_rpow_add_nonzero hx.2 (hSt x),show 1/2+(p/2-1)=(p-1)/2 by ring]
        exact ENNReal.rpow_le_rpow (hSE x) (by linarith)
      · exact bot_le
    let L:=∫⁻x in U n,(S x)^(p/2)
    have hL:L≠⊤:=by
      apply ne_top_of_le_ne_top (b:=E^(p/2)*volume (U n))
      · exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by positivity) hEt) measure_ball_lt_top.ne
      · unfold L
        exact (lintegral_mono (fun x=>ENNReal.rpow_le_rpow (hSE x) (by positivity:p/2≥0))).trans_eq
          (by rw [lintegral_const,Measure.restrict_apply_univ])
    have hEq1:∀x,(∑i,f i x*g i x)=(U n).indicator (fun x=>(S x)^(p/2)) x:=by
      intro x
      by_cases hx:x∈U n
      · rw [indicator_of_mem hx]
        by_cases hz:S x=0
        · simp [g,hz,ENNReal.zero_rpow_of_pos (show 0<p/2 by linarith)]
        · have he:∀i,f i x*g i x=(f i x)^2*(S x)^(p/2-1):=by
            intro i;unfold g;rw [if_pos ⟨hx,hz⟩];ring
          simp_rw [he]
          rw [←Finset.sum_mul,show (∑i,(f i x)^2)=S x from rfl]
          calc
            _=(S x)^(1:ℝ)*(S x)^(p/2-1):=by rw [ENNReal.rpow_one]
            _=_:=by rw [ennreal_rpow_add_nonzero hz (hSt x)];congr 1;ring
      · simp [g,hx]
    have hEq2:∀x,(vectorPosSq g x)^(s/2)=(U n).indicator (fun x=>(S x)^(p/2)) x:=by
      intro x
      by_cases hx:x∈U n
      · rw [indicator_of_mem hx]
        by_cases hz:S x=0
        · simp [vectorPosSq,g,hz,ENNReal.zero_rpow_of_pos (show 0<p/2 by linarith),
            ENNReal.zero_rpow_of_pos (show 0<s/2 by linarith)]
        · have he:∀i,(g i x)^2=(f i x)^2*(S x)^(p-2):=by
            intro i
            unfold g
            have hP:((S x)^(p/2-1))^2=(S x)^(p-2):=by
              rw [←ENNReal.rpow_natCast,←ENNReal.rpow_mul]
              congr 1
              norm_num
              ring
            rw [if_pos ⟨hx,hz⟩,mul_pow,hP]
          unfold vectorPosSq
          simp_rw [he]
          rw [←Finset.sum_mul,show (∑i,(f i x)^2)=S x from rfl]
          have hPow:S x*(S x)^(p-2)=(S x)^(p-1):=by
            calc
              _=(S x)^(1:ℝ)*(S x)^(p-2):=by rw [ENNReal.rpow_one]
              _=_:=by rw [ennreal_rpow_add_nonzero hz (hSt x)];congr 1;ring
          rw [hPow,←ENNReal.rpow_mul,show (p-1)*(s/2)=p/2 by unfold s;field_simp [show p-1≠0 by linarith] <;> ring]
      · simp [g,hx,vectorPosSq,ENNReal.zero_rpow_of_pos (show 0<s/2 by linarith)]
    have hP:=hTest g hmG ⟨E^((p-1)/2),ENNReal.rpow_ne_top_of_nonneg (by linarith) hEt,hGb⟩
    change (∫⁻x,∑i,f i x*g i x)≤ D*(∫⁻x,(vectorPosSq g x)^(s/2))^(1/s) at hP
    simp_rw [hEq1,hEq2] at hP
    have hMe:MeasurableSet (U n):=measurableSet_ball
    simp_rw [lintegral_indicator hMe] at hP
    change L≤ D*L^(1/s) at hP
    exact ennreal_power_dual_absorb hp hL hP
  have hMo:Monotone U:=fun i j hij=>Metric.ball_subset_ball (by exact_mod_cast Nat.succ_le_succ hij)
  let V:=fun n:ℕ=>(U n).indicator (fun x=>(S x)^(p/2))
  have hmV:∀n,Measurable (V n):=fun n=>(hmS.pow_const (p/2)).indicator measurableSet_ball
  have hMv:Monotone V:=by
    intro i j hij x
    by_cases hx:x∈U i
    · have hxj:=hMo hij hx
      simp only [V,indicator_of_mem hx,indicator_of_mem hxj];exact le_rfl
    · simp only [V,indicator_of_notMem hx];exact bot_le
  have he:∀x,(S x)^(p/2)=⨆n,V n x:=by
    intro x
    apply le_antisymm
    · obtain ⟨n,hn⟩:=exists_nat_gt (dist x (0:Plane))
      have hx:x∈U n:=by change dist x (0:Plane)<(n:ℝ)+1;linarith
      exact (show (S x)^(p/2)=V n x by unfold V;rw [indicator_of_mem hx]).le.trans (le_iSup (fun k=>V k x) n)
    · apply iSup_le
      intro n
      by_cases hx:x∈U n <;> simp [V,hx]
  change (∫⁻x,(S x)^(p/2))≤_
  simp_rw [he,lintegral_iSup hmV hMv]
  apply iSup_le
  intro n
  unfold V
  rw [lintegral_indicator measurableSet_ball]
  exact hAux n
end
end R324

end

/-! ## R324.ActualTwoTailPowerIntegrals -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Real
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 2300000
lemma lintegral_rpow_zero_to {a e:ℝ}(ha:0≤ a)(he:-1<e):
    (∫⁻t in Ioo 0 a,ENNReal.ofReal (t^e))=ENNReal.ofReal (a^(e+1)/(e+1)):=by
  rw [restrict_Ioo_eq_restrict_Ioc]
  have hi:Integrable (fun t:ℝ=>t^e) (volume.restrict (Ioc 0 a)):=(intervalIntegral.intervalIntegrable_rpow' (a:=0) (b:=a) he).1
  have hn:∀ᵐt∂(volume:Measure ℝ).restrict (Ioc 0 a),0≤ t^e:=by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact Real.rpow_nonneg ht.1.le _
  rw [←ofReal_integral_eq_lintegral_ofReal hi hn,←intervalIntegral.integral_of_le ha,integral_rpow (Or.inl he),
    Real.zero_rpow (by linarith:e+1≠0),sub_zero]
lemma lintegral_rpow_to_infty {a e:ℝ}(ha:0<a)(he:e< -1):
    (∫⁻t in Ioi a,ENNReal.ofReal (t^e))=ENNReal.ofReal (a^(e+1)/(-(e+1))):=by
  have hi:=integrableOn_Ioi_rpow_of_lt he ha
  have hn:∀ᵐt∂(volume:Measure ℝ).restrict (Ioi a),0≤ t^e:=by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact Real.rpow_nonneg (ha.trans ht).le _
  rw [←ofReal_integral_eq_lintegral_ofReal hi hn,integral_Ioi_rpow_of_lt he ha]
  congr 1
  rw [div_neg_eq_neg_div,neg_div]

lemma high_tail_point_power {u a p r:ℝ}(hu:0≤ u)(ha:0<a)(hr:0<r)(hp:r<p):
    (∫⁻t in Ioi 0,({t:ℝ|a*t<u}).indicator (fun t=>ENNReal.ofReal (u^r)*ENNReal.ofReal (t^(p-r-1))) t)=
      ENNReal.ofReal (a^(r-p)/(p-r))*ENNReal.ofReal (u^p):=by
  let ν:Measure ℝ:=volume.restrict (Ioi 0)
  have hSet:MeasurableSet {t:ℝ|a*t<u}:=measurableSet_lt (measurable_const.mul measurable_id) measurable_const
  rw [lintegral_indicator hSet]
  have he:{t:ℝ|a*t<u}∩Ioi 0=Ioo 0 (u/a):=by
    ext t
    simp only [mem_inter_iff,mem_setOf_eq,mem_Ioi,mem_Ioo]
    rw [lt_div_iff₀ ha,mul_comm t a,and_comm]
  change (∫⁻t,ENNReal.ofReal (u^r)*ENNReal.ofReal (t^(p-r-1)) ∂ν.restrict {t:ℝ|a*t<u})=_
  have hm:Measurable (fun t:ℝ=>ENNReal.ofReal (t^(p-r-1))):=(measurable_id.pow_const _).ennreal_ofReal
  rw [show ν.restrict {t:ℝ|a*t<u}=volume.restrict (Ioo 0 (u/a)) by unfold ν;rw [Measure.restrict_restrict hSet,he],
    lintegral_const_mul _ hm,
    lintegral_rpow_zero_to (div_nonneg hu ha.le) (by linarith:-1<p-r-1),show p-r-1+1=p-r by ring,
    ←ENNReal.ofReal_mul (Real.rpow_nonneg hu _),←ENNReal.ofReal_mul (div_nonneg (Real.rpow_nonneg ha.le _) (by linarith))]
  congr 1
  by_cases hz:u=0
  · subst u
    rw [Real.zero_rpow hr.ne',zero_mul,Real.zero_rpow (by linarith:p≠0),mul_zero]
  · have hu':0<u:=lt_of_le_of_ne hu (Ne.symm hz)
    rw [Real.div_rpow hu ha.le,show a^(r-p)=(a^(p-r))⁻¹ by rw [←Real.rpow_neg ha.le];congr 1;ring]
    have hMul:u^r*u^(p-r)=u^p:=by rw [←Real.rpow_add hu'];congr 1;ring
    calc
      _=(u^r*u^(p-r))*((a^(p-r))⁻¹/(p-r)):=by ring
      _=_:=by rw [hMul];ring

lemma low_tail_point_power {u a p s:ℝ}(hu:0≤ u)(ha:0<a)(hp:0<p)(hs:p<s):
    (∫⁻t in Ioi 0,({t:ℝ|u≤ a*t}).indicator (fun t=>ENNReal.ofReal (u^s)*ENNReal.ofReal (t^(p-s-1))) t)=
      ENNReal.ofReal (a^(s-p)/(s-p))*ENNReal.ofReal (u^p):=by
  by_cases hz:u=0
  · subst u
    simp [Real.zero_rpow (show s≠0 by linarith),Real.zero_rpow hp.ne']
  have hu':0<u:=lt_of_le_of_ne hu (Ne.symm hz)
  let ν:Measure ℝ:=volume.restrict (Ioi 0)
  have hSet:MeasurableSet {t:ℝ|u≤ a*t}:=measurableSet_le measurable_const (measurable_const.mul measurable_id)
  rw [lintegral_indicator hSet]
  have he:{t:ℝ|u≤ a*t}∩Ioi 0=Ici (u/a):=by
    ext t
    simp only [mem_inter_iff,mem_setOf_eq,mem_Ioi,mem_Ici]
    rw [div_le_iff₀ ha,mul_comm t a]
    exact ⟨fun h=>h.1,fun h=>⟨h,by nlinarith⟩⟩
  change (∫⁻t,ENNReal.ofReal (u^s)*ENNReal.ofReal (t^(p-s-1)) ∂ν.restrict {t:ℝ|u≤ a*t})=_
  have hm:Measurable (fun t:ℝ=>ENNReal.ofReal (t^(p-s-1))):=(measurable_id.pow_const _).ennreal_ofReal
  rw [show ν.restrict {t:ℝ|u≤ a*t}=volume.restrict (Ici (u/a)) by unfold ν;rw [Measure.restrict_restrict hSet,he],
    ←restrict_Ioi_eq_restrict_Ici,lintegral_const_mul _ hm,
    lintegral_rpow_to_infty (div_pos hu' ha) (by linarith:p-s-1< -1),show p-s-1+1=p-s by ring,
    show -(p-s)=s-p by ring,
    ←ENNReal.ofReal_mul (Real.rpow_nonneg hu _),←ENNReal.ofReal_mul (div_nonneg (Real.rpow_nonneg ha.le _) (by linarith))]
  congr 1
  rw [Real.div_rpow hu ha.le,show a^(s-p)=(a^(p-s))⁻¹ by rw [←Real.rpow_neg ha.le];congr 1;ring]
  have hMul:u^s*u^(p-s)=u^p:=by rw [←Real.rpow_add hu'];congr 1;ring
  calc
    _=(u^s*u^(p-s))*((a^(p-s))⁻¹/(s-p)):=by ring
    _=_:=by rw [hMul];ring
end
end R324

end

/-! ## R324.ActualTwoTailInterpolation -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Real
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 3000000
variable {X:Type*}[MeasurableSpace X]{μ:Measure X}[SigmaFinite μ]
/-- Literal two-sided truncated tail interpolation. Both terms are
computed by Tonelli, including the zero-input branch at infinity.
The endpoint constants need not be uniform in auxiliary parameters. -/
theorem actual_strong_from_two_truncated_tails {F G:X→ℝ}(hmF:Measurable F)(hmG:Measurable G)
    (hF:∀x,0≤ F x)(hG:∀x,0≤ G x){r p s a:ℝ}(hr:0<r)(hrp:r<p)(hps:p<s)(hp:1<p)(ha:0<a)
    (Cr Cs:ℝ≥0∞)
    (hTail:∀t,0<t→μ {x|t<G x}≤ Cr*ENNReal.ofReal (t^(-r))*(∫⁻x in {x|a*t<F x},ENNReal.ofReal ((F x)^r) ∂μ)+
      Cs*ENNReal.ofReal (t^(-s))*(∫⁻x in {x|F x≤ a*t},ENNReal.ofReal ((F x)^s) ∂μ)):
    (∫⁻x,ENNReal.ofReal ((G x)^p) ∂μ)≤
      (Cr*ENNReal.ofReal p*ENNReal.ofReal (a^(r-p)/(p-r))+
        Cs*ENNReal.ofReal p*ENNReal.ofReal (a^(s-p)/(s-p)))*(∫⁻x,ENNReal.ofReal ((F x)^p) ∂μ):=by
  let ν:Measure ℝ:=volume.restrict (Ioi 0)
  let A:ℝ×X→ℝ≥0∞:=fun z=>({z:ℝ×X|a*z.1<F z.2}).indicator
    (fun z=>ENNReal.ofReal ((F z.2)^r)*ENNReal.ofReal (z.1^(p-r-1))) z
  let B:ℝ×X→ℝ≥0∞:=fun z=>({z:ℝ×X|F z.2≤ a*z.1}).indicator
    (fun z=>ENNReal.ofReal ((F z.2)^s)*ENNReal.ofReal (z.1^(p-s-1))) z
  have hmA:Measurable A:=(((hmF.comp measurable_snd).pow_const r).ennreal_ofReal.mul
    ((measurable_fst.pow_const (p-r-1)).ennreal_ofReal)).indicator
    (measurableSet_lt (measurable_const.mul measurable_fst) (hmF.comp measurable_snd))
  have hmB:Measurable B:=(((hmF.comp measurable_snd).pow_const s).ennreal_ofReal.mul
    ((measurable_fst.pow_const (p-s-1)).ennreal_ofReal)).indicator
    (measurableSet_le (hmF.comp measurable_snd) (measurable_const.mul measurable_fst))
  have hAi:∀t,(∫⁻x,A (t,x) ∂μ)=(∫⁻x in {x|a*t<F x},ENNReal.ofReal ((F x)^r) ∂μ)*ENNReal.ofReal (t^(p-r-1)):=by
    intro t
    have he:∀x,A (t,x)=({x:X|a*t<F x}).indicator
      (fun x=>ENNReal.ofReal ((F x)^r)*ENNReal.ofReal (t^(p-r-1))) x:=by
      intro x;unfold A;by_cases hx:a*t<F x <;> simp [hx]
    simp_rw [he]
    rw [lintegral_indicator (measurableSet_lt measurable_const hmF),lintegral_mul_const _ (hmF.pow_const r).ennreal_ofReal]
  have hBi:∀t,(∫⁻x,B (t,x) ∂μ)=(∫⁻x in {x|F x≤ a*t},ENNReal.ofReal ((F x)^s) ∂μ)*ENNReal.ofReal (t^(p-s-1)):=by
    intro t
    have he:∀x,B (t,x)=({x:X|F x≤ a*t}).indicator
      (fun x=>ENNReal.ofReal ((F x)^s)*ENNReal.ofReal (t^(p-s-1))) x:=by
      intro x;unfold B;by_cases hx:F x≤ a*t <;> simp [hx]
    simp_rw [he]
    rw [lintegral_indicator (measurableSet_le hmF measurable_const),lintegral_mul_const _ (hmF.pow_const s).ennreal_ofReal]
  rw [R17.power_layercake hmG hG hp]
  change (∫⁻t,μ {x|t<G x}*ENNReal.ofReal (p*t^(p-1)) ∂ν)≤_
  have hP:∀ᵐt∂ν,μ {x|t<G x}*ENNReal.ofReal (p*t^(p-1))≤
      Cr*ENNReal.ofReal p*(∫⁻x,A (t,x) ∂μ)+Cs*ENNReal.ofReal p*(∫⁻x,B (t,x) ∂μ):=by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0:0<t:=ht
    refine (mul_le_mul_left (hTail t ht0) _).trans_eq ?_
    have he:∀e:ℝ,ENNReal.ofReal (t^(-e))*ENNReal.ofReal (p*t^(p-1))=
        ENNReal.ofReal p*ENNReal.ofReal (t^(p-e-1)):=by
      intro e
      rw [←ENNReal.ofReal_mul (Real.rpow_nonneg ht0.le _),←ENNReal.ofReal_mul (by linarith:0≤ p)]
      congr 1
      rw [show t^(-e)*(p*t^(p-1))=p*(t^(-e)*t^(p-1)) by ring,←Real.rpow_add ht0]
      congr 2;ring
    rw [hAi,hBi,add_mul]
    have h1:=he r
    have h2:=he s
    calc
      _=Cr*(ENNReal.ofReal (t^(-r))*ENNReal.ofReal (p*t^(p-1)))*(∫⁻x in {x|a*t<F x},ENNReal.ofReal ((F x)^r) ∂μ)+
        Cs*(ENNReal.ofReal (t^(-s))*ENNReal.ofReal (p*t^(p-1)))*(∫⁻x in {x|F x≤ a*t},ENNReal.ofReal ((F x)^s) ∂μ):=by ring
      _=_:=by rw [h1,h2];ring
  refine (lintegral_mono_ae hP).trans_eq ?_
  rw [lintegral_add_left (f:=fun t=>Cr * ENNReal.ofReal p * ∫⁻x,A (t,x) ∂μ) (measurable_const.mul hmA.lintegral_prod_right') _,
    lintegral_const_mul _ hmA.lintegral_prod_right',lintegral_const_mul _ hmB.lintegral_prod_right']
  have hSwapA:(∫⁻t,∫⁻x,A (t,x) ∂μ ∂ν)=∫⁻x,∫⁻t,A (t,x) ∂ν ∂μ:=lintegral_lintegral_swap hmA.aemeasurable
  have hSwapB:(∫⁻t,∫⁻x,B (t,x) ∂μ ∂ν)=∫⁻x,∫⁻t,B (t,x) ∂ν ∂μ:=lintegral_lintegral_swap hmB.aemeasurable
  rw [hSwapA,hSwapB]
  have hA:∀x,(∫⁻t,A (t,x) ∂ν)=ENNReal.ofReal (a^(r-p)/(p-r))*ENNReal.ofReal ((F x)^p):=by
    intro x
    have he:∀t,A (t,x)=({t:ℝ|a*t<F x}).indicator
      (fun t=>ENNReal.ofReal ((F x)^r)*ENNReal.ofReal (t^(p-r-1))) t:=by
      intro t;unfold A;by_cases hx:a*t<F x <;> simp [hx]
    simp_rw [he]
    exact high_tail_point_power (hF x) ha hr hrp
  have hB:∀x,(∫⁻t,B (t,x) ∂ν)=ENNReal.ofReal (a^(s-p)/(s-p))*ENNReal.ofReal ((F x)^p):=by
    intro x
    have he:∀t,B (t,x)=({t:ℝ|F x≤ a*t}).indicator
      (fun t=>ENNReal.ofReal ((F x)^s)*ENNReal.ofReal (t^(p-s-1))) t:=by
      intro t;unfold B;by_cases hx:F x≤ a*t <;> simp [hx]
    simp_rw [he]
    exact low_tail_point_power (hF x) ha (by linarith) hps
  simp_rw [hA,hB,lintegral_const_mul _ (hmF.pow_const p).ennreal_ofReal]
  ring
end
end R324

end

/-! ## R324.ActualSublinearInterpolation -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Real
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 3300000
variable {X:Type*}[MeasurableSpace X]{μ:Measure X}[SigmaFinite μ]
def BoundedData (μ:Measure X)(f:X→ℂ):Prop:=
  Measurable f ∧ Integrable f μ ∧ ∃M:ℝ,0≤ M∧∀x,‖f x‖≤ M
lemma BoundedData.indicator {f:X→ℂ}(hf:BoundedData μ f){E:Set X}(hE:MeasurableSet E):
    BoundedData μ (E.indicator f):=by
  obtain ⟨hm,hi,M,hM,hB⟩:=hf
  refine ⟨hm.indicator hE,hi.indicator hE,M,hM,fun x=>?_⟩
  by_cases hx:x∈E
  · simpa [Set.indicator_of_mem hx] using hB x
  · simpa [Set.indicator_of_notMem hx] using hM
lemma power_indicator_lintegral {f:X→ℂ}(hm:Measurable f){E:Set X}(hE:MeasurableSet E){r:ℝ}(hr:0<r):
    (∫⁻x,ENNReal.ofReal (‖E.indicator f x‖^r) ∂μ)=∫⁻x in E,ENNReal.ofReal (‖f x‖^r) ∂μ:=by
  rw [←lintegral_indicator hE]
  apply lintegral_congr
  intro x
  by_cases hx:x∈E <;> simp [hx,Real.zero_rpow hr.ne']
lemma actual_power_markov {F:X→ℝ}(hm:Measurable F)(hF:∀x,0≤ F x){t r:ℝ}(ht:0<t)(hr:0<r):
    μ {x|t/4<F x}≤ ENNReal.ofReal (4^r)*ENNReal.ofReal (t^(-r))*(∫⁻x,ENNReal.ofReal ((F x)^r) ∂μ):=by
  have ht4:0<t/4:=by positivity
  let z:=ENNReal.ofReal ((t/4)^r)
  have hz:z≠0:=ne_of_gt (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos ht4 _))
  have hzt:z≠⊤:=ENNReal.ofReal_ne_top
  have hM:=meas_ge_le_lintegral_div (μ:=μ) ((hm.pow_const r).ennreal_ofReal.aemeasurable) hz hzt
  refine (measure_mono (show {x|t/4<F x}⊆{x|z≤ ENNReal.ofReal (F x^r)} from ?_)).trans (hM.trans_eq ?_)
  · intro x hx
    exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow ht4.le (le_of_lt hx) hr.le)
  rw [div_eq_mul_inv,mul_comm]
  congr 1
  unfold z
  rw [←ENNReal.ofReal_inv_of_pos (Real.rpow_pos_of_pos ht4 _),←ENNReal.ofReal_mul (Real.rpow_nonneg (by norm_num) _)]
  congr 1
  rw [Real.div_rpow ht.le (by norm_num:0≤(4:ℝ)),Real.rpow_neg ht.le]
  field_simp [ne_of_gt (Real.rpow_pos_of_pos ht r),ne_of_gt (Real.rpow_pos_of_pos (by norm_num:0<(4:ℝ)) r)]
/-- Actual sublinear interpolation on bounded integrable data. The coarse
    factor 2 allows operators built from finite Euclidean square sums. -/
theorem actual_sublinear_interpolation (T:(X→ℂ)→X→ℝ)
    (hm:∀f,BoundedData μ f→Measurable (T f))(hpos:∀f,BoundedData μ f→∀x,0≤ T f x)
    (hSub:∀f g,BoundedData μ f→BoundedData μ g→∀x,T (f+g) x≤2*(T f x+T g x))
    {r p s a:ℝ}(hr:0<r)(hrp:r<p)(hps:p<s)(hp:1<p)(ha:0<a)
    (Cr Cs:ℝ≥0∞)
    (hR:∀f,BoundedData μ f→(∫⁻x,ENNReal.ofReal ((T f x)^r) ∂μ)≤ Cr*(∫⁻x,ENNReal.ofReal (‖f x‖^r) ∂μ))
    (hS:∀f,BoundedData μ f→(∫⁻x,ENNReal.ofReal ((T f x)^s) ∂μ)≤ Cs*(∫⁻x,ENNReal.ofReal (‖f x‖^s) ∂μ))
    {f:X→ℂ}(hf:BoundedData μ f):
    (∫⁻x,ENNReal.ofReal ((T f x)^p) ∂μ)≤
      (ENNReal.ofReal (4^r)*Cr*ENNReal.ofReal p*ENNReal.ofReal (a^(r-p)/(p-r))+
       ENNReal.ofReal (4^s)*Cs*ENNReal.ofReal p*ENNReal.ofReal (a^(s-p)/(s-p)))*
      (∫⁻x,ENNReal.ofReal (‖f x‖^p) ∂μ):=by
  refine actual_strong_from_two_truncated_tails hf.1.norm (hm _ hf) (fun x=>norm_nonneg _) (hpos _ hf)
     hr hrp hps hp ha _ _ ?_
  intro t ht
  let E: Set X:={x|a*t<‖f x‖}
  have hmE:MeasurableSet E:=measurableSet_lt measurable_const hf.1.norm
  let L:=E.indicator f
  let S:=Eᶜ.indicator f
  have hL:=hf.indicator hmE
  have hS':=hf.indicator hmE.compl
  have he:f=L+S:=by
    funext x
    change f x=E.indicator f x+Eᶜ.indicator f x
    by_cases hx:x∈E <;> simp [hx]
  have hh:{x|t<T f x}⊆{x|t/4<T L x}∪{x|t/4<T S x}:=by
    intro x hx
    by_contra hn
    have h1:¬t/4<T L x:=fun h=>hn (Or.inl h)
    have h2:¬t/4<T S x:=fun h=>hn (Or.inr h)
    have h3:=hSub L S hL hS' x
    rw [←he] at h3
    change t<T f x at hx
    linarith
  refine (measure_mono hh).trans ((measure_union_le _ _).trans ?_)
  have hhL:= (actual_power_markov (hm _ hL) (hpos _ hL) (r:=r) ht hr).trans
    (mul_le_mul_right (hR _ hL) _)
  have hhS:= (actual_power_markov (hm _ hS') (hpos _ hS') (r:=s) ht (by linarith)).trans
    (mul_le_mul_right (hS _ hS') _)
  unfold L at hhL
  unfold S at hhS
  rw [power_indicator_lintegral hf.1 hmE hr] at hhL
  rw [power_indicator_lintegral hf.1 hmE.compl (by linarith:0<s)] at hhS
  have hE':Eᶜ={x|‖f x‖≤ a*t}:=by ext x; simp [E,not_lt]
  rw [hE'] at hhS
  unfold L S
  rw [hE']
  refine (add_le_add hhL hhS).trans_eq ?_
  unfold E
  ring
end
end R324

end

/-! ## R324.ActualComplexDualLp -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Real Complex
open scoped ENNReal NNReal Topology Classical ComplexConjugate BigOperators
noncomputable section
set_option maxHeartbeats 3200000
def complexNormPhase (z:ℂ):ℂ:=if z=0 then 0 else z/(‖z‖:ℂ)
lemma complexNormPhase_measurable:Measurable complexNormPhase:=by
  unfold complexNormPhase
  exact Measurable.ite (measurableSet_singleton 0) measurable_const (measurable_id.div (Complex.continuous_ofReal.measurable.comp continuous_norm.measurable))
lemma complexNormPhase_norm_le (z:ℂ):‖complexNormPhase z‖≤1:=by
  unfold complexNormPhase
  split_ifs with h
  · norm_num
  · rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _),div_self (norm_ne_zero_iff.mpr h)]
lemma complexNormPhase_pair (z:ℂ):z*conj (complexNormPhase z)=(‖z‖:ℂ):=by
  unfold complexNormPhase
  split_ifs with h
  · simp [h]
  · rw [map_div₀,Complex.conj_ofReal,←mul_div_assoc,Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.ofReal_pow]
    have hN:(‖z‖:ℂ)≠0:=by exact_mod_cast norm_ne_zero_iff.mpr h
    field_simp <;> ring
lemma complexNorming_pair (z:ℂ){h:ℝ}(hh:0≤ h):
    z*conj (complexNormPhase z*(h:ℂ))=(‖z‖*h:ℝ):=by
  rw [map_mul,Complex.conj_ofReal,←mul_assoc,complexNormPhase_pair,Complex.ofReal_mul]

theorem actual_complex_scalar_dual {F:Plane→ℂ}(hmF:Measurable F){M:ℝ}(hMF:∀x,‖F x‖≤ M)
    {p:ℝ}(hp:1<p)(D:ℝ≥0∞)
    (hTest:∀g:Plane→ℂ,BoundedData volume g→ENNReal.ofReal ‖∫x,F x*conj (g x)‖≤
      D*(∫⁻x,ENNReal.ofReal (‖g x‖^(p/(p-1))))^(1/(p/(p-1)))):
    (∫⁻x,ENNReal.ofReal (‖F x‖^p))≤ D^p:=by
  have hM:0≤ M:=(norm_nonneg (F 0)).trans (hMF 0)
  have h:=actual_positive_dual_moment (F:=fun x=>ENNReal.ofReal ‖F x‖) hmF.norm.ennreal_ofReal
    (B:=ENNReal.ofReal M) ENNReal.ofReal_ne_top (fun x=>ENNReal.ofReal_le_ofReal (hMF x)) hp D
  simp_rw [←ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by linarith:0≤ p)]
  apply h
  intro u hmu hiu hu hBu
  let s:=p/(p-1)
  have hs:0<s:=div_pos (by linarith) (by linarith)
  obtain ⟨N,hN⟩:=hBu
  have hN0:0≤ N:=(hu 0).trans (hN 0)
  let g:Plane→ℂ:=fun x=>complexNormPhase (F x)*(u x:ℂ)
  have hmg:Measurable g:=(complexNormPhase_measurable.comp hmF).mul (Complex.continuous_ofReal.measurable.comp hmu)
  have hgB:∀x,‖g x‖≤ u x:=by
    intro x
    unfold g
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hu x)]
    exact (mul_le_mul_of_nonneg_right (complexNormPhase_norm_le _) (hu x)).trans_eq (one_mul _)
  have hig:Integrable g:=hiu.mono' hmg.aestronglyMeasurable (Eventually.of_forall hgB)
  have hG:=hTest g ⟨hmg,hig,N,hN0,fun x=>(hgB x).trans (hN x)⟩
  have hEq:∀x,F x*conj (g x)=(‖F x‖*u x:ℝ):=fun x=>complexNorming_pair _ (hu x)
  have hI:Integrable (fun x=>‖F x‖*u x):=by
    apply (hiu.const_mul M).mono' (hmF.norm.mul hmu).aestronglyMeasurable
    exact Eventually.of_forall fun x=>by
      change ‖‖F x‖*u x‖ ≤ M*u x
      rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (hu x))]
      exact mul_le_mul_of_nonneg_right (hMF x) (hu x)
  simp_rw [hEq] at hG
  rw [integral_complex_ofReal,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (integral_nonneg fun x=>mul_nonneg (norm_nonneg _) (hu x)),
    ofReal_integral_eq_lintegral_ofReal hI (Eventually.of_forall fun x=>mul_nonneg (norm_nonneg _) (hu x))] at hG
  simp_rw [ENNReal.ofReal_mul (norm_nonneg _)] at hG
  refine hG.trans (mul_le_mul_right (ENNReal.rpow_le_rpow (lintegral_mono (fun x=>ENNReal.ofReal_le_ofReal
    (Real.rpow_le_rpow (norm_nonneg _) (hgB x) hs.le))) (by positivity:0≤1/s)) _)
end
end R324

end
