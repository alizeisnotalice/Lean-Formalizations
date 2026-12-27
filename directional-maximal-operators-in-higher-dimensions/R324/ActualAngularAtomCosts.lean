module

public import R324.FiniteAveragePower
public import R324.FiniteDisjointPath

/-! ## R324.FiniteAverageMoment -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Finset
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 2200000
variable {N:ℕ}{E:Type*}[NormedAddCommGroup E][NormedSpace ℝ E][CompleteSpace E]
  [MeasurableSpace E][BorelSpace E][SecondCountableTopology E][MeasurableSub₂ E]
variable {X Y:Type*}[MeasurableSpace X][MeasurableSpace Y]

lemma lintegral_prob_power_le (ν:Measure Y)[IsProbabilityMeasure ν]
    (f:Y→ℝ≥0∞)(hf:Measurable f){m:ℝ}(hm:1 ≤ m):
    (∫⁻y,f y ∂ν)^m ≤∫⁻y,f y^m ∂ν:=by
  rcases eq_or_lt_of_le hm with h|h
  · simp [←h]
  have h0:0 < m:=zero_lt_one.trans h
  have hpq:=Real.HolderConjugate.conjExponent h
  have hh:=ENNReal.lintegral_mul_le_Lp_mul_Lq ν hpq hf.aemeasurable
    (g:=fun _=>1) measurable_const.aemeasurable
  simp only [Pi.mul_apply,mul_one,ENNReal.one_rpow,lintegral_const,measure_univ,ENNReal.one_rpow] at hh
  have hR:=ENNReal.rpow_le_rpow hh h0.le
  rwa [←ENNReal.rpow_mul,one_div_mul_cancel h0.ne',ENNReal.rpow_one] at hR

/-- Probability averaging of actual r-variation powers in L^s, when
r*s≥1. Valid even for s<1 because Minkowski is first in ℓ^r, then
Hölder in the probability variable at exponent r*s. -/
theorem finiteVariation_average_moment (μ:Measure X)(ν:Measure Y)[SigmaFinite μ][IsProbabilityMeasure ν]
    (a:Y×X→Time N→E)(ha:∀i,Measurable (fun z=>a z i))
    (hi:∀x i,Integrable (fun y=>a (y,x) i) ν)
    {r s:ℝ}(hr:1≤ r)(hs:0<s)(hrs:1≤ r*s)
    (B:ℝ≥0∞)(hB:∀ᵐy ∂ν,∫⁻x,(finiteVariationPower (a (y,x)) r)^s ∂μ ≤ B):
    (∫⁻x,(finiteVariationPower (fun i=>∫y,a (y,x) i ∂ν) r)^s ∂μ)≤ B:=by
  have hr0:0<r:=zero_lt_one.trans_le hr
  have hme:Measurable (fun z:Y×X=>finiteVariation (a z) r):=finiteVariation_measurable a ha r
  have hme2:Measurable (fun z:Y×X=>(finiteVariationPower (a z) r)^s):=
    (finiteVariationPower_measurable a ha r).pow_const s
  have hp:∀x,(finiteVariationPower (fun i=>∫y,a (y,x) i ∂ν) r)^s
      ≤∫⁻y,(finiteVariationPower (a (y,x)) r)^s ∂ν:=by
    intro x
    have H:=finiteVariation_average_le (μ:=ν) (fun y=>a (y,x)) 
      (fun i=>(ha i).comp (measurable_id.prodMk measurable_const)) (hi x) hr
    have hR:=ENNReal.rpow_le_rpow H (mul_pos hr0 hs).le
    rw [ENNReal.rpow_mul,finiteVariation_of_norm _ hr0] at hR
    refine hR.trans ?_
    have hv:=lintegral_prob_power_le ν (fun y=>finiteVariation (a (y,x)) r)
      (hme.comp (measurable_id.prodMk measurable_const)) hrs
    simpa only [ENNReal.rpow_mul,finiteVariation_of_norm _ hr0] using hv
  calc
    _≤∫⁻x,∫⁻y,(finiteVariationPower (a (y,x)) r)^s ∂ν ∂μ:=lintegral_mono hp
    _=∫⁻y,∫⁻x,(finiteVariationPower (a (y,x)) r)^s ∂μ ∂ν:=by
      rw [lintegral_lintegral_swap]
      exact hme2.comp measurable_swap |>.aemeasurable
    _≤∫⁻y,B ∂ν:=lintegral_mono_ae hB
    _=B:=by simp

lemma finiteJumpCount_perturb (a b:Time N→E){lam:ℝ}(hlam:0≤ lam)
    (h:∀i,‖a i-b i‖≤ lam):
    finiteJumpCount a (4*lam)≤ finiteJumpCount b (2*lam):=by
  unfold finiteJumpCount
  apply Finset.sup_mono
  intro S hS
  have hJ:FiniteJumpFamily a (4*lam) S:=(Finset.mem_filter.mp hS).2
  refine Finset.mem_filter.mpr ⟨mem_allFamilies _,hJ.1,?_⟩
  intro p hp
  have hh:‖a p.2-a p.1‖≤‖a p.2-b p.2‖+‖b p.2-b p.1‖+‖b p.1-a p.1‖:=by
    have he:a p.2-a p.1=(a p.2-b p.2)+(b p.2-b p.1)+(b p.1-a p.1):=by abel
    conv_lhs=>rw [he]
    exact (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
  rw [norm_sub_rev (b p.1) (a p.1)] at hh
  linarith [hJ.2 p hp,h p.1,h p.2]

lemma greedyApprox_integrable (ν:Measure Y)[IsFiniteMeasure ν]
    (a:Y→Time N→E)(ha:∀i,Measurable (fun y=>a y i))(hi:∀i,Integrable (fun y=>a y i) ν)
    {lam:ℝ}(hlam:0≤ lam)(i:Time N):
    Integrable (fun y=>greedyApprox (a y) lam i) ν:=by
  refine ((hi i).norm.add (integrable_const lam)).mono'
    ((greedyApprox_measurable a ha (fun _=>lam) measurable_const i).aestronglyMeasurable) ?_
  filter_upwards with y
  have he:greedyApprox (a y) lam i=a y i-(a y i-greedyApprox (a y) lam i):=by abel
  conv_lhs=>rw [he]
  exact (norm_sub_le _ _).trans (add_le_add_right (greedyApprox_error (a y) hlam i) _)

lemma greedy_average_error (ν:Measure Y)[IsProbabilityMeasure ν]
    (a:Y→Time N→E)(ha:∀i,Measurable (fun y=>a y i))(hi:∀i,Integrable (fun y=>a y i) ν)
    {lam:ℝ}(hlam:0≤ lam)(i:Time N):
    ‖(∫y,a y i ∂ν)-(∫y,greedyApprox (a y) lam i ∂ν)‖≤ lam:=by
  rw [←integral_sub (hi i) (greedyApprox_integrable ν a ha hi hlam i)]
  exact (norm_integral_le_integral_norm _).trans ((integral_mono_of_nonneg
      (Filter.Eventually.of_forall fun _=>norm_nonneg _) (integrable_const lam)
      (Filter.Eventually.of_forall fun y=>greedyApprox_error (a y) hlam i)).trans (by simp))
end
end R324

end

/-! ## R324.ActualFiniteJumpAverage -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Finset
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 2500000
variable {N:ℕ}{E:Type*}[NormedAddCommGroup E][NormedSpace ℝ E][CompleteSpace E]
  [MeasurableSpace E][BorelSpace E][SecondCountableTopology E][MeasurableSub₂ E]
variable {X Y:Type*}[MeasurableSpace X][MeasurableSpace Y]

def geometricJumpFactor (r s:ℝ):ℝ≥0∞:=1+∑'k:ℕ,ENNReal.ofReal (((2:ℝ)^k)^((r-2)*min 1 s))

lemma geometricJumpFactor_ne_top {r s:ℝ}(hs:0<s)(hr2:r<2):geometricJumpFactor r s≠⊤:=by
  let e:ℝ:=(r-2)*min 1 s
  have he:e<0:=mul_neg_of_neg_of_pos (sub_neg.mpr hr2) (lt_min zero_lt_one hs)
  have hq:0<(2:ℝ)^e:=Real.rpow_pos_of_pos (by norm_num) _
  have hq1:(2:ℝ)^e<1:=Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) he
  have hEq:∀k:ℕ,ENNReal.ofReal (((2:ℝ)^k)^e)=(ENNReal.ofReal ((2:ℝ)^e))^k:=by
    intro k
    rw [←Real.rpow_natCast_mul (by norm_num:0≤(2:ℝ)),mul_comm (k:ℝ) e,Real.rpow_mul (by norm_num:0≤(2:ℝ)),
      Real.rpow_natCast,ENNReal.ofReal_pow hq.le]
  unfold geometricJumpFactor
  change 1+∑'k:ℕ,ENNReal.ofReal (((2:ℝ)^k)^e)≠⊤
  simp_rw [hEq,ENNReal.tsum_geometric]
  apply ENNReal.add_ne_top.mpr
  exact ⟨ENNReal.one_ne_top,ENNReal.inv_ne_top.mpr (ne_of_gt (tsub_pos_of_lt (by exact_mod_cast ENNReal.ofReal_lt_ofReal_iff (by norm_num:0<(1:ℝ)) |>.2 hq1)))⟩

lemma positiveMoment_le_iff (μ:Measure X){s:ℝ}(hs:0<s)(f:X→ℝ≥0∞)(B:ℝ≥0∞):
    positiveMoment μ s f≤ B ↔ ∫⁻x,f x^s ∂μ ≤ B^(max 1 s):=by
  unfold positiveMoment
  by_cases h:1≤ s
  · rw [if_pos h,max_eq_right h]
    constructor
    · intro hB
      have hh:=ENNReal.rpow_le_rpow hB hs.le
      rwa [←ENNReal.rpow_mul,one_div_mul_cancel hs.ne',ENNReal.rpow_one] at hh
    · intro hB
      have hh:=ENNReal.rpow_le_rpow hB (one_div_nonneg.mpr hs.le)
      rwa [←ENNReal.rpow_mul,mul_one_div_cancel hs.ne',ENNReal.rpow_one] at hh
  · rw [if_neg h,max_eq_left (le_of_not_ge h),ENNReal.rpow_one]

/-- True uniform jump averaging in a probability family: this is the
finite-path MSZ receiver needed by the random orthogonal frame reduction.
It does not postulate a norm equivalent to the jump quasi-seminorm. -/
theorem actual_normalized_finite_jump_average (μ:Measure X)(ν:Measure Y)[SigmaFinite μ][IsProbabilityMeasure ν]
    (a:Y×X→Time N→E)(ha:∀i,Measurable (fun z=>a z i))
    (hi:∀x i,Integrable (fun y=>a (y,x) i) ν)
    {r s lam J:ℝ}(hr:1≤ r)(hr2:r<2)(hs:0<s)(hrs:1≤ r*s)(hlam:0<lam)(hJ:0<J)
    (hJump:∀ᵐ y ∂ν,∀u,0<u→positiveMoment μ s (fun x=>(finiteJumpCount (a (y,x)) u:ℝ≥0∞))≤
      ENNReal.ofReal ((J/u)^(2*min 1 s))):
    positiveMoment μ s (fun x=>(finiteJumpCount (fun i=>∫y,a (y,x) i ∂ν) (4*lam):ℝ≥0∞))≤
      ENNReal.ofReal ((J/lam)^(2*min 1 s))*geometricJumpFactor r s:=by
  have hr0:0<r:=zero_lt_one.trans_le hr
  let b:Y×X→Time N→E:=fun z=>greedyApprox (a z) lam
  have hb:∀i,Measurable (fun z=>b z i):=fun i=>greedyApprox_measurable a ha (fun _=>lam) measurable_const i
  have hbi:∀x i,Integrable (fun y=>b (y,x) i) ν:=fun x i=>
    greedyApprox_integrable ν (fun y=>a (y,x))
      (fun i=>(ha i).comp (measurable_id.prodMk measurable_const)) (hi x) hlam.le i
  let C:ℝ≥0∞:=ENNReal.ofReal ((2^r*lam^(r-2)*J^2)^(min 1 s))*geometricJumpFactor r s
  have hB:∀ᵐ y ∂ν,positiveMoment μ s (fun x=>finiteVariationPower (b (y,x)) r)≤ C:=by
    filter_upwards [hJump] with y hY
    exact greedy_variation_moment_bound μ (fun x=>a (y,x))
      (fun i=>(ha i).comp (measurable_const.prodMk measurable_id)) hs hr0 hr2 hlam hJ hY
  have hBraw:∀ᵐ y ∂ν,∫⁻x,(finiteVariationPower (b (y,x)) r)^s ∂μ ≤ C^(max 1 s):=
    hB.mono fun y h=> (positiveMoment_le_iff μ hs _ C).1 h
  have hav:=finiteVariation_average_moment μ ν b hb hbi hr hs hrs _ hBraw
  have hVar:= (positiveMoment_le_iff μ hs _ C).2 hav
  let c:ℝ≥0∞:=ENNReal.ofReal ((2*lam)^r)
  let F:X→ℕ:=fun x=>finiteJumpCount (fun i=>∫y,a (y,x) i ∂ν) (4*lam)
  let G:X→ℕ:=fun x=>finiteJumpCount (fun i=>∫y,b (y,x) i ∂ν) (2*lam)
  have hFG:∀x,F x≤ G x:=by
    intro x
    exact finiteJumpCount_perturb _ _ hlam.le (fun i=>greedy_average_error ν (fun y=>a (y,x))
      (fun i=>(ha i).comp (measurable_id.prodMk measurable_const)) (hi x) hlam.le i)
  have hM:∀x,c*(F x:ℝ≥0∞)≤ finiteVariationPower (fun i=>∫y,b (y,x) i ∂ν) r:=by
    intro x
    exact (mul_le_mul_right (by exact_mod_cast hFG x) c).trans
      (finiteJumpCount_variation_power hr0 (by positivity))
  have hMe:Measurable (fun x=>(F x:ℝ≥0∞)):=jumpCount_ennreal_measurable _
    (fun i=>(ha i).stronglyMeasurable.integral_prod_left'.measurable) _
  have hP:positiveMoment μ s (fun x=>c*(F x:ℝ≥0∞))≤ C:=
    (positiveMoment_mono μ hs hM).trans hVar
  rw [positiveMoment_mul_const μ hs c hMe] at hP
  have hC:C=c^(min 1 s)*(ENNReal.ofReal ((J/lam)^(2*min 1 s))*geometricJumpFactor r s):=by
    unfold C c
    rw [←mul_assoc]
    congr 1
    have he:=layer_constant_budget hr0 hs hlam hJ (a:=1) (by norm_num)
    simpa using he.symm
  rw [hC] at hP
  have hc:0<c:=ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos (by positivity) _)
  have hcT:c≠⊤:=ENNReal.ofReal_ne_top
  have hct:0<c^(min 1 s):=ENNReal.rpow_pos hc hcT
  have hctT:c^(min 1 s)≠⊤:=ENNReal.rpow_ne_top_of_nonneg (by positivity) hcT
  exact (ENNReal.mul_le_mul_iff_right (ne_of_gt hct) hctT).1 hP
end
end R324

end

/-! ## R324.ActualJointJumpAverageL2 -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Finset Real
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 2100000
variable {X Y:Type*}[MeasurableSpace X][MeasurableSpace Y]
variable {N:ℕ}
variable {E:Type*}[NormedAddCommGroup E][NormedSpace ℝ E][CompleteSpace E]
  [MeasurableSpace E][BorelSpace E][SecondCountableTopology E][MeasurableSub₂ E]

/-- Probability averaging of genuine L² jump bounds on the JOINT space,
not a fiberwise uniform estimate. This is the receiver Rota needs. -/
theorem actual_joint_jump_average_L2 (μ:Measure X)(ν:Measure Y)[SigmaFinite μ][IsProbabilityMeasure ν]
    (a:Y×X→Time N→E)(ha:∀i,Measurable (fun z=>a z i))
    (hi:∀x i,Integrable (fun y=>a (y,x) i) ν){lam J:ℝ}(hlam:0<lam)(hJ:0<J)
    (hJump:∀u,0<u→(∫⁻z,(finiteJumpCount (a z) u:ℝ≥0∞) ∂ν.prod μ)≤ ENNReal.ofReal ((J/u)^2)):
    ENNReal.ofReal ((4*lam)^2)*(∫⁻x,(finiteJumpCount (fun i=>∫y,a (y,x) i ∂ν) (4*lam):ℝ≥0∞) ∂μ)≤
      ENNReal.ofReal (48*J^2):=by
  let b:Y×X→Time N→E:=fun z=>greedyApprox (a z) lam
  have hb:∀i,Measurable (fun z=>b z i):=fun i=>greedyApprox_measurable a ha (fun _=>lam) measurable_const i
  have hbi:∀x i,Integrable (fun y=>b (y,x) i) ν:=fun x i=>greedyApprox_integrable ν (fun y=>a (y,x))
    (fun i=>(ha i).comp (measurable_id.prodMk measurable_const)) (hi x) hlam.le i
  have hB:(∫⁻z,finiteVariationPower (b z) 1 ∂ν.prod μ)≤ ENNReal.ofReal (6*J^2/lam):=by
    have hJp:∀u,0<u→positiveMoment (ν.prod μ) 1 (fun z=>(finiteJumpCount (a z) u:ℝ≥0∞))≤
      ENNReal.ofReal ((J/u)^((2:ℝ)*min 1 1)):=by
      intro u hu
      simpa [positiveMoment,Real.rpow_two] using hJump u hu
    have hh:=greedy_variation_moment_bound (ν.prod μ) a ha (s:=1) (r:=1) (by norm_num) (by norm_num)
      (by norm_num) hlam hJ hJp
    have hGeo:(∑'k:ℕ,ENNReal.ofReal (((2:ℝ)^k)^(-1:ℝ)))=2:=by
      simp_rw [Real.rpow_neg (by positivity:0≤(2:ℝ)^_),Real.rpow_one,←inv_pow,
        ENNReal.ofReal_pow (by positivity:0≤(2:ℝ)⁻¹),ENNReal.ofReal_inv_of_pos (by norm_num:0<(2:ℝ)),ENNReal.ofReal_ofNat]
      rw [ENNReal.tsum_geometric]
      norm_num
    simp only [positiveMoment,le_refl,if_true,one_div_one,ENNReal.rpow_one,min_self,Real.rpow_one,
      one_mul] at hh
    have hEq:1-2=(-1:ℝ):=by norm_num
    simp_rw [hEq,mul_one] at hh
    rw [hGeo] at hh
    norm_num at hh
    refine hh.trans_eq ?_
    rw [←ENNReal.ofReal_ofNat (n:=3),←ENNReal.ofReal_mul (by positivity),Real.rpow_neg_one]
    congr 1
    ring
  have hAvg:(∫⁻x,finiteVariationPower (fun i=>∫y,b (y,x) i ∂ν) 1 ∂μ)≤
      ∫⁻z,finiteVariationPower (b z) 1 ∂ν.prod μ:=by
    have hp:∀x,finiteVariationPower (fun i=>∫y,b (y,x) i ∂ν) 1≤∫⁻y,finiteVariationPower (b (y,x)) 1 ∂ν:=by
      intro x
      simpa [finiteVariation] using finiteVariation_average_le (μ:=ν) (fun y=>b (y,x))
        (fun i=>(hb i).comp (measurable_id.prodMk measurable_const)) (hbi x) (r:=1) (by norm_num)
    exact (lintegral_mono hp).trans_eq (lintegral_prod_symm _ (finiteVariationPower_measurable b hb 1).aemeasurable).symm
  let F:X→ℕ:=fun x=>finiteJumpCount (fun i=>∫y,a (y,x) i ∂ν) (4*lam)
  have hM:∀x,ENNReal.ofReal (2*lam)*(F x:ℝ≥0∞)≤ finiteVariationPower (fun i=>∫y,b (y,x) i ∂ν) 1:=by
    intro x
    have hFG:F x≤ finiteJumpCount (fun i=>∫y,b (y,x) i ∂ν) (2*lam):=
      finiteJumpCount_perturb _ _ hlam.le (fun i=>greedy_average_error ν (fun y=>a (y,x))
        (fun i=>(ha i).comp (measurable_id.prodMk measurable_const)) (hi x) hlam.le i)
    have hFG':(F x:ℝ≥0∞)≤(finiteJumpCount (fun i=>∫y,b (y,x) i ∂ν) (2*lam):ℝ≥0∞):=by exact_mod_cast hFG
    exact (mul_le_mul_right hFG' _).trans (by
      simpa [Real.rpow_one] using finiteJumpCount_variation_power (a:=fun i=>∫y,b (y,x) i ∂ν) (r:=1) (lam:=2*lam) (by norm_num) (by positivity))
  have hMe:Measurable (fun x=>(F x:ℝ≥0∞)):=jumpCount_ennreal_measurable _
    (fun i=>(ha i).stronglyMeasurable.integral_prod_left'.measurable) _
  have hh:(ENNReal.ofReal (2*lam))*(∫⁻x,(F x:ℝ≥0∞) ∂μ)≤ ENNReal.ofReal (6*J^2/lam):=by
    rw [←lintegral_const_mul _ hMe]
    exact (lintegral_mono hM).trans (hAvg.trans hB)
  change ENNReal.ofReal ((4*lam)^2)*(∫⁻x,(F x:ℝ≥0∞) ∂μ)≤_
  calc
    _=ENNReal.ofReal (8*lam)*(ENNReal.ofReal (2*lam)*(∫⁻x,(F x:ℝ≥0∞) ∂μ)):=by
      rw [←mul_assoc,←ENNReal.ofReal_mul (by positivity)]
      congr 2
      ring
    _≤ ENNReal.ofReal (8*lam)*ENNReal.ofReal (6*J^2/lam):=mul_le_mul_right hh _
    _=_:=by rw [←ENNReal.ofReal_mul (by positivity)];congr 1;field_simp [hlam.ne'] <;> ring
end
end R324

end

/-! ## R324.ActualGaussianPathAveraging -/

@[expose] public section
namespace R324
open MeasureTheory ProbabilityTheory Set Filter Complex Real Finset
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 2000000
variable {n:ℕ}

def rootedHeatPath (s:ℕ→ℝ≥0)(f:Plane→ℝ)(k:ℕ)(p:(Fin (n+1)→Plane)×Plane):ℝ:=
  heatPath s f k (p.2+(∑i:Fin (n+1),p.1 i),p.1)
lemma rootedHeatPath_measurable (s:ℕ→ℝ≥0){f:Plane→ℝ}(hmf:Measurable f)(k:ℕ):
    Measurable (rootedHeatPath (n:=n) s f k):=by
  have hS:Measurable (fun z:Fin (n+1)→Plane=>∑i:Fin (n+1),z i):=Finset.univ.measurable_sum (fun i _=>measurable_pi_apply i)
  exact (heatPath_measurable s hmf k).comp ((measurable_snd.add (hS.comp measurable_fst)).prodMk measurable_fst)
lemma rootedHeatPath_eq (s:ℕ→ℝ≥0)(f:Plane→ℝ){k:ℕ}(hk:k ≤ n+1)(z:Fin (n+1)→Plane)(x:Plane):
    rootedHeatPath s f k (z,x)=heatReal (s k) f (x+suffixShift z k):=by
  unfold rootedHeatPath heatPath
  simp only [min_eq_left hk]
  rw [←prefix_add_suffix z k]
  congr 1
  abel

lemma actual_shifted_path_lintegral (s:ℕ→ℝ≥0)(F:Plane×(Fin (n+1)→Plane)→ℝ≥0∞)(hmF:Measurable F):
    (∫⁻p,F (p.2+(∑i:Fin (n+1),p.1 i),p.1) ∂(gaussianNoise n s).prod volume)=
      ∫⁻p,F p ∂gaussianPathMeasure n s:=by
  let G:(Fin (n+1)→Plane)×Plane→ℝ≥0∞:=fun p=>F (p.2+(∑i:Fin (n+1),p.1 i),p.1)
  have hS:Measurable (fun z:Fin (n+1)→Plane=>∑i:Fin (n+1),z i):=Finset.univ.measurable_sum (fun i _=>measurable_pi_apply i)
  have hmG:Measurable G:=hmF.comp ((measurable_snd.add (hS.comp measurable_fst)).prodMk measurable_fst)
  change (∫⁻p,G p ∂(gaussianNoise n s).prod volume)=_
  unfold gaussianPathMeasure
  rw [lintegral_prod _ hmG.aemeasurable,lintegral_prod_symm _ hmF.aemeasurable]
  apply lintegral_congr
  intro z
  change (∫⁻x:Plane,F (x+(∑i:Fin (n+1),z i),z))=(∫⁻x:Plane,F (x,z))
  exact lintegral_add_right_eq_self (μ:=volume) (fun x:Plane=>F (x,z)) _

lemma actual_terminal_path_energy (s:ℕ→ℝ≥0)(hEnd:s (n+1)=0)(f:Plane→ℝ)(hmf:Measurable f):
    (∫⁻p,ENNReal.ofReal ((heatPath (n:=n) s f (n+1) p)^2) ∂gaussianPathMeasure n s)=∫⁻x,ENNReal.ofReal ((f x)^2):=by
  let F:Plane×(Fin (n+1)→Plane)→ℝ≥0∞:=fun p=>ENNReal.ofReal ((heatPath s f (n+1) p)^2)
  have hmF:Measurable F:=((heatPath_measurable s hmf _).pow_const 2).ennreal_ofReal
  have he:∀p:(Fin (n+1)→Plane)×Plane,F (p.2+(∑i:Fin (n+1),p.1 i),p.1)=ENNReal.ofReal ((f p.2)^2):=by
    intro p
    unfold F
    change ENNReal.ofReal ((rootedHeatPath s f (n+1) p)^2)=_
    rw [rootedHeatPath_eq s f le_rfl p.1 p.2,hEnd,heatReal_zero,suffixShift_full,add_zero]
  change (∫⁻p,F p ∂gaussianPathMeasure n s)=_
  rw [←actual_shifted_path_lintegral s F hmF]
  simp_rw [he]
  have hm:Measurable (fun p:(Fin (n+1)→Plane)×Plane=>ENNReal.ofReal (f p.2^2)):=((hmf.comp measurable_snd).pow_const 2).ennreal_ofReal
  rw [lintegral_prod _ hm.aemeasurable]
  simp

/-- The true heat sample after conditioning on the path root is the
double-time heat convolution. -/
theorem actual_rootedHeatPath_average (s:ℕ→ℝ≥0)(hs:Antitone s)(hEnd:s (n+1)=0)
    {f:Plane→ℝ}(hmf:Measurable f){M:ℝ}(hM:∀x,|f x|≤ M){k:ℕ}(hk:k ≤ n+1)(x:Plane):
    (∫z,rootedHeatPath (n:=n) s f k (z,x) ∂gaussianNoise n s)=heatReal (s k+s k) f x:=by
  simp_rw [rootedHeatPath_eq s f hk]
  have hm:Measurable (fun y:Plane=>heatReal (s k) f (x+y)):=(heatReal_measurable _ hmf).comp (measurable_const.add measurable_id)
  rw [←integral_map (suffixShift_measurable k).aemeasurable hm.aestronglyMeasurable,actual_gaussian_suffix_law s hs hk,hEnd,tsub_zero]
  rw [←planeGaussian_symmetric (s k)]
  rw [integral_map (show Measurable (fun y:Plane=>-y) by fun_prop).aemeasurable hm.aestronglyMeasurable]
  simp_rw [←sub_eq_add_neg]
  exact actual_heatReal_semigroup _ _ hmf hM x
end
end R324

end

/-! ## R324.ActualHeatLongJumpL2 -/

@[expose] public section
namespace R324
open MeasureTheory ProbabilityTheory Set Filter Complex Real Finset
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 2000000
variable {n:ℕ}

/-- The real heat semigroup at arbitrary finite reversed times ending at
zero has uniform L² jump control. All Gaussian path law and averaging
premises are discharged in this theorem. -/
theorem actual_heatReal_long_jump_L2 (s:ℕ→ℝ≥0)(hs:Antitone s)(hEnd:s (n+1)=0)
    {f:Plane→ℝ}(hmf:Measurable f)(hf:Integrable f){M lam J:ℝ}(hM:∀x,|f x|≤ M)
    (hlam:0<lam)(hJ:0<J)(hBudget:(∫⁻x,ENNReal.ofReal ((f x)^2))≤ ENNReal.ofReal ((J/2)^2)):
    ENNReal.ofReal ((4*lam)^2)*(∫⁻x,(finiteJumpCount (fun i:Time (n+1)=>heatReal (s i.val+s i.val) f x) (4*lam):ℝ≥0∞))≤
      ENNReal.ofReal (48*J^2):=by
  let ν:=gaussianNoise n s
  let a:(Fin (n+1)→Plane)×Plane→Time (n+1)→ℝ:=fun p i=>rootedHeatPath s f i.val p
  have ha:∀i,Measurable (fun p=>a p i):=fun i=>rootedHeatPath_measurable s hmf i.val
  have hi:∀x i,Integrable (fun z=>a (z,x) i) ν:=by
    intro x i
    apply (integrable_const M).mono' ((ha i).comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
    apply Eventually.of_forall
    intro z
    have hh:=heatPath_bound s hmf hM i.val (x+(∑j:Fin (n+1),z j),z)
    simpa only [a,rootedHeatPath,Real.norm_eq_abs,Function.comp_def,id_eq,Prod.fst,Prod.snd] using hh
  have hJump:∀u,0<u→(∫⁻p,(finiteJumpCount (a p) u:ℝ≥0∞) ∂ν.prod volume)≤ ENNReal.ofReal ((J/u)^2):=by
    intro u hu
    let F:Plane×(Fin (n+1)→Plane)→ℝ≥0∞:=fun p=>(finiteJumpCount (fun i:Time (n+1)=>heatPath s f i.val p) u:ℝ≥0∞)
    have hmF:Measurable F:=jumpCount_ennreal_measurable _ (fun i=>heatPath_measurable s hmf i.val) _
    have hE:∀p:(Fin (n+1)→Plane)×Plane,(finiteJumpCount (a p) u:ℝ≥0∞)=F (p.2+(∑i:Fin (n+1),p.1 i),p.1):=fun _=>rfl
    simp_rw [hE]
    change (∫⁻p,F (p.2+(∑i:Fin (n+1),p.1 i),p.1) ∂(gaussianNoise n s).prod volume)≤_
    rw [actual_shifted_path_lintegral s F hmF]
    have hh:=actual_heatPath_jump_L2 (n:=n) s hs hmf hf hM (lam:=u/2) (by positivity)
    rw [show 2*(u/2)=u by ring,actual_terminal_path_energy s hEnd f hmf] at hh
    have hP:ENNReal.ofReal ((u/2)^2)*(∫⁻p,F p ∂gaussianPathMeasure n s)≤ ENNReal.ofReal ((J/2)^2):=hh.trans hBudget
    have hEq:ENNReal.ofReal ((J/2)^2)=ENNReal.ofReal ((u/2)^2)*ENNReal.ofReal ((J/u)^2):=by
      rw [←ENNReal.ofReal_mul (sq_nonneg _)]
      congr 1
      field_simp [hu.ne']
      <;> ring
    rw [hEq] at hP
    exact (ENNReal.mul_le_mul_iff_right (ne_of_gt (ENNReal.ofReal_pos.mpr (by positivity))) ENNReal.ofReal_ne_top).1 hP
  have hh:=actual_joint_jump_average_L2 volume ν a ha hi hlam hJ hJump
  have he:∀x i,(∫z,a (z,x) i ∂ν)=heatReal (s i.val+s i.val) f x:=fun x i=>
    actual_rootedHeatPath_average s hs hEnd hmf hM (Nat.le_of_lt_succ i.isLt) x
  simp_rw [he] at hh
  exact hh
end
end R324

end

/-! ## R324.ActualJumpPerturbation -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Finset
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 1800000
variable {N:ℕ}{E:Type*}[NormedAddCommGroup E]

/-- Exact splitting of each accepted original jump, by the triangle
inequality. No false subadditivity of the jump quasi-norm is used. -/
lemma finiteJumpCount_add (a b:Time N→E)(s t:ℝ):
    finiteJumpCount (fun i=>a i+b i) (s+t)≤ finiteJumpCount a s+finiteJumpCount b t:=by
  unfold finiteJumpCount
  apply Finset.sup_le
  intro S hS
  have hJ:FiniteJumpFamily (fun i=>a i+b i) (s+t) S:=(Finset.mem_filter.mp hS).2
  let L:=S.filter (fun p=>s<‖a p.2-a p.1‖)
  let R:=S.filter (fun p=>¬s<‖a p.2-a p.1‖)
  have hL:FiniteJumpFamily a s L:=⟨disjointFamily_subset hJ.1 (Finset.filter_subset _ _),fun p hp=>(Finset.mem_filter.mp hp).2⟩
  have hR:FiniteJumpFamily b t R:=by
    refine ⟨disjointFamily_subset hJ.1 (Finset.filter_subset _ _),?_⟩
    intro p hp
    have H:=Finset.mem_filter.mp hp
    have hh:‖a p.2+b p.2-(a p.1+b p.1)‖≤‖a p.2-a p.1‖+‖b p.2-b p.1‖:=by
      rw [show a p.2+b p.2-(a p.1+b p.1)=(a p.2-a p.1)+(b p.2-b p.1) by abel]
      exact norm_add_le _ _
    linarith [hJ.2 p H.1,le_of_not_gt H.2]
  have hCL:L.card≤((allFamilies N).filter (FiniteJumpFamily a s)).sup Finset.card:=finiteJumpCount_ge hL
  have hCR:R.card≤((allFamilies N).filter (FiniteJumpFamily b t)).sup Finset.card:=finiteJumpCount_ge hR
  rw [←Finset.card_filter_add_card_filter_not (s:=S) (fun p=>s<‖a p.2-a p.1‖)]
  exact add_le_add hCL hCR

lemma disjointFamily_injective_fst {S:Finset (Interval N)}(h:DisjointFamily S):
    Set.InjOn Prod.fst (S:Set (Interval N)):=by
  intro p hp q hq he
  by_contra hn
  rcases h.2 p hp q hq hn with h1|h1
  · rw [←he] at h1
    exact (not_le_of_gt (h.1 p hp)) h1
  · rw [he] at h1
    exact (not_le_of_gt (h.1 q hq)) h1

lemma disjointFamily_injective_snd {S:Finset (Interval N)}(h:DisjointFamily S):
    Set.InjOn Prod.snd (S:Set (Interval N)):=by
  intro p hp q hq he
  by_contra hn
  rcases h.2 p hp q hq hn with h1|h1
  · rw [he] at h1
    exact (not_le_of_gt (h.1 q hq)) h1
  · rw [←he] at h1
    exact (not_le_of_gt (h.1 p hp)) h1

/-- Actual jump square budget for any error path: each left endpoint and
each right endpoint used at most once. -/
theorem finiteJumpCount_square_error (b:Time N→E){lam:ℝ}(hlam:0<lam):
    ENNReal.ofReal (lam^2)*(finiteJumpCount b lam:ℝ≥0∞)≤
      ENNReal.ofReal (4*∑i:Time N,‖b i‖^2):=by
  unfold finiteJumpCount
  have hn:((allFamilies N).filter (FiniteJumpFamily b lam)).Nonempty:=
    ⟨∅,Finset.mem_filter.mpr ⟨mem_allFamilies _,disjointFamily_empty N,by simp⟩⟩
  obtain ⟨S,hS,he⟩:=Finset.exists_mem_eq_sup' hn Finset.card
  rw [←Finset.sup'_eq_sup hn,he,←ENNReal.ofReal_natCast,←ENNReal.ofReal_mul (sq_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  have hJ:FiniteJumpFamily b lam S:=(Finset.mem_filter.mp hS).2
  have h1:(lam^2*(S.card:ℝ))≤∑p∈S,‖b p.2-b p.1‖^2:=by
    rw [mul_comm,←nsmul_eq_mul,←Finset.sum_const]
    exact Finset.sum_le_sum (fun p hp=>pow_le_pow_left₀ hlam.le (hJ.2 p hp).le 2)
  have h2:∀p:Interval N,‖b p.2-b p.1‖^2≤2*(‖b p.2‖^2+‖b p.1‖^2):=by
    intro p
    exact (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2).trans (by nlinarith [sq_nonneg (‖b p.2‖-‖b p.1‖)])
  have h3:(∑p∈S,‖b p.2‖^2)≤∑i:Time N,‖b i‖^2:=by
    have he:(∑i∈S.image Prod.snd,‖b i‖^2)=∑p∈S,‖b p.2‖^2:=by
      rw [Finset.sum_image]
      exact fun i hi j hj hij=>disjointFamily_injective_snd hJ.1 hi hj hij
    rw [←he]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _=>sq_nonneg _)
  have h4:(∑p∈S,‖b p.1‖^2)≤∑i:Time N,‖b i‖^2:=by
    have he:(∑i∈S.image Prod.fst,‖b i‖^2)=∑p∈S,‖b p.1‖^2:=by
      rw [Finset.sum_image]
      exact fun i hi j hj hij=>disjointFamily_injective_fst hJ.1 hi hj hij
    rw [←he]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _=>sq_nonneg _)
  refine h1.trans ((Finset.sum_le_sum (fun p _=>h2 p)).trans ?_)
  rw [←Finset.mul_sum,Finset.sum_add_distrib]
  linarith

variable {X:Type*}[MeasurableSpace X][MeasurableSpace E][BorelSpace E][MeasurableSub₂ E][MeasurableAdd₂ E]

/-- Integrated L² receiver: replacing actual paths by an L² square error
preserves uniform jump estimates, with explicit finite constants. -/
theorem actual_jump_L2_perturbation (μ:Measure X)(a b:X→Time N→E)
    (ha:∀i,Measurable (fun x=>a x i))(hb:∀i,Measurable (fun x=>b x i))
    {lam:ℝ}(hlam:0<lam):
    ENNReal.ofReal (lam^2)*(∫⁻x,(finiteJumpCount (fun i=>a x i+b x i) (2*lam):ℝ≥0∞) ∂μ)≤
      ENNReal.ofReal (lam^2)*(∫⁻x,(finiteJumpCount (a x) lam:ℝ≥0∞) ∂μ)+
        4*∑i:Time N,∫⁻x,ENNReal.ofReal (‖b x i‖^2) ∂μ:=by
  let c:=ENNReal.ofReal (lam^2)
  have hA:Measurable (fun x=>(finiteJumpCount (a x) lam:ℝ≥0∞)):=jumpCount_ennreal_measurable a ha lam
  have hB:Measurable (fun x=>(finiteJumpCount (b x) lam:ℝ≥0∞)):=jumpCount_ennreal_measurable b hb lam
  have hAB:Measurable (fun x=>(finiteJumpCount (fun i=>a x i+b x i) (2*lam):ℝ≥0∞)):=
    jumpCount_ennreal_measurable _ (fun i=>(ha i).add (hb i)) _
  change c*(∫⁻x,(finiteJumpCount (fun i=>a x i+b x i) (2*lam):ℝ≥0∞) ∂μ)≤_
  rw [←lintegral_const_mul _ hAB,←lintegral_const_mul _ hA]
  have hP:∀x,c*(finiteJumpCount (fun i=>a x i+b x i) (2*lam):ℝ≥0∞)≤
      c*(finiteJumpCount (a x) lam:ℝ≥0∞)+ENNReal.ofReal (4*∑i:Time N,‖b x i‖^2):=by
    intro x
    have hh:=finiteJumpCount_add (a x) (b x) lam lam
    rw [←two_mul] at hh
    have hh':(finiteJumpCount (fun i=>a x i+b x i) (2*lam):ℝ≥0∞)≤(finiteJumpCount (a x) lam:ℝ≥0∞)+(finiteJumpCount (b x) lam:ℝ≥0∞):=by exact_mod_cast hh
    refine (mul_le_mul_right hh' c).trans ?_
    rw [mul_add]
    exact add_le_add_right (finiteJumpCount_square_error (b x) hlam) _
  refine (lintegral_mono hP).trans ?_
  rw [lintegral_add_left (f := fun x => c * (finiteJumpCount (a x) lam : ℝ≥0∞)) (measurable_const.mul hA) _]
  apply add_le_add_right
  simp_rw [ENNReal.ofReal_mul (by norm_num:0≤(4:ℝ)),ENNReal.ofReal_sum_of_nonneg (fun i _=>sq_nonneg _)]
  rw [lintegral_const_mul _ (Finset.univ.measurable_sum (fun i _=>((hb i).norm.pow_const (2:ℕ)).ennreal_ofReal)),lintegral_finsetSum _ (fun i _=>((hb i).norm.pow_const (2:ℕ)).ennreal_ofReal)]
  norm_num
end
end R324

end

/-! ## R324.ActualJumpOrderTransfer -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Finset
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 1700000
variable {N M:ℕ}{E:Type*}[NormedAddCommGroup E]

lemma finiteJumpCount_subsequence (a:Time N→E)(e:Time M→Time N)(he:StrictMono e)(lam:ℝ):
    finiteJumpCount (fun i=>a (e i)) lam≤ finiteJumpCount a lam:=by
  unfold finiteJumpCount
  apply Finset.sup_le
  intro S hS
  have hJ:FiniteJumpFamily (fun i=>a (e i)) lam S:=(Finset.mem_filter.mp hS).2
  let g:Interval M→Interval N:=fun p=>(e p.1,e p.2)
  have hg:Function.Injective g:=by
    intro p q hpq
    exact Prod.ext (he.injective (congrArg Prod.fst hpq)) (he.injective (congrArg Prod.snd hpq))
  let T:=S.image g
  have hT:FiniteJumpFamily a lam T:=by
    refine ⟨⟨?_,?_⟩,?_⟩
    · intro p hp
      obtain ⟨q,hq,rfl⟩:=Finset.mem_image.mp hp
      exact he (hJ.1.1 q hq)
    · intro p hp q hq hpq
      obtain ⟨p',hp',rfl⟩:=Finset.mem_image.mp hp
      obtain ⟨q',hq',rfl⟩:=Finset.mem_image.mp hq
      have hn:p'≠q':=fun h=>hpq (congrArg g h)
      rcases hJ.1.2 p' hp' q' hq' hn with h|h
      · exact Or.inl (he.monotone h)
      · exact Or.inr (he.monotone h)
    · intro p hp
      obtain ⟨q,hq,rfl⟩:=Finset.mem_image.mp hp
      exact hJ.2 q hq
  rw [←Finset.card_image_of_injective S hg]
  exact finiteJumpCount_ge hT

lemma finiteJumpCount_reverse_subsequence (a:Time N→E)(e:Time M→Time N)(he:StrictAnti e)(lam:ℝ):
    finiteJumpCount (fun i=>a (e i)) lam≤ finiteJumpCount a lam:=by
  unfold finiteJumpCount
  apply Finset.sup_le
  intro S hS
  have hJ:FiniteJumpFamily (fun i=>a (e i)) lam S:=(Finset.mem_filter.mp hS).2
  let g:Interval M→Interval N:=fun p=>(e p.2,e p.1)
  have hg:Function.Injective g:=by
    intro p q hpq
    exact Prod.ext (he.injective (congrArg Prod.snd hpq)) (he.injective (congrArg Prod.fst hpq))
  let T:=S.image g
  have hT:FiniteJumpFamily a lam T:=by
    refine ⟨⟨?_,?_⟩,?_⟩
    · intro p hp
      obtain ⟨q,hq,rfl⟩:=Finset.mem_image.mp hp
      exact he (hJ.1.1 q hq)
    · intro p hp q hq hpq
      obtain ⟨p',hp',rfl⟩:=Finset.mem_image.mp hp
      obtain ⟨q',hq',rfl⟩:=Finset.mem_image.mp hq
      have hn:p'≠q':=fun h=>hpq (congrArg g h)
      rcases hJ.1.2 p' hp' q' hq' hn with h|h
      · exact Or.inr (he.antitone h)
      · exact Or.inl (he.antitone h)
    · intro p hp
      obtain ⟨q,hq,rfl⟩:=Finset.mem_image.mp hp
      change lam<‖a (e q.1)-a (e q.2)‖
      rw [norm_sub_rev]
      exact hJ.2 q hq
  rw [←Finset.card_image_of_injective S hg]
  exact finiteJumpCount_ge hT

theorem finiteJumpCount_reverse_eq (a:Time N→E)(lam:ℝ):
    finiteJumpCount (fun i=>a i.rev) lam=finiteJumpCount a lam:=by
  have he:StrictAnti (Fin.rev:Time N→Time N):=fun i j hij=>Fin.rev_lt_rev.mpr hij
  apply le_antisymm (finiteJumpCount_reverse_subsequence a Fin.rev he lam)
  have h:=finiteJumpCount_reverse_subsequence (fun i=>a i.rev) Fin.rev he lam
  simpa only [Fin.rev_rev] using h
end
end R324

end

/-! ## R324.ActualHeatSequenceJump -/

@[expose] public section
namespace R324
open MeasureTheory ProbabilityTheory Set Filter Complex Real Finset
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 2000000
variable {N:ℕ}

def reversedHalfTimes (t:Time N→ℝ≥0)(k:ℕ):ℝ≥0:=
  if h:k < N+1 then t ⟨k,h⟩/2 else 0
lemma reversedHalfTimes_antitone {t:Time N→ℝ≥0}(ht:Antitone t):Antitone (reversedHalfTimes t):=by
  intro i j hij
  unfold reversedHalfTimes
  by_cases hi:i < N+1
  · by_cases hj:j < N+1
    · rw [dif_pos hj,dif_pos hi]
      have hT:t ⟨j,hj⟩≤ t ⟨i,hi⟩:=ht (show (⟨i,hi⟩:Time N)≤⟨j,hj⟩ from hij)
      exact_mod_cast (div_le_div_of_nonneg_right (show (t ⟨j,hj⟩:ℝ)≤ t ⟨i,hi⟩ from hT) (by norm_num:0≤(2:ℝ)))
    · rw [dif_neg hj,dif_pos hi]
      exact bot_le
  · have hj:¬j < N+1:=by omega
    simp [hi,hj]
lemma reversedHalfTimes_end (t:Time N→ℝ≥0):reversedHalfTimes t (N+1)=0:=by
  unfold reversedHalfTimes
  rw [dif_neg (by omega)]
lemma reversedHalfTimes_twice (t:Time N→ℝ≥0)(i:Time N):
    reversedHalfTimes t i.val+reversedHalfTimes t i.val=t i:=by
  unfold reversedHalfTimes
  rw [dif_pos i.isLt]
  have he:(⟨i.val,i.isLt⟩:Time N)=i:=Fin.ext rfl
  rw [he]
  apply NNReal.coe_injective
  push_cast
  ring

/-- Uniform heat jump over any finite antitone sample list, with all
positive and arbitrary irregularly spaced variances included. -/
theorem actual_heatReal_antitone_sequence_jump_L2 (t:Time N→ℝ≥0)(ht:Antitone t)
    {f:Plane→ℝ}(hmf:Measurable f)(hf:Integrable f){M lam J:ℝ}(hM:∀x,|f x|≤ M)
    (hlam:0<lam)(hJ:0<J)(hBudget:(∫⁻x,ENNReal.ofReal ((f x)^2))≤ ENNReal.ofReal ((J/2)^2)):
    ENNReal.ofReal (lam^2)*(∫⁻x,(finiteJumpCount (fun i:Time N=>heatReal (t i) f x) lam:ℝ≥0∞))≤
      ENNReal.ofReal (48*J^2):=by
  let s:=reversedHalfTimes t
  have hs:=reversedHalfTimes_antitone ht
  have hh:=actual_heatReal_long_jump_L2 (n:=N) s hs (reversedHalfTimes_end t) hmf hf hM (lam:=lam/4) (by positivity) hJ hBudget
  rw [show 4*(lam/4)=lam by ring] at hh
  refine (mul_le_mul_right (lintegral_mono fun x=>?_) (ENNReal.ofReal (lam^2))).trans hh
  have hE:∀i:Time N,heatReal (t i) f x=heatReal (s (Fin.castSucc i).val+s (Fin.castSucc i).val) f x:=by
    intro i
    unfold s
    change heatReal (t i) f x=heatReal (reversedHalfTimes t i.val+reversedHalfTimes t i.val) f x
    rw [reversedHalfTimes_twice]
  simp_rw [hE]
  exact_mod_cast finiteJumpCount_subsequence (fun i:Time (N+1)=>heatReal (s i.val+s i.val) f x)
    Fin.castSucc (fun i j hij=>hij) lam

theorem actual_heatReal_monotone_sequence_jump_L2 (t:Time N→ℝ≥0)(ht:Monotone t)
    {f:Plane→ℝ}(hmf:Measurable f)(hf:Integrable f){M lam J:ℝ}(hM:∀x,|f x|≤ M)
    (hlam:0<lam)(hJ:0<J)(hBudget:(∫⁻x,ENNReal.ofReal ((f x)^2))≤ ENNReal.ofReal ((J/2)^2)):
    ENNReal.ofReal (lam^2)*(∫⁻x,(finiteJumpCount (fun i:Time N=>heatReal (t i) f x) lam:ℝ≥0∞))≤
      ENNReal.ofReal (48*J^2):=by
  have hA:Antitone (fun i:Time N=>t i.rev):=fun i j hij=>ht (Fin.rev_le_rev.mpr hij)
  have hh:=actual_heatReal_antitone_sequence_jump_L2 (fun i:Time N=>t i.rev) hA hmf hf hM hlam hJ hBudget
  have he:∀x:Plane,finiteJumpCount (fun i:Time N=>heatReal (t i.rev) f x) lam=
    finiteJumpCount (fun i:Time N=>heatReal (t i) f x) lam:=fun x=>finiteJumpCount_reverse_eq (fun i:Time N=>heatReal (t i) f x) lam
  simp_rw [he] at hh
  exact hh
end
end R324

end

/-! ## R324.ActualComplexHeatJump -/

@[expose] public section
namespace R324
open MeasureTheory ProbabilityTheory Set Filter Complex Real Finset
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 2000000
variable {N:ℕ}

lemma heatConvolution_re (v:ℝ≥0){f:Plane→ℂ}(hmf:Measurable f){M:ℝ}(hM:∀x,‖f x‖≤ M)(x:Plane):
    (heatConvolution v f x).re=heatReal v (fun z=>(f z).re) x:=by
  have hI:Integrable (fun z=>f (x-z)) (planeGaussian v):=(integrable_const M).mono'
    (hmf.comp (measurable_const.sub measurable_id)).aestronglyMeasurable
    (Eventually.of_forall fun z=>hM _)
  unfold heatConvolution heatReal
  exact (integral_re hI).symm
lemma heatConvolution_im (v:ℝ≥0){f:Plane→ℂ}(hmf:Measurable f){M:ℝ}(hM:∀x,‖f x‖≤ M)(x:Plane):
    (heatConvolution v f x).im=heatReal v (fun z=>(f z).im) x:=by
  have hI:Integrable (fun z=>f (x-z)) (planeGaussian v):=(integrable_const M).mono'
    (hmf.comp (measurable_const.sub measurable_id)).aestronglyMeasurable
    (Eventually.of_forall fun z=>hM _)
  unfold heatConvolution heatReal
  exact (integral_im hI).symm

lemma finiteJumpCount_complex_split (a:Time N→ℂ)(lam:ℝ):
    finiteJumpCount a (2*lam)≤ finiteJumpCount (fun i=>(a i).re) lam+finiteJumpCount (fun i=>(a i).im) lam:=by
  have he:∀i:Time N,a i=((a i).re:ℂ)+((a i).im:ℂ)*I:=by intro i;exact (Complex.re_add_im _).symm
  have h:=finiteJumpCount_add (fun i=>((a i).re:ℂ)) (fun i=>((a i).im:ℂ)*I) lam lam
  rw [show lam+lam=2*lam by ring] at h
  have hL:∀p q:Time N,‖((a q).re:ℂ)-((a p).re:ℂ)‖=‖(a q).re-(a p).re‖:=by
    intro p q
    rw [←Complex.ofReal_sub,Complex.norm_real]
  have hR:∀p q:Time N,‖((a q).im:ℂ)*I-((a p).im:ℂ)*I‖=‖(a q).im-(a p).im‖:=by
    intro p q
    rw [←sub_mul,←Complex.ofReal_sub,norm_mul,Complex.norm_I,mul_one,Complex.norm_real]
  have hE1:finiteJumpCount (fun i=>((a i).re:ℂ)) lam=finiteJumpCount (fun i=>(a i).re) lam:=by
    unfold finiteJumpCount
    congr 1
    ext T
    simp only [Finset.mem_filter,FiniteJumpFamily,hL]
  have hE2:finiteJumpCount (fun i=>((a i).im:ℂ)*I) lam=finiteJumpCount (fun i=>(a i).im) lam:=by
    unfold finiteJumpCount
    congr 1
    ext T
    simp only [Finset.mem_filter,FiniteJumpFamily,hR]
  rw [hE1,hE2] at h
  calc
    _=finiteJumpCount (fun i=>((a i).re:ℂ)+((a i).im:ℂ)*I) (2*lam):=
      congrArg (fun b=>finiteJumpCount b (2*lam)) (funext he)
    _≤_:=h

/-- Actual complex heat family L² jump estimate at arbitrary monotone
finite sample times, for every bounded integrable measurable input.
The positive budget parameter is arbitrary above the actual L² norm. -/
theorem actual_complex_heat_sequence_jump_L2 (t:Time N→ℝ≥0)(ht:Monotone t)
    {f:Plane→ℂ}(hmf:Measurable f)(hf:Integrable f){M lam J:ℝ}(hM:∀x,‖f x‖≤ M)
    (hlam:0<lam)(hJ:0<J)(hBudget:(∫⁻x,ENNReal.ofReal (‖f x‖^2))≤ ENNReal.ofReal ((J/2)^2)):
    ENNReal.ofReal (lam^2)*(∫⁻x,(finiteJumpCount (fun i:Time N=>heatConvolution (t i) f x) lam:ℝ≥0∞))≤
      ENNReal.ofReal (384*J^2):=by
  let fr:Plane→ℝ:=fun x=>(f x).re
  let fi:Plane→ℝ:=fun x=>(f x).im
  have hmr:Measurable fr:=Complex.continuous_re.measurable.comp hmf
  have hmi:Measurable fi:=Complex.continuous_im.measurable.comp hmf
  have hr:Integrable fr:=Complex.reCLM.integrable_comp hf
  have hi:Integrable fi:=Complex.imCLM.integrable_comp hf
  have hMr:∀x,|fr x|≤ M:=fun x=>(Complex.abs_re_le_norm _).trans (hM _)
  have hMi:∀x,|fi x|≤ M:=fun x=>(Complex.abs_im_le_norm _).trans (hM _)
  have hBr:(∫⁻x,ENNReal.ofReal ((fr x)^2))≤ ENNReal.ofReal ((J/2)^2):=
    (lintegral_mono fun x=>ENNReal.ofReal_le_ofReal (sq_le_sq.mpr (by simpa only [abs_of_nonneg (norm_nonneg _)] using Complex.abs_re_le_norm (f x)))).trans hBudget
  have hBi:(∫⁻x,ENNReal.ofReal ((fi x)^2))≤ ENNReal.ofReal ((J/2)^2):=
    (lintegral_mono fun x=>ENNReal.ofReal_le_ofReal (sq_le_sq.mpr (by simpa only [abs_of_nonneg (norm_nonneg _)] using Complex.abs_im_le_norm (f x)))).trans hBudget
  have hhR:=actual_heatReal_monotone_sequence_jump_L2 t ht hmr hr hMr (lam:=lam/2) (by positivity) hJ hBr
  have hhI:=actual_heatReal_monotone_sequence_jump_L2 t ht hmi hi hMi (lam:=lam/2) (by positivity) hJ hBi
  let R:Plane→ℝ≥0∞:=fun x=>(finiteJumpCount (fun i:Time N=>heatReal (t i) fr x) (lam/2):ℝ≥0∞)
  let I:Plane→ℝ≥0∞:=fun x=>(finiteJumpCount (fun i:Time N=>heatReal (t i) fi x) (lam/2):ℝ≥0∞)
  have hmR:Measurable R:=jumpCount_ennreal_measurable _ (fun i=>heatReal_measurable _ hmr) _
  have hmI:Measurable I:=jumpCount_ennreal_measurable _ (fun i=>heatReal_measurable _ hmi) _
  have hPoint:∀x:Plane,(finiteJumpCount (fun i:Time N=>heatConvolution (t i) f x) lam:ℝ≥0∞)≤ R x+I x:=by
    intro x
    have h:=finiteJumpCount_complex_split (fun i:Time N=>heatConvolution (t i) f x) (lam/2)
    rw [show 2*(lam/2)=lam by ring] at h
    simp_rw [heatConvolution_re _ hmf hM,heatConvolution_im _ hmf hM] at h
    unfold R I fr fi
    exact_mod_cast h
  have hB:ENNReal.ofReal ((lam/2)^2)*(∫⁻x,R x+I x)≤2*ENNReal.ofReal (48*J^2):=by
    rw [lintegral_add_left hmR,mul_add,two_mul]
    exact add_le_add hhR hhI
  have hE:ENNReal.ofReal (lam^2)=4*ENNReal.ofReal ((lam/2)^2):=by
    rw [←ENNReal.ofReal_ofNat (n:=4),←ENNReal.ofReal_mul (by norm_num:0≤(4:ℝ))]
    congr 1
    ring
  rw [hE,mul_assoc]
  refine (mul_le_mul_right (mul_le_mul_right (lintegral_mono hPoint) _) _).trans ?_
  refine (mul_le_mul_right hB _).trans_eq ?_
  rw [←mul_assoc,show (4:ℝ≥0∞)*2=8 by norm_num,←ENNReal.ofReal_ofNat (n:=8),←ENNReal.ofReal_mul (by norm_num:0≤(8:ℝ))]
  congr 1
  ring
end
end R324

end

/-! ## R324.ActualCircleKernel -/

@[expose] public section
namespace R324
open MeasureTheory Set Metric Matrix TopologicalSpace Finset Filter
open scoped ENNReal NNReal Topology Classical Matrix BigOperators
noncomputable section
variable {E:Type*}[NormedAddCommGroup E][NormedSpace ℝ E][CompleteSpace E][MeasurableSpace E][BorelSpace E][SecondCountableTopology E]
def circleKernel (ν:Measure Circle)(Ω:Circle→E)(z:Circle):E:=
  Ω z-∫w,Ω (z*w⁻¹) ∂ν

lemma circle_shift_integrable {Ω:Circle→E}(hΩ:Integrable Ω circleProb)(w:Circle):
    Integrable (fun z=>Ω (z*w)) circleProb:=by
  have hMP:MeasurePreserving (fun z:Circle=>z*w) circleProb circleProb:=
    ⟨measurable_id.mul_const w,map_mul_right_eq_self _ w⟩
  exact (hMP.integrable_comp hΩ.aestronglyMeasurable).mpr hΩ

lemma circle_shift_product_integrable {Ω:Circle→E}(hm:Measurable Ω)(hΩ:Integrable Ω circleProb)
    (ν:Measure Circle)[IsProbabilityMeasure ν]:
    Integrable (fun p:Circle×Circle=>Ω (p.1*p.2⁻¹)) (circleProb.prod ν):=by
  have hm':Measurable (fun p:Circle×Circle=>Ω (p.1*p.2⁻¹)):=hm.comp (measurable_fst.mul measurable_snd.inv)
  apply (integrable_prod_iff' hm'.aestronglyMeasurable).mpr
  refine ⟨Eventually.of_forall fun w=>circle_shift_integrable hΩ w⁻¹,?_⟩
  simp_rw [show ∀w:Circle,(∫z,‖Ω (z*w⁻¹)‖ ∂circleProb)=(∫z,‖Ω z‖ ∂circleProb) from fun w=>integral_mul_right_eq_self (fun z=>‖Ω z‖) w⁻¹]
  exact integrable_const _

lemma circleKernel_integrable {Ω:Circle→E}(hm:Measurable Ω)(hΩ:Integrable Ω circleProb)
    (ν:Measure Circle)[IsProbabilityMeasure ν]:
    Integrable (circleKernel ν Ω) circleProb:=by
  exact hΩ.sub (circle_shift_product_integrable hm hΩ ν).integral_prod_left

lemma circleKernel_measurable {Ω:Circle→E}
    (hm:Measurable Ω)(ν:Measure Circle)[IsProbabilityMeasure ν]:Measurable (circleKernel ν Ω):=by
  apply hm.sub
  have h:Measurable (fun p:Circle×Circle=>Ω (p.1*p.2⁻¹)):=hm.comp (measurable_fst.mul measurable_snd.inv)
  exact h.stronglyMeasurable.integral_prod_right'.measurable

theorem circleKernel_mean_zero {Ω:Circle→E}
    (hm:Measurable Ω)(hΩ:Integrable Ω circleProb)(ν:Measure Circle)[IsProbabilityMeasure ν]:
    ∫z,circleKernel ν Ω z ∂circleProb=0:=by
  unfold circleKernel
  have hI:=circle_shift_product_integrable hm hΩ ν
  rw [integral_sub hΩ hI.integral_prod_left,integral_integral_swap hI]
  simp_rw [show ∀w:Circle,(∫z,Ω (z*w⁻¹) ∂circleProb)=(∫z,Ω z ∂circleProb) from fun w=>integral_mul_right_eq_self Ω w⁻¹]
  rw [integral_const,Measure.real_def,measure_univ,ENNReal.toReal_one,one_smul,sub_self]

lemma integrable_fst_prob {X Y V:Type*}[MeasurableSpace X][MeasurableSpace Y][NormedAddCommGroup V]
    {μ:Measure X}{ν:Measure Y}[IsProbabilityMeasure ν]{f:X→V}(hi:Integrable f μ):
    Integrable (fun p:X×Y=>f p.1) (μ.prod ν):=by
  have hmap:Measure.map Prod.fst (μ.prod ν)=μ:=by simp
  exact (hmap.symm ▸ hi).comp_measurable measurable_fst

/-- Exact frame convolution transfer for an arbitrary bounded measurable
angular response B and a genuinely integrable complex angular kernel. -/
theorem circleKernel_response {Ω B:Circle→ℂ}(hmΩ:Measurable Ω)(hΩ:Integrable Ω circleProb)
    (hmB:Measurable B)(M:ℝ)(hM:∀z,‖B z‖≤ M)
    (ν:Measure Circle)[IsProbabilityMeasure ν]:
    (∫z,∫w,Ω z*(B z-B (z*w)) ∂ν ∂circleProb)=
      ∫z,circleKernel ν Ω z*B z ∂circleProb:=by
  let A:Circle×Circle→ℂ:=fun p=>Ω p.1*B p.1
  let D:Circle×Circle→ℂ:=fun p=>Ω p.1*B (p.1*p.2)
  let E:Circle×Circle→ℂ:=fun p=>Ω (p.1*p.2⁻¹)*B p.1
  have hA:Integrable A (circleProb.prod ν):=
    integrable_fst_prob (by simpa only [mul_comm] using hΩ.bdd_mul_uniform hmB.aestronglyMeasurable ⟨M,hM⟩)
  have hD:Integrable D (circleProb.prod ν):=
    by simpa only [D,Function.comp_def,Pi.mul_apply,mul_comm] using (integrable_fst_prob (ν:=ν) hΩ).bdd_mul_uniform (hmB.comp (measurable_fst.mul measurable_snd)).aestronglyMeasurable ⟨M,fun _=>hM _⟩
  have hE:Integrable E (circleProb.prod ν):=
    by simpa only [E,Function.comp_def,mul_comm] using (circle_shift_product_integrable hmΩ hΩ ν).bdd_mul_uniform (hmB.comp measurable_fst).aestronglyMeasurable ⟨M,fun _=>hM _⟩
  have h1:(∫z,∫w,Ω z*(B z-B (z*w)) ∂ν ∂circleProb)=
      (∫p,A p ∂circleProb.prod ν)-∫p,D p ∂circleProb.prod ν:=by
    rw [←integral_sub hA hD]
    change _=∫p,(A-D) p ∂circleProb.prod ν
    rw [integral_prod _ (hA.sub hD)]
    simp only [A,D,mul_sub,Pi.sub_apply]
  have h2:(∫p,D p ∂circleProb.prod ν)=∫p,E p ∂circleProb.prod ν:=by
    rw [integral_prod_symm _ hD,integral_prod_symm _ hE]
    apply integral_congr_ae (Eventually.of_forall _)
    intro w
    unfold D E
    change (∫z,Ω z*B (z*w) ∂circleProb)=∫z,Ω (z*w⁻¹)*B z ∂circleProb
    have he(z:Circle):Ω z*B (z*w)=Ω ((z*w)*w⁻¹)*B (z*w):=by rw [mul_inv_cancel_right]
    simp_rw [he]
    exact integral_mul_right_eq_self (fun z=>Ω (z*w⁻¹)*B z) w
  have h3:(∫p,A p ∂circleProb.prod ν)=∫z,Ω z*B z ∂circleProb:=by
    rw [integral_prod _ hA]
    unfold A
    simp only [integral_const,Measure.real_def,measure_univ,ENNReal.toReal_one,one_smul]
  have h4:(∫p,E p ∂circleProb.prod ν)=∫z,(∫w,Ω (z*w⁻¹) ∂ν)*B z ∂circleProb:=by
    rw [integral_prod _ hE]
    unfold E
    simp only [integral_mul_const]
  have hi1:Integrable (fun z=>Ω z*B z) circleProb:=by simpa only [mul_comm] using hΩ.bdd_mul_uniform hmB.aestronglyMeasurable ⟨M,hM⟩
  have hi2:Integrable (fun z=>(∫w,Ω (z*w⁻¹) ∂ν)*B z) circleProb:=by simpa only [E,Function.comp_def,mul_comm] using (circle_shift_product_integrable hmΩ hΩ ν).integral_prod_left.bdd_mul_uniform hmB.aestronglyMeasurable ⟨M,hM⟩
  rw [h1,h2,h3,h4,←integral_sub hi1 hi2]
  simp_rw [circleKernel,sub_mul]
end
end R324

end

/-! ## R324.ActualRadialIntegralSwap -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Complex Real
open scoped ENNReal NNReal Topology Classical ComplexConjugate Interval
noncomputable section
set_option maxHeartbeats 2000000
variable {X:Type*}[MeasurableSpace X]

lemma radialIntervalProbability:IsProbabilityMeasure (volume.restrict (Ioc (1:ℝ) 2)):=⟨by
  norm_num [Measure.restrict_apply_univ,Real.volume_Ioc]⟩

lemma radialOscPhase_pair_measurable {a:X→ℝ}(ha:Measurable a):
    Measurable (fun p:X×ℝ=>(p.2:ℂ)⁻¹*oscPhase (a p.1) p.2):=by
  have h1:Measurable (fun p:X×ℝ=>(a p.1:ℂ)):=Complex.continuous_ofReal.measurable.comp (ha.comp measurable_fst)
  have h2:Measurable (fun p:X×ℝ=>(p.2:ℂ)):=Complex.continuous_ofReal.measurable.comp measurable_snd
  exact h2.inv.mul (Complex.continuous_exp.measurable.comp ((h1.mul h2).mul_const I))

lemma radialIntegral_pair_integrable (μ:Measure X)[SigmaFinite μ]{a:X→ℝ}{b:X→ℂ}
    (ha:Measurable a)(hmb:Measurable b)(hb:Integrable b μ):
    Integrable (fun p:X×ℝ=>b p.1*((p.2:ℂ)⁻¹*oscPhase (a p.1) p.2))
      (μ.prod (volume.restrict (Ioc (1:ℝ) 2))):=by
  let η:Measure ℝ:=volume.restrict (Ioc (1:ℝ) 2)
  haveI:IsProbabilityMeasure η:=radialIntervalProbability
  have hm:Measurable (fun p:X×ℝ=>b p.1*((p.2:ℂ)⁻¹*oscPhase (a p.1) p.2)):=
    (hmb.comp measurable_fst).mul (radialOscPhase_pair_measurable ha)
  apply (integrable_fst_prob (ν:=η) hb.norm).mono' hm.aestronglyMeasurable
  have hAE:∀ᵐp ∂μ.prod η,p.2∈Ioc (1:ℝ) 2:=(Measure.ae_prod_iff_ae_ae (measurable_snd measurableSet_Ioc)).2 (Eventually.of_forall fun _=>ae_restrict_mem measurableSet_Ioc)
  filter_upwards [hAE] with p ht
  change ‖b p.1*((p.2:ℂ)⁻¹*oscPhase (a p.1) p.2)‖≤‖b p.1‖
  rw [norm_mul,norm_mul,oscPhase_norm,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by linarith [ht.1]),mul_one]
  exact mul_le_of_le_one_right (norm_nonneg _) (inv_le_one_of_one_le₀ ht.1.le)

theorem actual_radial_integral_swap (μ:Measure X)[SigmaFinite μ]{a:X→ℝ}{b:X→ℂ}
    (ha:Measurable a)(hmb:Measurable b)(hb:Integrable b μ):
    (∫t in Ioc (1:ℝ) 2,(t:ℂ)⁻¹*(∫p,b p*oscPhase (a p) t ∂μ))=
      ∫p,b p*radialOscillation (a p) ∂μ:=by
  let η:Measure ℝ:=volume.restrict (Ioc (1:ℝ) 2)
  let F:X×ℝ→ℂ:=fun p=>b p.1*((p.2:ℂ)⁻¹*oscPhase (a p.1) p.2)
  have hi:Integrable F (μ.prod η):=radialIntegral_pair_integrable μ ha hmb hb
  change (∫t,(t:ℂ)⁻¹*(∫p,b p*oscPhase (a p) t ∂μ) ∂η)=_
  simp_rw [←integral_const_mul]
  have he:∀(t:ℝ)(p:X),(t:ℂ)⁻¹*(b p*oscPhase (a p) t)=F (p,t):=by intro t p;unfold F;ring
  simp_rw [he]
  rw [←integral_prod_symm _ hi,integral_prod _ hi]
  simp_rw [F,integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun p=>by
    change b p*(∫t in Ioc (1:ℝ) 2,(t:ℂ)⁻¹*oscPhase (a p) t)=b p*radialOscillation (a p)
    unfold radialOscillation
    rw [intervalIntegral.integral_of_le (by norm_num)])
end
end R324

end

/-! ## R324.ActualCircularEnergyDef -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Complex Real Finset
open scoped ENNReal NNReal Topology Classical ComplexConjugate RealInnerProductSpace FourierTransform SchwartzMap BigOperators
noncomputable section
set_option maxHeartbeats 350000

def radialEnergyWeight (t:ℝ):ℝ≥0∞:=ENNReal.ofReal (t⁻¹)
lemma radialEnergyWeight_measurable:Measurable radialEnergyWeight:=measurable_id.inv.ennreal_ofReal

def radialSquare (a:ℝ→ℂ):ℝ≥0∞:=
  ∫⁻t in Ioc (1:ℝ) 2,radialEnergyWeight t*ENNReal.ofReal (‖a t‖^2)

lemma radialSquare_eq_ofReal {a:ℝ→ℂ}(ha:Measurable a){M:ℝ}(hM:∀t,‖a t‖≤ M):
    radialSquare a=ENNReal.ofReal (∫t in Ioc (1:ℝ) 2,t⁻¹*‖a t‖^2):=by
  let η:Measure ℝ:=volume.restrict (Ioc (1:ℝ) 2)
  haveI:IsProbabilityMeasure η:=radialIntervalProbability
  have hm:Measurable (fun t:ℝ=>t⁻¹*‖a t‖^2):=measurable_id.inv.mul (ha.norm.pow_const 2)
  have hB:∀ᵐt∂η,0≤ t⁻¹*‖a t‖^2 ∧ t⁻¹*‖a t‖^2≤ M^2:=by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have hT:0<t:=zero_lt_one.trans ht.1
    exact ⟨mul_nonneg (inv_nonneg.mpr hT.le) (sq_nonneg _),
      (mul_le_of_le_one_left (sq_nonneg _) (inv_le_one_of_one_le₀ ht.1.le)).trans
        (pow_le_pow_left₀ (norm_nonneg _) (hM t) 2)⟩
  have hi:Integrable (fun t:ℝ=>t⁻¹*‖a t‖^2) η:=
    (integrable_const (M^2)).mono' hm.aestronglyMeasurable (hB.mono fun t ht=>by
      rw [Real.norm_eq_abs,abs_of_nonneg ht.1];exact ht.2)
  unfold radialSquare
  change (∫⁻t,radialEnergyWeight t*ENNReal.ofReal (‖a t‖^2) ∂η)=_
  rw [ofReal_integral_eq_lintegral_ofReal hi (hB.mono fun _ ht=>ht.1)]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  unfold radialEnergyWeight
  exact (ENNReal.ofReal_mul (inv_nonneg.mpr (zero_lt_one.trans ht.1).le)).symm

def spatialCircularEnergy (K:Circle→ℂ)(R:ℝ)(f:Plane→ℂ)(x:Plane):ℝ≥0∞:=
  radialSquare (fun t=>circularConvolution K (R*t) f x)
def frequencyCircularEnergy (K:Circle→ℂ)(R:ℝ)(ξ:Plane):ℝ≥0∞:=
  radialSquare (fun t=>circularSymbol K (R*t) ξ)

lemma radialSquare_joint_measurable {a:ℝ×Plane→ℂ}(ha:Measurable a):
    Measurable (fun x:Plane=>radialSquare (fun t=>a (t,x))):=by
  unfold radialSquare
  have h:Measurable (fun p:Plane×ℝ=>radialEnergyWeight p.2*ENNReal.ofReal (‖a (p.2,p.1)‖^2)):=
    (radialEnergyWeight_measurable.comp measurable_snd).mul
      (((ha.comp (measurable_snd.prodMk measurable_fst)).norm.pow_const 2).ennreal_ofReal)
  exact h.lintegral_prod_right'

lemma spatialCircularEnergy_measurable {K:Circle→ℂ}{f:Plane→ℂ}(hmK:Measurable K)(hmf:Measurable f)(R:ℝ):
    Measurable (spatialCircularEnergy K R f):=by
  let a:ℝ×Plane→ℂ:=fun p=>circularConvolution K (R*p.1) f p.2
  have hP:Measurable (fun p:ℝ×Plane=>(R*p.1,p.2)):=(measurable_const.mul measurable_fst).prodMk measurable_snd
  have hm:Measurable a:=(circularConvolution_joint_measurable hmK hmf).comp hP
  have hh:Measurable (fun x:Plane=>radialSquare (fun t=>a (t,x))):=radialSquare_joint_measurable (a:=a) hm
  exact hh
set_option maxHeartbeats 350000 in
lemma frequencyCircularEnergy_measurable {K:Circle→ℂ}(hmK:Measurable K)(R:ℝ):
    Measurable (frequencyCircularEnergy K R):=by
  let b:ℝ×Plane→ℂ:=fun p=>circularSymbol K p.1 p.2
  let c:ℝ×Plane→ℝ×Plane:=fun p=>(R*p.1,p.2)
  have hP:Measurable c:=(measurable_const.mul measurable_fst).prodMk measurable_snd
  have h0:Measurable b:=circularSymbol_joint_measurable (K:=K) hmK
  have hm:Measurable (b∘c):=h0.comp hP
  have hh:=radialSquare_joint_measurable hm
  change Measurable (fun x : Plane => radialSquare (fun t => circularSymbol K (R*t) x))
  simpa only [b,c,Function.comp_def] using hh
end
end R324

end

/-! ## R324.ActualCircularL2 -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Complex Real Finset
open scoped ENNReal NNReal Topology Classical ComplexConjugate RealInnerProductSpace FourierTransform SchwartzMap BigOperators
noncomputable section
set_option maxHeartbeats 2500000

theorem actual_circular_L2_lintegral {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (f:SchwartzMap Plane ℂ)(r:ℝ):
    (∫⁻x,ENNReal.ofReal (‖circularConvolution K r f x‖^2))=
      ∫⁻ξ,ENNReal.ofReal (‖circularSymbol K r ξ‖^2*‖𝓕 (f:Plane→ℂ) ξ‖^2):=by
  obtain ⟨M,hM⟩:=f.decay' 0 0
  have hcoe : f.toFun = (f : Plane → ℂ) := rfl
  rw [hcoe] at hM
  have hBound:∀x,‖f x‖≤ M:=fun x=>by simpa using hM x
  have hC:=circularShift_measurable r
  have hI:Integrable (fun x=>‖circularConvolution K r f x‖^2):=
    shiftConvolution_square_integrable circleProb hmK hK hC f.integrable f.continuous hBound
  have hE:=actual_shiftConvolution_L2 circleProb hmK hK hC f.integrable f.continuous
    (schwartz_fourier_integrable f) ⟨M,hBound⟩
  have hFi:Integrable (fun w=>‖𝓕 (f:Plane→ℂ) w‖):=(schwartz_fourier_integrable f).norm
  have hF2:Integrable (fun w=>‖𝓕 (f:Plane→ℂ) w‖^2):=by
    simpa only [pow_two] using hFi.bdd_mul_uniform hFi.aestronglyMeasurable
      ⟨_,fun w=>by
        rw [Real.norm_of_nonneg (norm_nonneg _)]
        exact VectorFourier.norm_fourierIntegral_le_integral_norm _ _ _ _ _⟩
  have hJ:Integrable (fun ξ=>‖circularSymbol K r ξ‖^2*‖𝓕 (f:Plane→ℂ) ξ‖^2):=by
    refine hF2.bdd_mul_uniform (((shiftMultiplier_measurable circleProb hmK hC).norm.pow_const 2).aestronglyMeasurable)
      ⟨(∫z,‖K z‖ ∂circleProb)^2,fun ξ=>?_⟩
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (shiftMultiplier_bound circleProb ξ) 2
  have hEq:(∫⁻x,ENNReal.ofReal (‖circularConvolution K r f x‖^2))=
      ∫⁻ξ,ENNReal.ofReal (‖circularSymbol K r ξ‖^2*‖𝓕 (f:Plane→ℂ) ξ‖^2):=by
    rw [←ofReal_integral_eq_lintegral_ofReal hI (Eventually.of_forall fun _=>sq_nonneg _),
      ←ofReal_integral_eq_lintegral_ofReal hJ (Eventually.of_forall fun _=>by positivity)]
    exact congrArg ENNReal.ofReal hE
  exact hEq
end
end R324

end

/-! ## R324.ActualCircularEnergyParseval -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Complex Real Finset
open scoped ENNReal NNReal Topology Classical ComplexConjugate RealInnerProductSpace FourierTransform SchwartzMap BigOperators
noncomputable section
set_option maxHeartbeats 2500000

/-- Tonelli + actual Fourier squared identity, for continuous angular
averages of translates, at every real radius and all Schwartz input. -/
theorem actual_circular_energy_parseval {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (f:SchwartzMap Plane ℂ)(R:ℝ):
    (∫⁻x,spatialCircularEnergy K R f x)=∫⁻ξ,frequencyCircularEnergy K R ξ*ENNReal.ofReal (‖𝓕 (f:Plane→ℂ) ξ‖^2):=by
  let η:Measure ℝ:=volume.restrict (Ioc (1:ℝ) 2)
  let A:Plane×ℝ→ℝ≥0∞:=fun p=>radialEnergyWeight p.2*ENNReal.ofReal (‖circularConvolution K (R*p.2) f p.1‖^2)
  let B:Plane×ℝ→ℝ≥0∞:=fun p=>radialEnergyWeight p.2*ENNReal.ofReal (‖circularSymbol K (R*p.2) p.1‖^2)
  let F:Plane→ℝ≥0∞:=fun ξ=>ENNReal.ofReal (‖𝓕 (f:Plane→ℂ) ξ‖^2)
  have hM:Measurable (fun p:Plane×ℝ=>(R*p.2,p.1)):=(measurable_const.mul measurable_snd).prodMk measurable_fst
  have hmA:Measurable A:=(radialEnergyWeight_measurable.comp measurable_snd).mul
    (((circularConvolution_joint_measurable hmK f.continuous.measurable).comp hM).norm.pow_const 2 |>.ennreal_ofReal)
  have hmB:Measurable B:=(radialEnergyWeight_measurable.comp measurable_snd).mul
    (((circularSymbol_joint_measurable hmK).comp hM).norm.pow_const 2 |>.ennreal_ofReal)
  have hmF:Measurable F:=(VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar continuous_inner f.integrable).measurable.norm.pow_const 2 |>.ennreal_ofReal
  have hmBF:Measurable (fun p:Plane×ℝ=>B p*F p.1):=hmB.mul (hmF.comp measurable_fst)
  have hL:(∫⁻x,spatialCircularEnergy K R f x)=∫⁻t,∫⁻x,A (x,t) ∂volume ∂η:=by
    change (∫⁻x,∫⁻t,A (x,t) ∂η ∂volume)=_
    rw [←lintegral_prod _ hmA.aemeasurable,lintegral_prod_symm _ hmA.aemeasurable]
  have hR:(∫⁻ξ,frequencyCircularEnergy K R ξ*F ξ)=∫⁻t,∫⁻ξ,B (ξ,t)*F ξ ∂volume ∂η:=by
    change (∫⁻ξ,(∫⁻t,B (ξ,t) ∂η)*F ξ)=_
    have he:∀ξ:Plane,(∫⁻t,B (ξ,t) ∂η)*F ξ=∫⁻t,B (ξ,t)*F ξ ∂η:=by
      intro ξ
      exact (lintegral_mul_const _ (hmB.comp (measurable_const.prodMk measurable_id))).symm
    simp_rw [he]
    rw [←lintegral_prod _ hmBF.aemeasurable,lintegral_prod_symm _ hmBF.aemeasurable]
  rw [hL,hR]
  apply lintegral_congr
  intro t
  have hEq:=actual_circular_L2_lintegral hmK hK f (R*t)
  have hSym:Measurable (circularSymbol K (R*t)):=shiftMultiplier_measurable circleProb hmK (circularShift_measurable _)
  have hC:Measurable (circularConvolution K (R*t) f):=
    ((circularConvolution_joint_measurable hmK f.continuous.measurable).comp (measurable_const.prodMk measurable_id))
  have hFm:Measurable (fun ξ:Plane=>‖𝓕 (f:Plane→ℂ) ξ‖^2):=(VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar continuous_inner f.integrable).measurable.norm.pow_const 2
  have hProd:Measurable (fun ξ:Plane=>ENNReal.ofReal (‖circularSymbol K (R*t) ξ‖^2*‖𝓕 (f:Plane→ℂ) ξ‖^2)):=
    ((hSym.norm.pow_const 2).mul hFm).ennreal_ofReal
  have hAlin:(∫⁻x,A (x,t) ∂volume)=radialEnergyWeight t*(∫⁻x,ENNReal.ofReal (‖circularConvolution K (R*t) f x‖^2)):=by
    change (∫⁻x:Plane,radialEnergyWeight t*ENNReal.ofReal (‖circularConvolution K (R*t) f x‖^2) ∂(volume:Measure Plane))=_
    exact lintegral_const_mul (μ:=volume) (radialEnergyWeight t) (hC.norm.pow_const 2 |>.ennreal_ofReal)
  have hBlin:(∫⁻ξ,B (ξ,t)*F ξ ∂volume)=radialEnergyWeight t*(∫⁻ξ,ENNReal.ofReal (‖circularSymbol K (R*t) ξ‖^2*‖𝓕 (f:Plane→ℂ) ξ‖^2)):=by
    have hEqPoint:∀ξ:Plane,B (ξ,t)*F ξ=radialEnergyWeight t*ENNReal.ofReal (‖circularSymbol K (R*t) ξ‖^2*‖𝓕 (f:Plane→ℂ) ξ‖^2):=by
      intro ξ
      unfold B F
      rw [ENNReal.ofReal_mul (sq_nonneg _),mul_assoc]
    simp_rw [hEqPoint]
    exact lintegral_const_mul (μ:=volume) (radialEnergyWeight t) hProd
  rw [hAlin,hBlin,hEq]
end
end R324

end

/-! ## R324.ActualAngularCorrelation -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Complex Real
open scoped ENNReal NNReal Topology Classical ComplexConjugate Interval
noncomputable section
set_option maxHeartbeats 2200000
/-- Exact real squared radial phase energy is the real part of the actual
two-angle correlation against the annular radial Fourier integral.
All three integrations are genuinely absolutely convergent. -/
theorem actual_angular_radial_correlation (K:Circle→ℂ)(hmK:Measurable K)(hK:Integrable K circleProb)
    (s:ℝ)(w:ℂ):
    (∫t in Ioc (1:ℝ) 2,t⁻¹*‖projectedPhaseAverage K s w t‖^2)=
      (∫p:Circle×Circle,K p.1*conj (K p.2)*radialOscillation (s*(((p.1:ℂ)*w).re-((p.2:ℂ)*w).re)) ∂circleProb.prod circleProb).re:=by
  let η:Measure ℝ:=volume.restrict (Ioc (1:ℝ) 2)
  let P:ℝ→ℂ:=projectedPhaseAverage K s w
  let b:Circle×Circle→ℂ:=fun p=>K p.1*conj (K p.2)
  let a:Circle×Circle→ℝ:=fun p=>s*(((p.1:ℂ)*w).re-((p.2:ℂ)*w).re)
  have hP:Measurable P:=projectedPhaseAverage_measurable hK s w
  have hb:Integrable b (circleProb.prod circleProb):=
    hK.mul_prod (Complex.conjCLE.toContinuousLinearMap.integrable_comp hK)
  have h1:Measurable (fun p:Circle×Circle=>((p.1:ℂ)*w).re):=(angularProjection_measurable w).comp measurable_fst
  have h2:Measurable (fun p:Circle×Circle=>((p.2:ℂ)*w).re):=(angularProjection_measurable w).comp measurable_snd
  have ha:Measurable a:=measurable_const.mul (h1.sub h2)
  have hbm:Measurable b:=(hmK.comp measurable_fst).mul (Complex.continuous_conj.measurable.comp (hmK.comp measurable_snd))
  have hSq:∀t,P t*conj (P t)=∫p,b p*oscPhase (a p) t ∂circleProb.prod circleProb:=
      projectedPhaseAverage_square K hmK hK s w
  have hEq:(∫t,(t:ℂ)⁻¹*(P t*conj (P t)) ∂η)=
      ∫p,b p*radialOscillation (a p) ∂circleProb.prod circleProb:=by
    simp_rw [hSq]
    exact actual_radial_integral_swap (circleProb.prod circleProb) ha hbm hb
  have hIf:Integrable (fun t:ℝ=>(t:ℂ)⁻¹*(P t*conj (P t))) η:=by
    have hM:∀t,‖P t‖≤∫z,‖K z‖ ∂circleProb:=projectedPhaseAverage_bound s w
    apply (integrable_const ((∫z,‖K z‖ ∂circleProb)^2)).mono'
      ((Complex.continuous_ofReal.measurable.inv.mul (hP.mul (Complex.continuous_conj.measurable.comp hP))).aestronglyMeasurable)
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    change ‖(t:ℂ)⁻¹*(P t*conj (P t))‖≤_
    rw [norm_mul,norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by linarith [ht.1]),Complex.norm_conj,←pow_two]
    exact (mul_le_of_le_one_left (sq_nonneg _) (inv_le_one_of_one_le₀ ht.1.le)).trans
      (pow_le_pow_left₀ (norm_nonneg _) (hM _) 2)
  have hRe:=congrArg Complex.re hEq
  change RCLike.re (∫t,(t:ℂ)⁻¹*(P t*conj (P t)) ∂η)=_ at hRe
  rw [←integral_re hIf] at hRe
  have hEqRe:∀t:ℝ,RCLike.re ((t:ℂ)⁻¹*(P t*conj (P t)))=t⁻¹*‖P t‖^2:=by
    intro t
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,←Complex.ofReal_inv,←Complex.ofReal_mul]
    rfl
  simp_rw [hEqRe] at hRe
  exact hRe
end
end R324

end

/-! ## R324.ActualPairRadialSquare -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Complex Real
open scoped ENNReal NNReal Topology Classical Interval
noncomputable section
set_option maxHeartbeats 2200000

def pairRadial (s:ℝ)(w:ℂ)(p:Circle×Circle):ℂ:=
  radialOscillation (s*(((p.1:ℂ)*w).re-((p.2:ℂ)*w).re))

lemma pairRadial_measurable (s:ℝ)(w:ℂ):Measurable (pairRadial s w):=
  radialOscillation_measurable.comp (measurable_const.mul
    (((angularProjection_measurable w).comp measurable_fst).sub ((angularProjection_measurable w).comp measurable_snd)))

theorem actual_pair_radial_square_split {s δ:ℝ}(hs:0<s)(hδ:0<δ)(w:ℂ)(hw:‖w‖=1):
    (∫⁻p,ENNReal.ofReal (‖pairRadial s w p‖^2) ∂circleProb.prod circleProb)≤
      ENNReal.ofReal (2*Real.sqrt (2*δ)+(3/(s*δ))^2):=by
  rw [lintegral_prod_symm _ (((pairRadial_measurable s w).norm.pow_const 2).ennreal_ofReal.aemeasurable)]
  refine (lintegral_mono (g:=fun _:Circle=>ENNReal.ofReal (2*Real.sqrt (2*δ)+(3/(s*δ))^2)) fun y=>?_).trans_eq ?_
  · let A:Set Circle:={z|abs (((z:ℂ)*w).re-((y:ℂ)*w).re)≤δ}
    have hA:MeasurableSet A:=measurableSet_le ((angularProjection_measurable w).sub measurable_const).abs measurable_const
    have hAM:circleProb A≤ ENNReal.ofReal (2*Real.sqrt (2*δ)):=actual_circle_pair_small w hw y hδ.le
    have hPoint:∀z:Circle,ENNReal.ofReal (‖pairRadial s w (z,y)‖^2)≤
        A.indicator (fun _=>1:Circle→ℝ≥0∞) z + ENNReal.ofReal ((3/(s*δ))^2):=by
      intro z
      by_cases hz:z∈A
      · rw [Set.indicator_of_mem hz]
        apply le_trans _ le_self_add
        have hn:‖pairRadial s w (z,y)‖≤1:=radialOscillation_uniform _
        exact ENNReal.ofReal_le_one.mpr (by simpa using (pow_le_pow_left₀ (norm_nonneg _) hn 2))
      · rw [Set.indicator_of_notMem hz,zero_add]
        have hZ:δ < abs (((z:ℂ)*w).re-((y:ℂ)*w).re):=lt_of_not_ge hz
        have hr:=radialOscillation_decay (s*(((z:ℂ)*w).re-((y:ℂ)*w).re))
        rw [abs_mul,abs_of_pos hs] at hr
        have hN:‖pairRadial s w (z,y)‖≤3/(s*δ):=
          (le_div_iff₀ (mul_pos hs hδ)).2 (by
            calc
              _=s*δ*‖pairRadial s w (z,y)‖:=by ring
              _≤ s*abs (((z:ℂ)*w).re-((y:ℂ)*w).re)*‖pairRadial s w (z,y)‖:=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hZ.le hs.le) (norm_nonneg _)
              _≤3:=hr)
        exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) hN 2)
    refine (lintegral_mono hPoint).trans ?_
    rw [lintegral_add_left (measurable_const.indicator hA),lintegral_indicator hA]
    simp only [lintegral_const,one_mul,Measure.restrict_apply_univ,measure_univ,mul_one]
    exact (add_le_add_left hAM _).trans_eq (ENNReal.ofReal_add (by positivity) (sq_nonneg _)).symm
  · simp
theorem actual_pair_radial_square {s:ℝ}(hs:1≤ s)(w:ℂ)(hw:‖w‖=1):
    (∫⁻p,ENNReal.ofReal (‖pairRadial s w p‖^2) ∂circleProb.prod circleProb)≤
      ENNReal.ofReal (12*s^(-1/4:ℝ)):=by
  have hs0:0<s:=zero_lt_one.trans_le hs
  let δ:=s^(-1/2:ℝ)
  have hδ:0<δ:=Real.rpow_pos_of_pos hs0 _
  refine (actual_pair_radial_square_split hs0 hδ w hw).trans (ENNReal.ofReal_le_ofReal ?_)
  have hSq:Real.sqrt (2*δ)=Real.sqrt 2*s^(-1/4:ℝ):=by
    rw [Real.sqrt_mul (by norm_num:0≤(2:ℝ)),Real.sqrt_eq_rpow]
    have he:Real.sqrt δ=s^(-1/4:ℝ):=by
      unfold δ
      rw [Real.sqrt_eq_rpow,←Real.rpow_mul hs0.le]
      congr 1
      ring
    rw [he]
  have hProd:s*δ=s^(1/2:ℝ):=by unfold δ;nth_rw 1 [←Real.rpow_one s];rw [←Real.rpow_add hs0];congr 1;ring
  have hE:(3/(s*δ))^2=9*s^(-1:ℝ):=by
    rw [hProd,div_pow,←Real.rpow_natCast (s^(1/2:ℝ)) 2,←Real.rpow_mul hs0.le,div_eq_mul_inv,←Real.rpow_neg hs0.le]
    congr 2 <;> norm_num
  have hSmall:s^(-1:ℝ)≤ s^(-1/4:ℝ):=Real.rpow_le_rpow_of_exponent_le hs (by norm_num)
  have hRoot:2*Real.sqrt 2≤3:=by nlinarith [Real.sq_sqrt (by norm_num:0≤(2:ℝ)),Real.sqrt_nonneg 2]
  rw [hSq,hE]
  nlinarith only [mul_le_mul_of_nonneg_right hRoot (Real.rpow_nonneg hs0.le (-1/4)),
    mul_le_mul_of_nonneg_left hSmall (by norm_num:0≤(9:ℝ))]
end
end R324

end

/-! ## R324.ActualProjectedPhaseEnergy -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Complex Real
open scoped ENNReal NNReal Topology Classical ComplexConjugate Interval
noncomputable section
set_option maxHeartbeats 2400000

def phaseEnergy (K:Circle→ℂ)(s:ℝ)(w:ℂ):ℝ:=
  ∫t in Ioc (1:ℝ) 2,t⁻¹*‖projectedPhaseAverage K s w t‖^2

lemma phaseEnergy_nonneg (K:Circle→ℂ)(s:ℝ)(w:ℂ):0≤ phaseEnergy K s w:=by
  unfold phaseEnergy
  apply integral_nonneg_of_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  exact mul_nonneg (inv_nonneg.mpr (zero_lt_one.trans ht.1).le) (sq_nonneg _)

/-- Exact square energy bounds, with positive probability interval, using
actual mean cancellation rather than a surrogate pointwise frequency model. -/
lemma phaseEnergy_bound {K:Circle→ℂ}(hK:Integrable K circleProb)(s:ℝ)(w:ℂ):
    phaseEnergy K s w≤(∫z,‖K z‖ ∂circleProb)^2:=by
  let η:Measure ℝ:=volume.restrict (Ioc (1:ℝ) 2)
  haveI:IsProbabilityMeasure η:=radialIntervalProbability
  let a:=∫z,‖K z‖ ∂circleProb
  have hP:Measurable (fun t:ℝ=>t⁻¹*‖projectedPhaseAverage K s w t‖^2):=
    measurable_id.inv.mul (((projectedPhaseAverage_measurable hK s w).norm).pow_const _)
  have hPoint:∀ᵐt∂η,0≤ t⁻¹*‖projectedPhaseAverage K s w t‖^2 ∧
      t⁻¹*‖projectedPhaseAverage K s w t‖^2≤ a^2:=by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have hT:0<t:=zero_lt_one.trans ht.1
    refine ⟨by positivity,?_⟩
    exact (mul_le_of_le_one_left (sq_nonneg _) (inv_le_one_of_one_le₀ ht.1.le)).trans
      (pow_le_pow_left₀ (norm_nonneg _) (projectedPhaseAverage_bound s w t) 2)
  have hI:Integrable (fun t:ℝ=>t⁻¹*‖projectedPhaseAverage K s w t‖^2) η:=
    (integrable_const (a^2)).mono' hP.aestronglyMeasurable (hPoint.mono fun t ht=>by rw [Real.norm_eq_abs,abs_of_nonneg ht.1];exact ht.2)
  exact (integral_mono_ae hI (integrable_const _) (hPoint.mono fun _ ht=>ht.2)).trans_eq (by simp [a])

lemma phaseEnergy_low {K:Circle→ℂ}(hK:Integrable K circleProb)(hZero:∫z,K z ∂circleProb=0)
    (s:ℝ)(w:ℂ)(hw:‖w‖=1):
    phaseEnergy K s w≤(2*abs s*(∫z,‖K z‖ ∂circleProb))^2:=by
  let η:Measure ℝ:=volume.restrict (Ioc (1:ℝ) 2)
  haveI:IsProbabilityMeasure η:=radialIntervalProbability
  let a:=∫z,‖K z‖ ∂circleProb
  have ha:0≤ a:=integral_nonneg fun _=>norm_nonneg _
  have hP:Measurable (fun t:ℝ=>t⁻¹*‖projectedPhaseAverage K s w t‖^2):=
    measurable_id.inv.mul (((projectedPhaseAverage_measurable hK s w).norm).pow_const _)
  have hPoint:∀ᵐt∂η,0≤ t⁻¹*‖projectedPhaseAverage K s w t‖^2 ∧
      t⁻¹*‖projectedPhaseAverage K s w t‖^2≤(2*abs s*a)^2:=by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have hT:0<t:=zero_lt_one.trans ht.1
    refine ⟨by positivity,?_⟩
    apply (mul_le_of_le_one_left (sq_nonneg _) (inv_le_one_of_one_le₀ ht.1.le)).trans
    apply pow_le_pow_left₀ (norm_nonneg _) _ 2
    have hh:=projectedPhaseAverage_cancel hK hZero s t w hw
    rw [abs_of_pos hT] at hh
    exact hh.trans (by nlinarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht.2 (abs_nonneg s)) ha])
  have hI:Integrable (fun t:ℝ=>t⁻¹*‖projectedPhaseAverage K s w t‖^2) η:=
    (integrable_const ((2*abs s*a)^2)).mono' hP.aestronglyMeasurable (hPoint.mono fun t ht=>by rw [Real.norm_eq_abs,abs_of_nonneg ht.1];exact ht.2)
  exact (integral_mono_ae hI (integrable_const _) (hPoint.mono fun _ ht=>ht.2)).trans_eq (by simp [a])

theorem phaseEnergy_high {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    {s:ℝ}(hs:1≤ s)(w:ℂ)(hw:‖w‖=1):
    ENNReal.ofReal (phaseEnergy K s w)≤
      (∫⁻z,ENNReal.ofReal (‖K z‖^2) ∂circleProb)*(ENNReal.ofReal (12*s^(-1/4:ℝ)))^(1/2:ℝ):=by
  let μ:=circleProb.prod circleProb
  let F:Circle×Circle→ℝ≥0∞:=fun p=>ENNReal.ofReal ‖K p.1‖*ENNReal.ofReal ‖K p.2‖
  let G:Circle×Circle→ℝ≥0∞:=fun p=>ENNReal.ofReal ‖pairRadial s w p‖
  let B:ℝ≥0∞:=∫⁻z,ENNReal.ofReal (‖K z‖^2) ∂circleProb
  have hF:Measurable F:=((hmK.norm.ennreal_ofReal.comp measurable_fst).mul (hmK.norm.ennreal_ofReal.comp measurable_snd))
  have hG:Measurable G:=(pairRadial_measurable s w).norm.ennreal_ofReal
  have h1:ENNReal.ofReal (phaseEnergy K s w)≤∫⁻p,F p*G p ∂μ:=by
    unfold phaseEnergy
    rw [actual_angular_radial_correlation K hmK hK s w]
    refine (ENNReal.ofReal_le_ofReal (Complex.re_le_norm _)).trans ?_
    rw [ofReal_norm]
    refine (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono fun p=>?_)
    rw [←ofReal_norm,norm_mul,norm_mul,Complex.norm_conj,
      ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (norm_nonneg _)]
    rfl
  have hHolder:=ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two hF.aemeasurable hG.aemeasurable
  have hF2:∀p,F p^(2:ℝ)=ENNReal.ofReal (‖K p.1‖^2)*ENNReal.ofReal (‖K p.2‖^2):=by
    intro p
    unfold F
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num),
      ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num)]
    norm_cast
  have hG2:∀p,G p^(2:ℝ)=ENNReal.ofReal (‖pairRadial s w p‖^2):=by
    intro p
    unfold G
    rw [ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num)]
    norm_cast
  have hB:(∫⁻p,F p^(2:ℝ) ∂μ)=B^2:=by
    simp_rw [hF2]
    let b:Circle→ℝ≥0∞:=fun z=>ENNReal.ofReal (‖K z‖^2)
    have hbm:Measurable b:=hmK.norm.pow_const 2 |>.ennreal_ofReal
    have hbm2:Measurable (fun p:Circle×Circle=>b p.1*b p.2):=
      (hbm.comp measurable_fst).mul (hbm.comp measurable_snd)
    change (∫⁻p,b p.1*b p.2 ∂circleProb.prod circleProb)=_
    rw [lintegral_prod _ hbm2.aemeasurable]
    simp_rw [lintegral_const_mul _ hbm]
    change (∫⁻x,b x*B ∂circleProb)=B^2
    rw [lintegral_mul_const _ hbm,pow_two]
  have hBE:(B^2)^(1/2:ℝ)=B:=by
    rw [←ENNReal.rpow_natCast,←ENNReal.rpow_mul]
    norm_num
  rw [hB,hBE] at hHolder
  simp_rw [hG2] at hHolder
  exact h1.trans (hHolder.trans (mul_le_mul_right (ENNReal.rpow_le_rpow (actual_pair_radial_square hs w hw) (by norm_num:0≤(1/2:ℝ))) _))
end
end R324

end

/-! ## R324.ActualDyadicMiddleBudget -/

@[expose] public section
namespace R324
open Finset Set Filter
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 1600000

lemma dyadic_low_sum (a:ℤ→ℝ≥0∞)(S:Finset ℤ)(k:ℤ)(A:ℝ≥0∞)
    (hL:∀j,j<k→a j≤ A*((2:ℝ≥0∞)⁻¹)^((k-j-1).toNat)):
    ∑j∈S.filter (fun j=>j<k),a j≤2*A:=by
  let b:ℤ→ℝ≥0∞:=fun j=>if j<k then a j else 0
  have h:=dyadic_two_tail_sum b (S.filter (fun j=>j<k)) k A 0 0
    (fun j hj=>by simpa [b,hj] using hL j hj)
    (fun j hj=>by simp [b,not_lt_of_ge hj])
  have he:∑j∈S.filter (fun j=>j<k),b j=∑j∈S.filter (fun j=>j<k),a j:=
    Finset.sum_congr rfl (fun j hj=>by simp [b,(Finset.mem_filter.mp hj).2])
  rw [he,zero_mul,add_zero] at h
  exact h

lemma dyadic_high_sum (a:ℤ→ℝ≥0∞)(S:Finset ℤ)(k:ℤ)(A q:ℝ≥0∞)
    (hR:∀j,k≤ j→a j≤ A*q^((j-k).toNat)):
    ∑j∈S.filter (fun j=>¬j<k),a j≤ A*(1-q)⁻¹:=by
  let b:ℤ→ℝ≥0∞:=fun j=>if k≤ j then a j else 0
  have h:=dyadic_two_tail_sum b (S.filter (fun j=>¬j<k)) k 0 A q
    (fun j hj=>by simp [b,not_le_of_gt hj])
    (fun j hj=>by simpa [b,hj] using hR j hj)
  have he:∑j∈S.filter (fun j=>¬j<k),b j=∑j∈S.filter (fun j=>¬j<k),a j:=
    Finset.sum_congr rfl (fun j hj=>by simp [b,le_of_not_gt (Finset.mem_filter.mp hj).2])
  rw [he,mul_zero,zero_add] at h
  exact h

/-- Exact low / finite middle / high decomposition. Every unit of
logarithmic scale width is charged once, regardless of actual finite
sample set. -/
theorem dyadic_middle_budget (a:ℤ→ℝ≥0∞)(S:Finset ℤ)(k:ℤ)(H:ℕ)(A q:ℝ≥0∞)
    (hL:∀j,j<k→a j≤ A*((2:ℝ≥0∞)⁻¹)^((k-j-1).toNat))
    (hM:∀j,k≤ j→j<k+(H:ℤ)→a j≤ A)
    (hR:∀j,k+(H:ℤ)≤ j→a j≤ A*q^((j-k-(H:ℤ)).toNat)):
    ∑j∈S,a j≤2*A+(H:ℝ≥0∞)*A+A*(1-q)⁻¹:=by
  let L:=S.filter (fun j=>j<k)
  let T:=S.filter (fun j=>¬j<k)
  let M:=T.filter (fun j=>j<k+(H:ℤ))
  let R:=T.filter (fun j=>¬j<k+(H:ℤ))
  have h1:(∑j∈L,a j)+(∑j∈T,a j)=∑j∈S,a j:=Finset.sum_filter_add_sum_filter_not S _ a
  have h2:(∑j∈M,a j)+(∑j∈R,a j)=∑j∈T,a j:=Finset.sum_filter_add_sum_filter_not T _ a
  have hL1:(∑j∈L,a j)≤2*A:=dyadic_low_sum a S k A hL
  have hR1:(∑j∈R,a j)≤ A*(1-q)⁻¹:=dyadic_high_sum a T (k+H) A q
    (fun j hj=>by simpa only [sub_sub] using hR j hj)
  have hMC:M.card≤ H:=by
    have hSub:M⊆Finset.Ico k (k+(H:ℤ)):=by
      intro j hj
      exact Finset.mem_Ico.mpr ⟨le_of_not_gt (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).2,(Finset.mem_filter.mp hj).2⟩
    exact (Finset.card_le_card hSub).trans_eq (by rw [Int.card_Ico];omega)
  have hM1:(∑j∈M,a j)≤(H:ℝ≥0∞)*A:=by
    refine (Finset.sum_le_sum (g:=fun _=>A) (fun j hj=>
      hM j (le_of_not_gt (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).2) (Finset.mem_filter.mp hj).2)).trans ?_
    rw [Finset.sum_const,nsmul_eq_mul]
    exact mul_le_mul_left (by exact_mod_cast hMC) _
  rw [←h1,←h2,←add_assoc]
  exact add_le_add (add_le_add hL1 hM1) hR1
end
end R324

end

/-! ## R324.ActualAnnularAtomBudget -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Complex Real Finset
open scoped ENNReal NNReal Topology Classical ComplexConjugate RealInnerProductSpace FourierTransform BigOperators
noncomputable section
set_option maxHeartbeats 2300000

lemma annularSymbol_uniform {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    {R:ℝ}{ξ:Plane}(hξ:0<‖ξ‖):
    ENNReal.ofReal ‖actualAnnularSymbol K R ξ‖≤ annularL1 K:=by
  rw [annularSymbol_angular_eq hmK hK R ξ hξ]
  unfold annularL1 angularAnnulusMultiplier
  apply ENNReal.ofReal_le_ofReal
  refine (norm_integral_le_integral_norm _).trans ?_
  apply integral_mono (angularAnnulusMultiplier_integrable hK _ _).norm hK.norm
  intro z
  change ‖K z*radialOscillation _‖≤‖K z‖
  rw [norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (radialOscillation_uniform _)

lemma annularSymbol_relative_low {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (hZero:(∫z,K z ∂circleProb)=0){ξ:Plane}(hξ:0<‖ξ‖){k j:ℤ}
    (hk:((2:ℝ)^k)*(2*π*‖ξ‖)<2)(hj:j<k):
    ENNReal.ofReal ‖actualAnnularSymbol K ((2:ℝ)^j) ξ‖≤ annularL1 K*((2:ℝ≥0∞)⁻¹)^((k-j-1).toNat):=by
  have hL:=annularSymbol_low hmK hK hZero (R:=(2:ℝ)^j) (by positivity) hξ
  let ρ:ℝ:=2*π*‖ξ‖
  let n:ℕ:=(k-j-1).toNat
  have hn:(n:ℤ)=k-j-1:=Int.toNat_of_nonneg (by omega)
  have hjk:j=k-1-(n:ℤ):=by omega
  have he:(2:ℝ)^j*ρ=(2:ℝ)^k*ρ*((2:ℝ)⁻¹^n)/2:=by
    rw [hjk,zpow_sub₀ (by norm_num:(2:ℝ)≠0),zpow_sub₀ (by norm_num:(2:ℝ)≠0),zpow_one,zpow_natCast,inv_pow]
    field_simp
    <;> ring
  have hPos:0≤(2:ℝ)⁻¹^n:=by positivity
  have hk':((2:ℝ)^k)*ρ<2:=hk
  have hNum:2*π*(2:ℝ)^j*‖ξ‖≤(2:ℝ)⁻¹^n:=by
    calc
      _=(2:ℝ)^j*ρ:=by unfold ρ;ring
      _=_:=he
      _≤_:=by nlinarith only [mul_le_mul_of_nonneg_right hk'.le hPos]
  refine (ENNReal.ofReal_le_ofReal hL).trans ?_
  rw [ENNReal.ofReal_mul (by positivity),annularL1,mul_comm]
  apply mul_le_mul_right
  have hh:=ENNReal.ofReal_le_ofReal hNum
  rwa [ENNReal.ofReal_pow (by positivity),ENNReal.ofReal_inv_of_pos (by norm_num:0<(2:ℝ)),ENNReal.ofReal_ofNat] at hh

lemma annularSymbol_relative_high {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    {ξ:Plane}(hξ:0<‖ξ‖){k j:ℤ}
    (hk:1≤((2:ℝ)^k)*(2*π*‖ξ‖))(hj:k≤ j):
    ENNReal.ofReal ‖actualAnnularSymbol K ((2:ℝ)^j) ξ‖≤ annularL2 K*annularHighRatio^((j-k).toNat):=by
  let ρ:ℝ:=2*π*‖ξ‖
  let n:ℕ:=(j-k).toNat
  have hn:(n:ℤ)=j-k:=Int.toNat_of_nonneg (sub_nonneg.mpr hj)
  have hjk:j=k+(n:ℤ):=by omega
  have hF:2*π*(2:ℝ)^j*‖ξ‖≥(2:ℝ)^n:=by
    calc
      (2:ℝ)^n≤(2:ℝ)^k*ρ*(2:ℝ)^n:=le_mul_of_one_le_left (by positivity) hk
      _=(2:ℝ)^j*ρ:=by rw [hjk,zpow_add₀ (by norm_num:(2:ℝ)≠0),zpow_natCast];ring
      _=_:=by unfold ρ;ring
  have hS:1≤2*π*(2:ℝ)^j*‖ξ‖:=(one_le_pow₀ (by norm_num:1≤(2:ℝ))).trans hF
  refine (annularSymbol_high hmK hK (R:=(2:ℝ)^j) hξ hS).trans ?_
  have he:(10*(2*π*(2:ℝ)^j*‖ξ‖)^(-2/3:ℝ))^(1/2:ℝ)≤ Real.sqrt 10*((2:ℝ)^(-1/3:ℝ))^n:=by
    rw [Real.mul_rpow (by norm_num:0≤(10:ℝ)) (by positivity),Real.sqrt_eq_rpow,←Real.rpow_mul (by positivity)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hh:=Real.rpow_le_rpow_of_nonpos (by positivity:0<(2:ℝ)^n) hF (by norm_num: -2/3*(1/2:ℝ)≤0)
    rw [←Real.rpow_natCast_mul (by norm_num:0≤(2:ℝ)) n, mul_comm (n:ℝ),Real.rpow_mul (by norm_num:0≤(2:ℝ)),Real.rpow_natCast] at hh
    norm_num at hh ⊢
    exact hh
  rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num)]
  unfold annularL2 annularHighRatio
  have hP:ENNReal.ofReal (Real.sqrt 10)*ENNReal.ofReal ((2:ℝ)^(-1/3:ℝ))^n=
      ENNReal.ofReal (Real.sqrt 10*((2:ℝ)^(-1/3:ℝ))^n):=by
    rw [←ENNReal.ofReal_pow (by positivity),←ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
  have hh:ENNReal.ofReal ((10*(2*π*(2:ℝ)^j*‖ξ‖)^(-2/3:ℝ))^(1/2:ℝ))≤
      ENNReal.ofReal (Real.sqrt 10)*ENNReal.ofReal ((2:ℝ)^(-1/3:ℝ))^n:=
    (ENNReal.ofReal_le_ofReal he).trans_eq hP.symm
  exact (mul_le_mul_right hh _).trans_eq (mul_assoc _ _ _).symm

lemma annular_ratio_cancel (m:ℕ):
    (2:ℝ≥0∞)^m*annularHighRatio^(3*m)=1:=by
  unfold annularHighRatio
  rw [←ENNReal.ofReal_pow (by positivity),←ENNReal.ofReal_ofNat (n:=2),←ENNReal.ofReal_pow (by norm_num),←ENNReal.ofReal_mul (by positivity)]
  have he:((2:ℝ)^(-1/3:ℝ))^(3*m)=(2:ℝ)^(-(m:ℝ)):=by
    rw [←Real.rpow_natCast ((2:ℝ)^(-1/3:ℝ)) (3*m),←Real.rpow_mul (by norm_num:0≤(2:ℝ))]
    congr 1
    push_cast
    ring
  rw [he,Real.rpow_neg (by norm_num:0≤(2:ℝ)),Real.rpow_natCast,mul_inv_cancel₀ (by positivity),ENNReal.ofReal_one]

/-- Actual logarithmic in angular atom L2/L1 ratio dyadic annular sum.
No angular normalization/level-density premise except the explicit atom
cost ratio. This is the correct key logarithmic LlogL summability gate. -/
theorem actual_annular_atom_log_budget {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (hZero:(∫z,K z ∂circleProb)=0)(S:Finset ℤ)(ξ:Plane)(m:ℕ)
    (hAtom:annularL2 K≤(2:ℝ≥0∞)^m*annularL1 K):
    ∑j∈S,ENNReal.ofReal ‖actualAnnularSymbol K ((2:ℝ)^j) ξ‖≤
      2*annularL1 K+((3*m:ℕ):ℝ≥0∞)*annularL1 K+annularL1 K*(1-annularHighRatio)⁻¹:=by
  by_cases hξ:ξ=0
  · subst ξ
    simp [annularSymbol_at_zero hmK hK hZero]
  have hξpos:0<‖ξ‖:=norm_pos_iff.mpr hξ
  obtain ⟨k,hk1,hk2⟩:=dyadicFrequency_base (2*π*‖ξ‖) (by positivity)
  apply dyadic_middle_budget (k:=k)
  · exact fun j hj=>annularSymbol_relative_low hmK hK hZero hξpos hk2 hj
  · exact fun j _ _=>annularSymbol_uniform hmK hK hξpos
  · intro j hj
    have hjk:k≤ j:=by omega
    have he:(j-k).toNat=3*m+(j-k-((3*m:ℕ):ℤ)).toNat:=by omega
    calc
      _≤ annularL2 K*annularHighRatio^((j-k).toNat):=annularSymbol_relative_high hmK hK hξpos hk1 hjk
      _≤((2:ℝ≥0∞)^m*annularL1 K)*annularHighRatio^((j-k).toNat):=mul_le_mul_left hAtom _
      _=annularL1 K*annularHighRatio^((j-k-((3*m:ℕ):ℤ)).toNat):=by
        rw [he,pow_add,show ((2:ℝ≥0∞)^m*annularL1 K)*(annularHighRatio^(3*m)*annularHighRatio^((j-k-((3*m:ℕ):ℤ)).toNat))=
          ((2:ℝ≥0∞)^m*annularHighRatio^(3*m))*annularL1 K*annularHighRatio^((j-k-((3*m:ℕ):ℤ)).toNat) by ac_rfl,
          annular_ratio_cancel,one_mul]
end
end R324

end

/-! ## R324.ActualDyadicFrequencyBounds -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Complex Real Finset
open scoped ENNReal NNReal Topology Classical ComplexConjugate RealInnerProductSpace FourierTransform BigOperators
noncomputable section
set_option maxHeartbeats 1400000
lemma relativeFrequency_low {ρ:ℝ}{k j:ℤ}(hρ:0<ρ)(hk:((2:ℝ)^k)*ρ<2)(hj:j<k):
    (2:ℝ)^j*ρ≤(2:ℝ)⁻¹^((k-j-1).toNat):=by
  let n:ℕ:=(k-j-1).toNat
  have hn:(n:ℤ)=k-j-1:=Int.toNat_of_nonneg (by omega)
  have hjk:j=k-1-(n:ℤ):=by omega
  have he:(2:ℝ)^j*ρ=(2:ℝ)^k*ρ*((2:ℝ)⁻¹^n)/2:=by
    rw [hjk,zpow_sub₀ (by norm_num:(2:ℝ)≠0),zpow_sub₀ (by norm_num:(2:ℝ)≠0),zpow_one,zpow_natCast,inv_pow]
    field_simp
    <;> ring
  rw [he]
  nlinarith only [mul_le_mul_of_nonneg_right hk.le (show 0≤(2:ℝ)⁻¹^n by positivity)]
lemma relativeFrequency_high {ρ:ℝ}{k j:ℤ}(hk:1≤((2:ℝ)^k)*ρ)(hj:k≤ j):
    (2:ℝ)^((j-k).toNat)≤(2:ℝ)^j*ρ:=by
  let n:ℕ:=(j-k).toNat
  have hn:(n:ℤ)=j-k:=Int.toNat_of_nonneg (sub_nonneg.mpr hj)
  have hjk:j=k+(n:ℤ):=by omega
  calc
    (2:ℝ)^n≤(2:ℝ)^k*ρ*(2:ℝ)^n:=le_mul_of_one_le_left (by positivity) hk
    _=(2:ℝ)^j*ρ:=by rw [hjk,zpow_add₀ (by norm_num:(2:ℝ)≠0),zpow_natCast];ring
end
end R324

end

/-! ## R324.ActualCircularEnergySymbol -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Complex Real Finset
open scoped ENNReal NNReal Topology Classical ComplexConjugate RealInnerProductSpace FourierTransform BigOperators
noncomputable section
set_option maxHeartbeats 2200000

def circularEnergySymbol (K:Circle→ℂ)(R:ℝ)(ξ:Plane):ℝ:=∫t in Ioc (1:ℝ) 2,t⁻¹*‖circularSymbol K (R*t) ξ‖^2
lemma circularEnergySymbol_at_zero {K:Circle→ℂ}(hZero:∫z,K z ∂circleProb=0)(R:ℝ):circularEnergySymbol K R 0=0:=by
  unfold circularEnergySymbol
  simp [circularSymbol_at_zero,hZero]
lemma circularEnergySymbol_phase_eq (K:Circle→ℂ)(R:ℝ)(ξ:Plane)(hξ:0<‖ξ‖):
    circularEnergySymbol K R ξ=phaseEnergy K (2*π*R*‖ξ‖) (-conj (planeComplex ξ)/(‖ξ‖:ℂ)):=by
  unfold circularEnergySymbol phaseEnergy
  simp_rw [circularSymbol_phase_eq K R _ ξ hξ]
def circularEnergyL1 (K:Circle→ℂ):ℝ≥0∞:=4*(annularL1 K)^2
def circularEnergyL2 (K:Circle→ℂ):ℝ≥0∞:=(∫⁻z,ENNReal.ofReal (‖K z‖^2) ∂circleProb)*ENNReal.ofReal (Real.sqrt 12)
def circularEnergyRatio:ℝ≥0∞:=ENNReal.ofReal ((2:ℝ)^(-1/8:ℝ))
lemma circularEnergyRatio_lt_one:circularEnergyRatio<1:=by
  unfold circularEnergyRatio
  exact ENNReal.ofReal_lt_one.mpr (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num))

lemma circularEnergy_relative_low {K:Circle→ℂ}(hK:Integrable K circleProb)
    (hZero:∫z,K z ∂circleProb=0){ξ:Plane}(hξ:0<‖ξ‖){k j:ℤ}
    (hk:((2:ℝ)^k)*(2*π*‖ξ‖)<2)(hj:j<k):
    ENNReal.ofReal (circularEnergySymbol K ((2:ℝ)^j) ξ)≤ circularEnergyL1 K*((2:ℝ≥0∞)⁻¹)^((k-j-1).toNat):=by
  rw [circularEnergySymbol_phase_eq _ _ _ hξ]
  let s:ℝ:=2*π*(2:ℝ)^j*‖ξ‖
  have hs:0<s:=by unfold s;positivity
  have hS:s≤(2:ℝ)⁻¹^((k-j-1).toNat):=by
    unfold s
    rw [show 2*π*(2:ℝ)^j*‖ξ‖=(2:ℝ)^j*(2*π*‖ξ‖) by ring]
    exact relativeFrequency_low (by positivity) hk hj
  have hS1:s≤1:=hS.trans (pow_le_one₀ (by positivity) (by norm_num))
  have hC:=phaseEnergy_low hK hZero s _ (normalizedPlaneDirection_norm hξ)
  rw [abs_of_pos hs] at hC
  refine (ENNReal.ofReal_le_ofReal hC).trans ?_
  have hA:0≤∫z,‖K z‖ ∂circleProb:=integral_nonneg fun _=>norm_nonneg _
  have hE:(2*s*(∫z,‖K z‖ ∂circleProb))^2≤4*(∫z,‖K z‖ ∂circleProb)^2*(2:ℝ)⁻¹^((k-j-1).toNat):=by
    have hh:s^2≤(2:ℝ)⁻¹^((k-j-1).toNat):=(by nlinarith only [mul_le_mul_of_nonneg_left hS1 hs.le,hS])
    nlinarith only [mul_le_mul_of_nonneg_left hh (show 0≤4*(∫z,‖K z‖ ∂circleProb)^2 by positivity)]
  refine (ENNReal.ofReal_le_ofReal hE).trans_eq ?_
  rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (by norm_num:0≤(4:ℝ)),ENNReal.ofReal_ofNat,
    ENNReal.ofReal_pow hA,ENNReal.ofReal_pow (by positivity),ENNReal.ofReal_inv_of_pos (by norm_num:0<(2:ℝ)),ENNReal.ofReal_ofNat]
  rfl

lemma circularEnergy_relative_high {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    {ξ:Plane}(hξ:0<‖ξ‖){k j:ℤ}(hk:1≤((2:ℝ)^k)*(2*π*‖ξ‖))(hj:k≤ j):
    ENNReal.ofReal (circularEnergySymbol K ((2:ℝ)^j) ξ)≤ circularEnergyL2 K*circularEnergyRatio^((j-k).toNat):=by
  rw [circularEnergySymbol_phase_eq _ _ _ hξ]
  let s:ℝ:=2*π*(2:ℝ)^j*‖ξ‖
  let n:ℕ:=(j-k).toNat
  have hs:0<s:=by unfold s;positivity
  have hF:(2:ℝ)^n≤ s:=by
    unfold s n
    rw [show 2*π*(2:ℝ)^j*‖ξ‖=(2:ℝ)^j*(2*π*‖ξ‖) by ring]
    exact relativeFrequency_high hk hj
  have hS:1≤ s:=(one_le_pow₀ (by norm_num:1≤(2:ℝ))).trans hF
  refine (phaseEnergy_high hmK hK hS _ (normalizedPlaneDirection_norm hξ)).trans ?_
  have he:(12*s^(-1/4:ℝ))^(1/2:ℝ)≤ Real.sqrt 12*((2:ℝ)^(-1/8:ℝ))^n:=by
    rw [Real.mul_rpow (by norm_num:0≤(12:ℝ)) (by positivity),Real.sqrt_eq_rpow,←Real.rpow_mul hs.le]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hh:=Real.rpow_le_rpow_of_nonpos (by positivity:0<(2:ℝ)^n) hF (by norm_num: -1/4*(1/2:ℝ)≤0)
    rw [←Real.rpow_natCast_mul (by norm_num:0≤(2:ℝ)) n,mul_comm (n:ℝ),Real.rpow_mul (by norm_num:0≤(2:ℝ)),Real.rpow_natCast] at hh
    norm_num at hh ⊢
    exact hh
  rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num)]
  unfold circularEnergyL2 circularEnergyRatio
  have hh:ENNReal.ofReal ((12*s^(-1/4:ℝ))^(1/2:ℝ))≤ ENNReal.ofReal (Real.sqrt 12)*ENNReal.ofReal ((2:ℝ)^(-1/8:ℝ))^n:=by
    rw [←ENNReal.ofReal_pow (by positivity),←ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
    exact ENNReal.ofReal_le_ofReal he
  exact (mul_le_mul_right hh _).trans_eq (mul_assoc _ _ _).symm
end
end R324

end

/-! ## R324.ActualCircularEnergyBudget -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Complex Real Finset
open scoped ENNReal NNReal Topology Classical ComplexConjugate RealInnerProductSpace FourierTransform BigOperators
noncomputable section
set_option maxHeartbeats 1600000

lemma circularEnergy_uniform {K:Circle→ℂ}(hK:Integrable K circleProb){R:ℝ}{ξ:Plane}(hξ:0<‖ξ‖):
    ENNReal.ofReal (circularEnergySymbol K R ξ)≤ circularEnergyL1 K:=by
  rw [circularEnergySymbol_phase_eq _ _ _ hξ]
  refine (ENNReal.ofReal_le_ofReal (phaseEnergy_bound hK _ _)).trans ?_
  unfold circularEnergyL1 annularL1
  rw [ENNReal.ofReal_pow (integral_nonneg fun _=>norm_nonneg _)]
  exact le_mul_of_one_le_left' (by norm_num)

lemma circularEnergy_ratio_cancel (m:ℕ):
    (2:ℝ≥0∞)^m*circularEnergyRatio^(8*m)=1:=by
  unfold circularEnergyRatio
  rw [←ENNReal.ofReal_pow (by positivity),←ENNReal.ofReal_ofNat (n:=2),←ENNReal.ofReal_pow (by norm_num),←ENNReal.ofReal_mul (by positivity)]
  have he:((2:ℝ)^(-1/8:ℝ))^(8*m)=(2:ℝ)^(-(m:ℝ)):=by
    rw [←Real.rpow_natCast ((2:ℝ)^(-1/8:ℝ)) (8*m),←Real.rpow_mul (by norm_num:0≤(2:ℝ))]
    congr 1
    push_cast
    ring
  rw [he,Real.rpow_neg (by norm_num:0≤(2:ℝ)),Real.rpow_natCast,mul_inv_cancel₀ (by positivity),ENNReal.ofReal_one]

theorem actual_circular_energy_sum {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (hZero:∫z,K z ∂circleProb=0)(S:Finset ℤ)(ξ:Plane):
    ∑j∈S,ENNReal.ofReal (circularEnergySymbol K ((2:ℝ)^j) ξ)≤
      2*circularEnergyL1 K+circularEnergyL2 K*(1-circularEnergyRatio)⁻¹:=by
  by_cases hξ:ξ=0
  · subst ξ
    simp [circularEnergySymbol_at_zero hZero]
  have hξpos:0<‖ξ‖:=norm_pos_iff.mpr hξ
  obtain ⟨k,hk1,hk2⟩:=dyadicFrequency_base (2*π*‖ξ‖) (by positivity)
  exact dyadic_two_tail_sum _ S k _ _ _
    (fun j hj=>circularEnergy_relative_low hK hZero hξpos hk2 hj)
    (fun j hj=>circularEnergy_relative_high hmK hK hξpos hk1 hj)

theorem actual_circular_energy_log_budget {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (hZero:∫z,K z ∂circleProb=0)(S:Finset ℤ)(ξ:Plane)(m:ℕ)(A:ℝ≥0∞)
    (hLA:circularEnergyL1 K≤ A)(hAtom:circularEnergyL2 K≤(2:ℝ≥0∞)^m*A):
    ∑j∈S,ENNReal.ofReal (circularEnergySymbol K ((2:ℝ)^j) ξ)≤
      2*A+((8*m:ℕ):ℝ≥0∞)*A+A*(1-circularEnergyRatio)⁻¹:=by
  by_cases hξ:ξ=0
  · subst ξ
    simp [circularEnergySymbol_at_zero hZero]
  have hξpos:0<‖ξ‖:=norm_pos_iff.mpr hξ
  obtain ⟨k,hk1,hk2⟩:=dyadicFrequency_base (2*π*‖ξ‖) (by positivity)
  apply dyadic_middle_budget (k:=k)
  · exact fun j hj=>(circularEnergy_relative_low hK hZero hξpos hk2 hj).trans (mul_le_mul_left hLA _)
  · exact fun j _ _=>(circularEnergy_uniform hK hξpos).trans hLA
  · intro j hj
    have hjk:k≤ j:=by omega
    have he:(j-k).toNat=8*m+(j-k-((8*m:ℕ):ℤ)).toNat:=by omega
    calc
      _≤ circularEnergyL2 K*circularEnergyRatio^((j-k).toNat):=circularEnergy_relative_high hmK hK hξpos hk1 hjk
      _≤((2:ℝ≥0∞)^m*A)*circularEnergyRatio^((j-k).toNat):=mul_le_mul_left hAtom _
      _=A*circularEnergyRatio^((j-k-((8*m:ℕ):ℤ)).toNat):=by
        rw [he,pow_add,show ((2:ℝ≥0∞)^m*A)*(circularEnergyRatio^(8*m)*circularEnergyRatio^((j-k-((8*m:ℕ):ℤ)).toNat))=
          ((2:ℝ≥0∞)^m*circularEnergyRatio^(8*m))*A*circularEnergyRatio^((j-k-((8*m:ℕ):ℤ)).toNat) by ac_rfl,
          circularEnergy_ratio_cancel,one_mul]
end
end R324

end

/-! ## R324.ActualCircularEnergySpatial -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Complex Real Finset
open scoped ENNReal NNReal Topology Classical ComplexConjugate RealInnerProductSpace FourierTransform SchwartzMap BigOperators
noncomputable section
set_option maxHeartbeats 2000000
lemma frequencyCircularEnergy_eq (K:Circle→ℂ)(hmK:Measurable K)(R:ℝ)(ξ:Plane):
    frequencyCircularEnergy K R ξ=ENNReal.ofReal (circularEnergySymbol K R ξ):=by
  unfold frequencyCircularEnergy circularEnergySymbol
  apply radialSquare_eq_ofReal
  · have hP:Measurable (fun t:ℝ=>(R*t,ξ)):=(measurable_const.mul measurable_id).prodMk measurable_const
    let b:ℝ×Plane→ℂ:=fun p=>circularSymbol K p.1 p.2
    let c:ℝ→ℝ×Plane:=fun t=>(R*t,ξ)
    have hc:Measurable c:=hP
    have hb:Measurable b:=circularSymbol_joint_measurable (K:=K) hmK
    have hh:Measurable (b∘c):=hb.comp hc
    simpa only [b,c,Function.comp_def] using hh
  · intro t
    exact shiftMultiplier_bound circleProb ξ
lemma actual_schwartz_fourier_lintegral (f:SchwartzMap Plane ℂ):
    (∫⁻ξ,ENNReal.ofReal (‖𝓕 (f:Plane→ℂ) ξ‖^2))=∫⁻x,ENNReal.ofReal (‖f x‖^2):=by
  have hi:Integrable (fun w=>‖𝓕 (f:Plane→ℂ) w‖):=(schwartz_fourier_integrable f).norm
  have hFi:Integrable (fun w=>‖𝓕 (f:Plane→ℂ) w‖^2):=by
    simpa only [pow_two] using hi.bdd_mul_uniform hi.aestronglyMeasurable
      ⟨_,fun w=>by
        rw [Real.norm_of_nonneg (norm_nonneg _)]
        exact VectorFourier.norm_fourierIntegral_le_integral_norm _ _ _ _ _⟩
  obtain ⟨M,hM⟩:=f.decay' 0 0
  have hcoe : f.toFun = (f : Plane → ℂ) := rfl
  rw [hcoe] at hM
  have hB:∀x,‖f x‖≤ M:=fun x=>by simpa using hM x
  have hf:Integrable (fun x=>‖f x‖^2):=by
    simpa only [pow_two] using f.integrable.norm.bdd_mul_uniform f.integrable.norm.aestronglyMeasurable
      ⟨M,fun x=>by simpa [Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)] using hB x⟩
  rw [←ofReal_integral_eq_lintegral_ofReal hFi (Eventually.of_forall fun _=>sq_nonneg _),
      ←ofReal_integral_eq_lintegral_ofReal hf (Eventually.of_forall fun _=>sq_nonneg _),actual_schwartz_parseval f]

/-- Integrate the exact short-scale derivative-square Fourier bound. -/
theorem actual_circular_spatial_energy_receiver {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (S:Finset ℤ)(f:SchwartzMap Plane ℂ)(B:ℝ≥0∞)
    (hB:∀ξ:Plane,∑j∈S,ENNReal.ofReal (circularEnergySymbol K ((2:ℝ)^j) ξ)≤ B):
    (∫⁻x,∑j∈S,spatialCircularEnergy K ((2:ℝ)^j) f x)≤ B*(∫⁻x,ENNReal.ofReal (‖f x‖^2)):=by
  let E:ℤ→Plane→ℝ≥0∞:=fun j=>spatialCircularEnergy K ((2:ℝ)^j) f
  let W:ℤ→Plane→ℝ≥0∞:=fun j=>frequencyCircularEnergy K ((2:ℝ)^j)
  let F:Plane→ℝ≥0∞:=fun ξ=>ENNReal.ofReal (‖𝓕 (f:Plane→ℂ) ξ‖^2)
  have hE:∀j,Measurable (E j):=fun j=>spatialCircularEnergy_measurable hmK f.continuous.measurable _
  have hW:∀j,Measurable (W j):=fun j=>frequencyCircularEnergy_measurable hmK _
  have hF:Measurable F:=(VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar continuous_inner f.integrable).measurable.norm.pow_const 2 |>.ennreal_ofReal
  change (∫⁻x,∑j∈S,E j x)≤_
  rw [lintegral_finsetSum S (fun j _=>hE j)]
  have hEq:∀j,(∫⁻x,E j x)=∫⁻ξ,W j ξ*F ξ:=fun j=>actual_circular_energy_parseval hmK hK f _
  simp_rw [hEq]
  rw [←lintegral_finsetSum (f:=fun j ξ=>W j ξ*F ξ) S (fun j _=>(hW j).mul hF)]
  have hh:(∫⁻ξ,∑j∈S,W j ξ*F ξ)≤∫⁻ξ,B*F ξ:=by
    apply lintegral_mono
    intro ξ
    change (∑j∈S,W j ξ*F ξ)≤ B*F ξ
    rw [←Finset.sum_mul]
    apply mul_le_mul_left
    unfold W
    simp_rw [frequencyCircularEnergy_eq K hmK]
    exact hB ξ
  exact hh.trans_eq (by rw [lintegral_const_mul _ hF];unfold F;rw [actual_schwartz_fourier_lintegral f])
theorem actual_circular_spatial_energy_log_budget {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (hZero:∫z,K z ∂circleProb=0)(S:Finset ℤ)(f:SchwartzMap Plane ℂ)(m:ℕ)(A:ℝ≥0∞)
    (hLA:circularEnergyL1 K≤ A)(hAtom:circularEnergyL2 K≤(2:ℝ≥0∞)^m*A):
    (∫⁻x,∑j∈S,spatialCircularEnergy K ((2:ℝ)^j) f x)≤
      (2*A+((8*m:ℕ):ℝ≥0∞)*A+A*(1-circularEnergyRatio)⁻¹)*(∫⁻x,ENNReal.ofReal (‖f x‖^2)):=by
  exact actual_circular_spatial_energy_receiver hmK hK S f _ (fun ξ=>actual_circular_energy_log_budget hmK hK hZero S ξ m A hLA hAtom)
end
end R324

end

/-! ## R324.ActualAnnularAtomCost -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Complex Real Finset
open scoped ENNReal NNReal Topology Classical ComplexConjugate RealInnerProductSpace FourierTransform BigOperators
noncomputable section
set_option maxHeartbeats 1500000
theorem actual_annular_atom_log_budget_of_le {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (hZero:(∫z,K z ∂circleProb)=0)(S:Finset ℤ)(ξ:Plane)(m:ℕ)(A:ℝ≥0∞)
    (hLA:annularL1 K≤ A)(hAtom:annularL2 K≤(2:ℝ≥0∞)^m*A):
    ∑j∈S,ENNReal.ofReal ‖actualAnnularSymbol K ((2:ℝ)^j) ξ‖≤
      2*A+((3*m:ℕ):ℝ≥0∞)*A+A*(1-annularHighRatio)⁻¹:=by
  by_cases hξ:ξ=0
  · subst ξ
    simp [annularSymbol_at_zero hmK hK hZero]
  have hξpos:0<‖ξ‖:=norm_pos_iff.mpr hξ
  obtain ⟨k,hk1,hk2⟩:=dyadicFrequency_base (2*π*‖ξ‖) (by positivity)
  apply dyadic_middle_budget (k:=k)
  · exact fun j hj=>(annularSymbol_relative_low hmK hK hZero hξpos hk2 hj).trans (mul_le_mul_left hLA _)
  · exact fun j _ _=>(annularSymbol_uniform hmK hK hξpos).trans hLA
  · intro j hj
    have hjk:k≤ j:=by omega
    have he:(j-k).toNat=3*m+(j-k-((3*m:ℕ):ℤ)).toNat:=by omega
    calc
      _≤ annularL2 K*annularHighRatio^((j-k).toNat):=annularSymbol_relative_high hmK hK hξpos hk1 hjk
      _≤((2:ℝ≥0∞)^m*A)*annularHighRatio^((j-k).toNat):=mul_le_mul_left hAtom _
      _=A*annularHighRatio^((j-k-((3*m:ℕ):ℤ)).toNat):=by
        rw [he,pow_add,show ((2:ℝ≥0∞)^m*A)*(annularHighRatio^(3*m)*annularHighRatio^((j-k-((3*m:ℕ):ℤ)).toNat))=
          ((2:ℝ≥0∞)^m*annularHighRatio^(3*m))*A*annularHighRatio^((j-k-((3*m:ℕ):ℤ)).toNat) by ac_rfl,
          annular_ratio_cancel,one_mul]
end
end R324

end

/-! ## R324.ActualAngularAtom -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Complex Real Finset
open scoped ENNReal NNReal Topology Classical ComplexConjugate BigOperators
noncomputable section
set_option maxHeartbeats 2000000

def angularAtom (K:Circle→ℂ)(E:Set Circle):Circle→ℂ:=
  fun z=>E.indicator K z-∫w,E.indicator K w ∂circleProb

def angularAtomMass (K:Circle→ℂ)(E:Set Circle):ℝ:=
  ∫z,‖E.indicator K z‖ ∂circleProb

lemma angularAtom_measurable {K:Circle→ℂ}{E:Set Circle}(hmK:Measurable K)(hmE:MeasurableSet E):
    Measurable (angularAtom K E):=(hmK.indicator hmE).sub measurable_const
lemma angularAtom_integrable {K:Circle→ℂ}{E:Set Circle}(hK:Integrable K circleProb)(hmE:MeasurableSet E):
    Integrable (angularAtom K E) circleProb:=(hK.indicator hmE).sub (integrable_const _)
lemma angularAtom_zero {K:Circle→ℂ}{E:Set Circle}(hK:Integrable K circleProb)(hmE:MeasurableSet E):
    (∫z,angularAtom K E z ∂circleProb)=0:=by
  unfold angularAtom
  rw [integral_sub (hK.indicator hmE) (integrable_const _)]
  simp
lemma angularAtom_mass_nonneg (K:Circle→ℂ)(E:Set Circle):0≤ angularAtomMass K E:=
  integral_nonneg fun _=>norm_nonneg _
lemma angularAtom_L1 {K:Circle→ℂ}{E:Set Circle}(hK:Integrable K circleProb)(hmE:MeasurableSet E):
    annularL1 (angularAtom K E)≤ ENNReal.ofReal (2*angularAtomMass K E):=by
  unfold annularL1
  apply ENNReal.ofReal_le_ofReal
  have hM:‖∫w,E.indicator K w ∂circleProb‖≤ angularAtomMass K E:=norm_integral_le_integral_norm _
  have hP:∀z,‖angularAtom K E z‖≤‖E.indicator K z‖+angularAtomMass K E:=
    fun z=>(norm_sub_le _ _).trans (add_le_add_right hM _)
  refine (integral_mono (angularAtom_integrable hK hmE).norm ((hK.indicator hmE).norm.add (integrable_const _)) hP).trans_eq ?_
  change (∫x,‖E.indicator K x‖+angularAtomMass K E ∂circleProb)=_
  rw [integral_add (hK.indicator hmE).norm (integrable_const _)]
  simp [angularAtomMass,two_mul]

lemma indicator_angular_sq_integral_le {K:Circle→ℂ}{E:Set Circle}(hmE:MeasurableSet E)
    {M:ℝ}(hM:0 ≤ M)(hBand:∀z∈E,‖K z‖≤ M):
    (∫⁻z,ENNReal.ofReal (‖E.indicator K z‖^2) ∂circleProb)≤ ENNReal.ofReal (M^2)*circleProb E:=by
  have hP:∀z,ENNReal.ofReal (‖E.indicator K z‖^2)≤ E.indicator (fun _=>ENNReal.ofReal (M^2)) z:=by
    intro z
    by_cases hz:z∈E
    · rw [Set.indicator_of_mem hz,Set.indicator_of_mem hz]
      exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) (hBand z hz) 2)
    · rw [Set.indicator_of_notMem hz,Set.indicator_of_notMem hz,norm_zero]
      simp
  exact (lintegral_mono hP).trans_eq (by rw [lintegral_indicator hmE];simp)

lemma angularAtom_mass_upper {K:Circle→ℂ}{E:Set Circle}(hK:Integrable K circleProb)(hmE:MeasurableSet E)
    {M:ℝ}(hM:0 ≤ M)(hBand:∀z∈E,‖K z‖≤ M):
    ENNReal.ofReal (angularAtomMass K E)≤ ENNReal.ofReal M*circleProb E:=by
  unfold angularAtomMass
  rw [ofReal_integral_eq_lintegral_ofReal (hK.indicator hmE).norm (Eventually.of_forall fun _=>norm_nonneg _)]
  have hP:∀z,ENNReal.ofReal ‖E.indicator K z‖≤ E.indicator (fun _=>ENNReal.ofReal M) z:=by
    intro z
    by_cases hz:z∈E
    · rw [Set.indicator_of_mem hz,Set.indicator_of_mem hz]
      exact ENNReal.ofReal_le_ofReal (hBand z hz)
    · rw [Set.indicator_of_notMem hz,Set.indicator_of_notMem hz,norm_zero,ENNReal.ofReal_zero]
  exact (lintegral_mono hP).trans_eq (by rw [lintegral_indicator hmE];simp)

lemma angularAtom_mass_lower {K:Circle→ℂ}{E:Set Circle}(hK:Integrable K circleProb)(hmE:MeasurableSet E)
    {m:ℝ}(hm:0 ≤ m)(hBand:∀z∈E, m ≤ ‖K z‖):
    ENNReal.ofReal m*circleProb E≤ ENNReal.ofReal (angularAtomMass K E):=by
  unfold angularAtomMass
  rw [ofReal_integral_eq_lintegral_ofReal (hK.indicator hmE).norm (Eventually.of_forall fun _=>norm_nonneg _)]
  have hP:∀z,E.indicator (fun _=>ENNReal.ofReal m) z≤ ENNReal.ofReal ‖E.indicator K z‖:=by
    intro z
    by_cases hz:z∈E
    · rw [Set.indicator_of_mem hz,Set.indicator_of_mem hz]
      exact ENNReal.ofReal_le_ofReal (hBand z hz)
    · rw [Set.indicator_of_notMem hz]
      exact bot_le
  refine le_trans ?_ (lintegral_mono hP)
  rw [lintegral_indicator hmE]
  simp

/-- The genuine centered atom squared mass is bounded by four times its
uncentered amplitude-square times the actual Haar measure. -/
theorem angularAtom_square {K:Circle→ℂ}{E:Set Circle}(hK:Integrable K circleProb)(hmE:MeasurableSet E)
    {M:ℝ}(hM:0 ≤ M)(hBand:∀z∈E,‖K z‖≤ M):
    (∫⁻z,ENNReal.ofReal (‖angularAtom K E z‖^2) ∂circleProb)≤4*ENNReal.ofReal (M^2)*circleProb E:=by
  let a:=angularAtomMass K E
  have ha:0≤ a:=angularAtom_mass_nonneg _ _
  have hMean:‖∫w,E.indicator K w ∂circleProb‖≤ a:=norm_integral_le_integral_norm _
  have hPoint:∀z,ENNReal.ofReal (‖angularAtom K E z‖^2)≤
      2*(ENNReal.ofReal (‖E.indicator K z‖^2))+ENNReal.ofReal (2*a^2):=by
    intro z
    have hN:‖angularAtom K E z‖≤‖E.indicator K z‖+a:= (norm_sub_le _ _).trans (add_le_add_right hMean _)
    have hS:‖angularAtom K E z‖^2≤2*‖E.indicator K z‖^2+2*a^2:=
      (pow_le_pow_left₀ (norm_nonneg _) hN 2).trans (by nlinarith [sq_nonneg (‖E.indicator K z‖-a)])
    refine (ENNReal.ofReal_le_ofReal hS).trans_eq ?_
    rw [ENNReal.ofReal_add (by positivity) (by positivity),ENNReal.ofReal_mul (by norm_num:0≤(2:ℝ)),ENNReal.ofReal_ofNat]
  refine (lintegral_mono hPoint).trans ?_
  -- Only an a.e.-measurable first summand is needed.
  have hAe:AEMeasurable (fun z=>2*ENNReal.ofReal (‖E.indicator K z‖^2)) circleProb:=
    aemeasurable_const.mul ((hK.indicator hmE).aestronglyMeasurable.norm.aemeasurable.pow_const 2 |>.ennreal_ofReal)
  rw [lintegral_add_left' hAe,lintegral_const_mul'' _ ((hK.indicator hmE).aestronglyMeasurable.norm.aemeasurable.pow_const 2 |>.ennreal_ofReal)]
  simp only [lintegral_const,measure_univ,mul_one]
  have hA:=angularAtom_mass_upper hK hmE hM hBand
  have hA2:ENNReal.ofReal (2*a^2)≤2*ENNReal.ofReal (M^2)*circleProb E:=by
    rw [ENNReal.ofReal_mul (by norm_num:0≤(2:ℝ)),ENNReal.ofReal_ofNat,ENNReal.ofReal_pow ha,ENNReal.ofReal_pow hM]
    have hP:circleProb E≤1:=by simpa using (measure_mono (Set.subset_univ E):circleProb E≤ circleProb univ)
    have hh:=pow_le_pow_left' hA 2
    rw [mul_pow] at hh
    calc
      _≤2*((ENNReal.ofReal M)^2*(circleProb E)^2):=mul_le_mul_right hh _
      _≤_:=by
        rw [←mul_assoc,pow_two (circleProb E)]
        exact mul_le_mul_right (mul_le_of_le_one_right' hP) _
  refine (add_le_add (mul_le_mul_right (indicator_angular_sq_integral_le hmE hM hBand) _) hA2).trans_eq ?_
  rw [←mul_assoc,←add_mul,←add_mul]
  norm_num
end
end R324

end

/-! ## R324.ActualAngularAtomCosts -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Complex Real Finset
open scoped ENNReal NNReal Topology Classical ComplexConjugate BigOperators
noncomputable section
set_option maxHeartbeats 1800000

lemma angularAtom_annularL2 {K:Circle→ℂ}{E:Set Circle}(hK:Integrable K circleProb)(hmE:MeasurableSet E)
    {M:ℝ}(hM:0≤ M)(hBand:∀z∈E,‖K z‖≤ M):
    annularL2 (angularAtom K E)≤8*ENNReal.ofReal M*(circleProb E)^(1/2:ℝ):=by
  unfold annularL2
  have h:=ENNReal.rpow_le_rpow (angularAtom_square hK hmE hM hBand) (by norm_num:0≤(1/2:ℝ))
  refine (mul_le_mul_left h _).trans ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
  have h4:(4:ℝ≥0∞)^(1/2:ℝ)=2:=by
    have he:ENNReal.ofReal ((4:ℝ)^(1/2:ℝ))=(ENNReal.ofReal 4)^(1/2:ℝ):=
      (ENNReal.ofReal_rpow_of_nonneg (x:=4) (p:=1/2) (by norm_num) (by norm_num)).symm
    rw [←ENNReal.ofReal_ofNat (n:=4),←he,←Real.sqrt_eq_rpow]
    norm_num
  have hP:(ENNReal.ofReal (M^2))^(1/2:ℝ)=ENNReal.ofReal M:=by
    rw [ENNReal.ofReal_pow hM,←ENNReal.rpow_natCast,←ENNReal.rpow_mul]
    norm_num
  rw [h4,hP]
  calc
    _=(2*ENNReal.ofReal (Real.sqrt 10))*ENNReal.ofReal M*(circleProb E)^(1/2:ℝ):=by ac_rfl
    _≤_:=by
      apply mul_le_mul_left
      apply mul_le_mul_left
      rw [←ENNReal.ofReal_ofNat (n:=2),←ENNReal.ofReal_mul (by norm_num:0≤(2:ℝ))]
      have hR:2*Real.sqrt 10≤8:=by nlinarith [Real.sq_sqrt (by norm_num:0≤(10:ℝ)),Real.sqrt_nonneg 10]
      exact (ENNReal.ofReal_le_ofReal hR).trans_eq (by norm_num)

lemma angularAtom_circularL2 {K:Circle→ℂ}{E:Set Circle}(hK:Integrable K circleProb)(hmE:MeasurableSet E)
    {M:ℝ}(hM:0≤ M)(hBand:∀z∈E,‖K z‖≤ M):
    circularEnergyL2 (angularAtom K E)≤16*ENNReal.ofReal (M^2)*circleProb E:=by
  unfold circularEnergyL2
  refine (mul_le_mul_left (angularAtom_square hK hmE hM hBand) _).trans ?_
  calc
    _=(4*ENNReal.ofReal (Real.sqrt 12))*ENNReal.ofReal (M^2)*circleProb E:=by ac_rfl
    _≤_:=by
      apply mul_le_mul_left
      apply mul_le_mul_left
      rw [←ENNReal.ofReal_ofNat (n:=4),←ENNReal.ofReal_mul (by norm_num:0≤(4:ℝ))]
      have hR:4*Real.sqrt 12≤16:=by nlinarith [Real.sq_sqrt (by norm_num:0≤(12:ℝ)),Real.sqrt_nonneg 12]
      exact (ENNReal.ofReal_le_ofReal hR).trans_eq (by norm_num)

def angularDyadicBand (K:Circle→ℂ)(m:ℕ):Set Circle:={z| (2:ℝ)^m≤‖K z‖∧‖K z‖<(2:ℝ)^(m+1)}
lemma angularDyadicBand_measurable {K:Circle→ℂ}(hmK:Measurable K)(m:ℕ):MeasurableSet (angularDyadicBand K m):=
  (measurableSet_le measurable_const hmK.norm).inter (measurableSet_lt hmK.norm measurable_const)
def angularDyadicCost (K:Circle→ℂ)(m:ℕ):ℝ≥0∞:=ENNReal.ofReal (angularAtomMass K (angularDyadicBand K m))
def angularDyadicActive (K:Circle→ℂ)(m:ℕ):Prop:=((2:ℝ≥0∞)^(4*m))⁻¹≤ circleProb (angularDyadicBand K m)

lemma dyadicBand_lower {K:Circle→ℂ}(hK:Integrable K circleProb)(hmK:Measurable K)(m:ℕ):
    (2:ℝ≥0∞)^m*circleProb (angularDyadicBand K m)≤ angularDyadicCost K m:=by
  have h:=angularAtom_mass_lower hK (angularDyadicBand_measurable hmK m) (m:=(2:ℝ)^m) (by positivity) (fun z hz=>hz.1)
  rw [ENNReal.ofReal_pow (by norm_num:0≤(2:ℝ)),ENNReal.ofReal_ofNat] at h
  exact h

lemma dyadicBand_annularL1 {K:Circle→ℂ}(hK:Integrable K circleProb)(hmK:Measurable K)(m:ℕ):
    annularL1 (angularAtom K (angularDyadicBand K m))≤2*angularDyadicCost K m:=by
  have h:=angularAtom_L1 hK (angularDyadicBand_measurable hmK m)
  rw [ENNReal.ofReal_mul (by norm_num:0≤(2:ℝ)),ENNReal.ofReal_ofNat] at h
  exact h

lemma dyadicBand_annularL2 {K:Circle→ℂ}(hK:Integrable K circleProb)(hmK:Measurable K)(m:ℕ):
    annularL2 (angularAtom K (angularDyadicBand K m))≤8*(2:ℝ≥0∞)^(m+1)*(circleProb (angularDyadicBand K m))^(1/2:ℝ):=by
  have h:=angularAtom_annularL2 hK (angularDyadicBand_measurable hmK m) (M:=(2:ℝ)^(m+1)) (by positivity) (fun z hz=>hz.2.le)
  rw [ENNReal.ofReal_pow (by norm_num:0≤(2:ℝ)),ENNReal.ofReal_ofNat] at h
  exact h

lemma dyadicBand_circularL2 {K:Circle→ℂ}(hK:Integrable K circleProb)(hmK:Measurable K)(m:ℕ):
    circularEnergyL2 (angularAtom K (angularDyadicBand K m))≤16*((2:ℝ≥0∞)^(m+1))^2*circleProb (angularDyadicBand K m):=by
  have h:=angularAtom_circularL2 hK (angularDyadicBand_measurable hmK m) (M:=(2:ℝ)^(m+1)) (by positivity) (fun z hz=>hz.2.le)
  rw [ENNReal.ofReal_pow (by positivity),ENNReal.ofReal_pow (by norm_num:0≤(2:ℝ)),ENNReal.ofReal_ofNat] at h
  exact h
end
end R324

end
