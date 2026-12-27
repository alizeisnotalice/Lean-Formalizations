module

public import R324.ActualPredictablePowerMax
public import R324.ActualJumpPerturbation
public import R324.ActualCircularEnergyClass

/-! ## R324.ActualPredictableDoobLp -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Finset Real
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 3000000

lemma real_doob_young {p G y:ℝ}(hp:1<p)(hG:0≤ G)(hy:0≤ y):
    p/(p-1)* (G^(p-1)*y)≤(1/2:ℝ)*G^p+(1/2:ℝ)* (2*(p/(p-1)))^p*y^p:=by
  let c:=p/(p-1)
  have hc:0<c:=div_pos (by linarith) (by linarith)
  have hc1:1≤ c:=(le_div_iff₀ (by linarith:0<p-1)).mpr (by linarith)
  have hpq:p.HolderConjugate c:=Real.HolderConjugate.conjExponent hp
  have hY:=Real.young_inequality_of_nonneg (mul_nonneg (mul_nonneg (by norm_num:0≤(2:ℝ)) hc.le) hy)
    (Real.rpow_nonneg hG (p-1)) hpq
  rw [←Real.rpow_mul hG,show (p-1)*c=p by unfold c;field_simp [show p-1≠0 by linarith],Real.mul_rpow (by positivity) hy] at hY
  have h1:(2*c)^p*y^p/p≤(2*c)^p*y^p:=div_le_self (mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg hy _)) hp.le
  have h2:G^p/c≤ G^p:=div_le_self (Real.rpow_nonneg hG _) hc1
  change c*(G^(p-1)*y)≤(1/2:ℝ)*G^p+(1/2:ℝ)*(2*c)^p*y^p
  linarith only [hY,h1,h2]

variable {X:Type*}[MeasurableSpace X]{μ:Measure X}{f:ℕ→X→ℝ}
/-- Actual arbitrary real p>1 Doob receiver on sigma-finite or infinite
mass, for bounded integrable signed finite paths with the literal
predictable weighted cross-orthogonality. -/
theorem actual_predictable_max_Lp (hm:∀k,Measurable (f k))(hf:∀k,Integrable (f k) μ)
    {M p:ℝ}(hM0:0≤ M)(hM:∀k x,|f k x|≤ M)(hp:1<p)(N:ℕ)
    (hCross:∀k j,k≤ j→(∫x,powerPayCoeff (fun i=>f i x) p k*(f (j+1) x-f j x) ∂μ)=0):
    (∫⁻x,ENNReal.ofReal ((runningAbsMax (fun i=>f i x) N)^p) ∂μ)≤
      ENNReal.ofReal ((2*(p/(p-1)))^p)*(∫⁻x,ENNReal.ofReal (|f N x|^p) ∂μ):=by
  let a:=fun x k=>f k x
  let G:=fun x=>runningAbsMax (a x) N
  let D:=fun k x=>runningPowerIncrement (a x) p k
  let B:=fun k x=>powerPayCoeff (a x) p k
  let c:=p/(p-1)
  have hc:0<c:=div_pos (by linarith) (by linarith)
  have hP:0≤ p-1:=by linarith
  have hG0:∀x,0≤ G x:=fun x=>runningAbsMax_nonneg _ _
  have hGI:Integrable G μ:=runningAbsMax_integrable hm hf N
  have hM':∀x,|G x|≤ M:=fun x=>by unfold G;rw [abs_of_nonneg (runningAbsMax_nonneg _ _)];exact runningAbsMax_le _ (fun k=>hM k x) _
  have hGp:Integrable (fun x=>(G x)^p) μ:= (integrable_power_of_bounded hGI hM' hM0 hp.le).congr
    (Eventually.of_forall fun x=>by change |G x|^p=G x^p;rw [abs_of_nonneg (hG0 x)])
  have hFp:Integrable (fun x=>|f N x|^p) μ:=integrable_power_of_bounded (hf N) (hM N) hM0 hp.le
  have hB:∀k x,|B k x|≤ M^(p-1):=fun k x=>by
    rw [show |B k x|=D k x from powerPayCoeff_abs _ hp _]
    exact (runningPowerIncrement_le _ _ _).trans (Real.rpow_le_rpow (runningAbsMax_nonneg _ _) (runningAbsMax_le _ (fun j=>hM j x) _) hP)
  have hBI:∀k j,Integrable (fun x=>B k x*f j x) μ:=fun k j=>by
    simpa only [mul_comm] using (hf j).bdd_mul_uniform (powerPayCoeff_measurable hm p k).aestronglyMeasurable
      ⟨M^(p-1),fun x=>by simpa only [Real.norm_eq_abs] using hB k x⟩
  have hPay:∀k j,k≤ j→(∫x,B k x*f k x ∂μ)=∫x,B k x*f j x ∂μ:=by
    intro k j hj
    obtain ⟨l,rfl⟩:=Nat.exists_eq_add_of_le hj
    induction l with
    | zero=>simp
    | succ l ih=>
      rw [show k+(l+1)=k+l+1 by omega,ih (by omega)]
      have h:=hCross k (k+l) (by omega)
      simp_rw [mul_sub] at h
      rw [integral_sub (hBI _ _) (hBI _ _),sub_eq_zero] at h
      exact h.symm
  have hD:∀k,Integrable (fun x=>D k x*|f k x|) μ:=fun k=>(hBI k k).congr
    (Eventually.of_forall fun x=>powerPayCoeff_mul _ _ _)
  have hGprod:Integrable (fun x=>G x^(p-1) * |f N x|) μ:=by
    simpa only [mul_comm] using (hf N).abs.bdd_mul_uniform ((runningAbsMax_measurable hm N).pow_const _).aestronglyMeasurable
      ⟨M^(p-1),fun x=>by
        change ‖G x^(p-1)‖≤_
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (hG0 x) _)]
        exact Real.rpow_le_rpow (hG0 x) (by have h:=hM' x;rw [abs_of_nonneg (hG0 x)] at h;exact h) hP⟩
  have h1:(∫x,G x^p ∂μ)≤ c*∑k∈Finset.range (N+1),∫x,D k x*|f k x| ∂μ:=by
    rw [←integral_finsetSum _ (fun k _=>hD k),←integral_const_mul]
    exact integral_mono hGp ((integrable_finsetSum _ (fun k _=>hD k)).const_mul c)
      (fun x=>runningAbsMax_power_payment (a x) hp N)
  have h2:∑k∈Finset.range (N+1),(∫x,D k x*|f k x| ∂μ)≤∫x,G x^(p-1) * |f N x| ∂μ:=by
    have hEq:∀k,(∫x,D k x*|f k x| ∂μ)=∫x,B k x*f k x ∂μ:=fun k=>integral_congr_ae (Eventually.of_forall fun x=>(powerPayCoeff_mul _ _ _).symm)
    simp_rw [hEq]
    have hEqPay:∀k∈Finset.range (N+1),(∫x,B k x*f k x ∂μ)=∫x,B k x*f N x ∂μ:=fun k hk=>hPay k N (by have h:=Finset.mem_range.mp hk;omega)
    rw [Finset.sum_congr rfl hEqPay,←integral_finsetSum _ (fun k _=>hBI k N)]
    apply integral_mono (integrable_finsetSum _ (fun k _=>hBI k N)) hGprod
    intro x
    calc
      _≤∑k∈Finset.range (N+1),|B k x| * |f N x|:=Finset.sum_le_sum (fun k _=>by rw [←abs_mul];exact le_abs_self _)
      _=(∑k∈Finset.range (N+1),D k x) * |f N x|:=by unfold B D;simp_rw [powerPayCoeff_abs _ hp];rw [Finset.sum_mul]
      _=_:=by rw [show (∑k∈Finset.range (N+1),D k x)=G x^(p-1) from runningPowerIncrement_sum _ _ _]
  let K:ℝ:=(2*c)^p
  have hK:0≤ K:=Real.rpow_nonneg (by positivity) _
  have h3:c*(∫x,G x^(p-1) * |f N x| ∂μ)≤(1/2:ℝ)*(∫x,G x^p ∂μ)+(K/2)*(∫x,|f N x|^p ∂μ):=by
    rw [←integral_const_mul,←integral_const_mul,←integral_const_mul,←integral_add (hGp.const_mul _) (hFp.const_mul _)]
    apply integral_mono (hGprod.const_mul c) ((hGp.const_mul _).add (hFp.const_mul _))
    intro x
    change c*(G x^(p-1) * |f N x|)≤(1/2:ℝ)*G x^p+(K/2) * |f N x|^p
    exact (real_doob_young hp (hG0 x) (abs_nonneg _)).trans_eq (by unfold K;ring)
  have h4:(∫x,G x^p ∂μ)≤ K*(∫x,|f N x|^p ∂μ):=by nlinarith only [h1,mul_le_mul_of_nonneg_left h2 hc.le,h3]
  rw [←ofReal_integral_eq_lintegral_ofReal hGp (Eventually.of_forall fun x=>Real.rpow_nonneg (hG0 x) _),
    ←ofReal_integral_eq_lintegral_ofReal hFp (Eventually.of_forall fun _=>Real.rpow_nonneg (abs_nonneg _) _),←ENNReal.ofReal_mul hK]
  exact ENNReal.ofReal_le_ofReal h4
end
end R324

end

/-! ## R324.ActualHeatMaxLp -/

@[expose] public section
namespace R324
open MeasureTheory ProbabilityTheory Set Filter Complex Real Finset
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 2600000
variable {N:ℕ}{E:Type*}[NormedAddCommGroup E]

def finiteMaxPower (a:Time N→E)(p:ℝ):ℝ≥0∞:=Finset.univ.sup (fun i=>ENNReal.ofReal (‖a i‖^p))
lemma finiteMaxPower_ge (a:Time N→E)(p:ℝ)(i:Time N):ENNReal.ofReal (‖a i‖^p)≤ finiteMaxPower a p:=
  Finset.le_sup (f:=fun i=>ENNReal.ofReal (‖a i‖^p)) (Finset.mem_univ _)
lemma finiteMaxPower_le (a:Time N→E)(p:ℝ){B:ℝ≥0∞}(h:∀i,ENNReal.ofReal (‖a i‖^p)≤ B):finiteMaxPower a p≤ B:=
  Finset.sup_le (fun i _=>h i)
lemma finiteMaxPower_measurable {X:Type*}[MeasurableSpace X][MeasurableSpace E][BorelSpace E]
    (a:X→Time N→E)(ha:∀i,Measurable (fun x=>a x i))(p:ℝ):
    Measurable (fun x=>finiteMaxPower (a x) p):=by
  unfold finiteMaxPower
  have h:∀S:Finset (Time N),Measurable (fun x=>S.sup (fun i=>ENNReal.ofReal (‖a x i‖^p))):=by
    intro S
    induction S using Finset.induction_on with
    | empty=>simpa using (measurable_const:Measurable (fun _:X=>(0:ℝ≥0∞)))
    | @insert i S hi ih=>
      simp_rw [Finset.sup_insert]
      exact ((ha i).norm.pow_const p |>.ennreal_ofReal).max ih
  exact h _

def heatMaxLpC (p:ℝ):ℝ≥0∞:=ENNReal.ofReal ((2*(p/(p-1)))^p)
theorem actual_heatPath_max_Lp {n:ℕ}(s:ℕ→ℝ≥0)(hs:Antitone s){f:Plane→ℝ}
    (hmf:Measurable f)(hf:Integrable f){M p:ℝ}(hM:∀x,|f x|≤ M)(hp:1<p):
    (∫⁻z,ENNReal.ofReal ((runningAbsMax (fun k=>heatPath s f k z) (n+1))^p) ∂gaussianPathMeasure n s)≤
      heatMaxLpC p*(∫⁻z,ENNReal.ofReal (|heatPath s f (n+1) z|^p) ∂gaussianPathMeasure n s):=by
  have hM0:= (abs_nonneg (f 0)).trans (hM 0)
  apply actual_predictable_max_Lp (fun k=>heatPath_measurable s hmf k) (fun k=>heatPath_integrable s hmf hf hM k)
    hM0 (heatPath_bound s hmf hM) hp (n+1)
  intro k j hkj
  let B:=fun z:Plane×(Fin (n+1)→Plane)=>powerPayCoeff (fun i=>heatPath s f i z) p k
  apply actual_heatPath_cross_zero s hs hmf hf hM j B
    (powerPayCoeff_measurable (fun i=>heatPath_measurable s hmf i) p k)
    (fun z=>by
      unfold B
      rw [powerPayCoeff_abs _ hp]
      exact (runningPowerIncrement_le _ _ _).trans (Real.rpow_le_rpow (runningAbsMax_nonneg _ _) (runningAbsMax_le _ (fun i=>heatPath_bound s hmf hM i z) _) (by linarith)))
  intro i hi x z t
  apply powerPayCoeff_prefix_congr
  intro l hl
  exact heatPath_update_before s f x z i t (hl.trans (hkj.trans_eq hi.symm))

lemma actual_terminal_path_energy_Lp {n:ℕ}(s:ℕ→ℝ≥0)(hEnd:s (n+1)=0)(f:Plane→ℝ)(hmf:Measurable f)(p:ℝ):
    (∫⁻z,ENNReal.ofReal (|heatPath (n:=n) s f (n+1) z|^p) ∂gaussianPathMeasure n s)=∫⁻x,ENNReal.ofReal (|f x|^p):=by
  let F:Plane×(Fin (n+1)→Plane)→ℝ≥0∞:=fun z=>ENNReal.ofReal (|heatPath s f (n+1) z|^p)
  have hmF:Measurable F:=((heatPath_measurable s hmf _).abs.pow_const p).ennreal_ofReal
  have he:∀z:(Fin (n+1)→Plane)×Plane,F (z.2+(∑i:Fin (n+1),z.1 i),z.1)=ENNReal.ofReal (|f z.2|^p):=by
    intro z
    unfold F
    change ENNReal.ofReal (|rootedHeatPath s f (n+1) z|^p)=_
    rw [rootedHeatPath_eq s f le_rfl z.1 z.2,hEnd,heatReal_zero,suffixShift_full,add_zero]
  change (∫⁻z,F z ∂gaussianPathMeasure n s)=_
  rw [←actual_shifted_path_lintegral s F hmF]
  simp_rw [he]
  have hm:Measurable (fun z:(Fin (n+1)→Plane)×Plane=>ENNReal.ofReal (|f z.2|^p)):=((hmf.comp measurable_snd).abs.pow_const p).ennreal_ofReal
  rw [lintegral_prod _ hm.aemeasurable]
  simp

theorem actual_heatReal_long_max_Lp {n:ℕ}(s:ℕ→ℝ≥0)(hs:Antitone s)(hEnd:s (n+1)=0)
    {f:Plane→ℝ}(hmf:Measurable f)(hf:Integrable f){M p:ℝ}(hM:∀x,|f x|≤ M)(hp:1<p):
    (∫⁻x,finiteMaxPower (fun i:Time (n+1)=>heatReal (s i.val+s i.val) f x) p)≤
      heatMaxLpC p*(∫⁻x,ENNReal.ofReal (|f x|^p)):=by
  let ν:=gaussianNoise n s
  let a:(Fin (n+1)→Plane)×Plane→ℕ→ℝ:=fun z k=>rootedHeatPath s f k z
  let G:(Fin (n+1)→Plane)×Plane→ℝ:=fun z=>runningAbsMax (a z) (n+1)
  have hG:Measurable G:=runningAbsMax_measurable (fun k=>rootedHeatPath_measurable s hmf k) _
  have hGb:∀z,0≤ G z∧G z≤ M:=fun z=>⟨runningAbsMax_nonneg _ _,runningAbsMax_le _ (fun k=>
    heatPath_bound s hmf hM k (z.2+(∑i:Fin (n+1),z.1 i),z.1)) _⟩
  have hI:∀x k,Integrable (fun z=>a (z,x) k) ν:=fun x k=>(integrable_const M).mono'
    ((rootedHeatPath_measurable (n:=n) s hmf k).comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
    (Eventually.of_forall fun z=>by simpa only [a,rootedHeatPath,Real.norm_eq_abs] using heatPath_bound s hmf hM k (x+(∑i:Fin (n+1),z i),z))
  have hGI:∀x,Integrable (fun z=>G (z,x)) ν:=fun x=>(integrable_const M).mono'
    (hG.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
    (Eventually.of_forall fun z=>by rw [Real.norm_of_nonneg (hGb _).1];exact (hGb _).2)
  have hPt:∀x,finiteMaxPower (fun i:Time (n+1)=>heatReal (s i.val+s i.val) f x) p≤
      ∫⁻z,ENNReal.ofReal ((G (z,x))^p) ∂ν:=by
    intro x
    apply finiteMaxPower_le
    intro i
    have hi:=actual_rootedHeatPath_average s hs hEnd hmf hM (Nat.le_of_lt_succ i.isLt) x
    rw [←hi]
    have hB:‖∫z,a (z,x) i.val ∂ν‖≤∫z,G (z,x) ∂ν:=by
      exact (norm_integral_le_integral_norm _).trans (integral_mono (hI x i.val).norm (hGI x)
        (fun z=>by rw [Real.norm_eq_abs];exact runningAbsMax_ge _ (Nat.le_of_lt_succ i.isLt)))
    have hPos:0≤∫z,G (z,x) ∂ν:=integral_nonneg (fun z=>(hGb _).1)
    refine (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (norm_nonneg _) hB (by linarith))).trans ?_
    have hh:=lintegral_prob_power_le ν (fun z=>ENNReal.ofReal (G (z,x)))
      ((hG.comp (measurable_id.prodMk measurable_const)).ennreal_ofReal) hp.le
    rw [←ofReal_integral_eq_lintegral_ofReal (hGI x) (Eventually.of_forall fun z=>(hGb _).1),
      ENNReal.ofReal_rpow_of_nonneg hPos (by linarith:0≤ p)] at hh
    simp_rw [ENNReal.ofReal_rpow_of_nonneg (hGb _).1 (by linarith:0≤ p)] at hh
    exact hh
  refine (lintegral_mono hPt).trans ?_
  have hMe:Measurable (fun z:(Fin (n+1)→Plane)×Plane=>ENNReal.ofReal ((G z)^p)):=hG.pow_const p |>.ennreal_ofReal
  rw [←lintegral_prod_symm _ hMe.aemeasurable]
  let F:Plane×(Fin (n+1)→Plane)→ℝ≥0∞:=fun z=>ENNReal.ofReal ((runningAbsMax (fun k=>heatPath s f k z) (n+1))^p)
  have hF:Measurable F:=(runningAbsMax_measurable (fun k=>heatPath_measurable s hmf k) _).pow_const p |>.ennreal_ofReal
  change (∫⁻z,F (z.2+(∑i:Fin (n+1),z.1 i),z.1) ∂ν.prod volume)≤_
  rw [actual_shifted_path_lintegral s F hF,←actual_terminal_path_energy_Lp s hEnd f hmf p]
  exact actual_heatPath_max_Lp s hs hmf hf hM hp

theorem actual_heatReal_monotone_max_Lp (t:Time N→ℝ≥0)(ht:Monotone t)
    {f:Plane→ℝ}(hmf:Measurable f)(hf:Integrable f){M p:ℝ}(hM:∀x,|f x|≤ M)(hp:1<p):
    (∫⁻x,finiteMaxPower (fun i:Time N=>heatReal (t i) f x) p)≤ heatMaxLpC p*(∫⁻x,ENNReal.ofReal (|f x|^p)):=by
  let u:Time N→ℝ≥0:=fun i=>t i.rev
  have hu:Antitone u:=fun i j hij=>ht (Fin.rev_le_rev.mpr hij)
  let s:=reversedHalfTimes u
  have h:=actual_heatReal_long_max_Lp s (reversedHalfTimes_antitone hu) (reversedHalfTimes_end u) hmf hf hM hp
  refine (lintegral_mono fun x=>?_).trans h
  apply finiteMaxPower_le
  intro i
  have he:heatReal (s (Fin.castSucc i.rev).val+s (Fin.castSucc i.rev).val) f x=heatReal (t i) f x:=by
    change heatReal (reversedHalfTimes u i.rev.val+reversedHalfTimes u i.rev.val) f x=_
    rw [reversedHalfTimes_twice]
    simp [u]
  rw [←he]
  exact finiteMaxPower_ge (fun j : Time (N+1) => heatReal (s j.val+s j.val) f x) p (Fin.castSucc i.rev)

theorem actual_complex_heat_monotone_max_Lp (t:Time N→ℝ≥0)(ht:Monotone t)
    {f:Plane→ℂ}(hmf:Measurable f)(hf:Integrable f){M p:ℝ}(hM:∀x,‖f x‖≤ M)(hp:1<p):
    (∫⁻x,finiteMaxPower (fun i:Time N=>heatConvolution (t i) f x) p)≤
      ENNReal.ofReal ((2:ℝ)^p)*2*heatMaxLpC p*(∫⁻x,ENNReal.ofReal (‖f x‖^p)):=by
  let fr:Plane→ℝ:=fun x=>(f x).re
  let fi:Plane→ℝ:=fun x=>(f x).im
  let R:Plane→ℝ≥0∞:=fun x=>finiteMaxPower (fun i=>heatReal (t i) fr x) p
  let I:Plane→ℝ≥0∞:=fun x=>finiteMaxPower (fun i=>heatReal (t i) fi x) p
  have hmr:Measurable fr:=Complex.continuous_re.measurable.comp hmf
  have hmi:Measurable fi:=Complex.continuous_im.measurable.comp hmf
  have hr:Integrable fr:=Complex.reCLM.integrable_comp hf
  have hi:Integrable fi:=Complex.imCLM.integrable_comp hf
  have hMr:∀x,|fr x|≤ M:=fun x=>(Complex.abs_re_le_norm _).trans (hM _)
  have hMi:∀x,|fi x|≤ M:=fun x=>(Complex.abs_im_le_norm _).trans (hM _)
  have hR:=actual_heatReal_monotone_max_Lp t ht hmr hr hMr hp
  have hI:=actual_heatReal_monotone_max_Lp t ht hmi hi hMi hp
  have hmR:Measurable R:=finiteMaxPower_measurable _ (fun i=>heatReal_measurable (t i) hmr) _
  have hmI:Measurable I:=finiteMaxPower_measurable _ (fun i=>heatReal_measurable (t i) hmi) _
  have hPt:∀x:Plane,finiteMaxPower (fun i=>heatConvolution (t i) f x) p≤ ENNReal.ofReal ((2:ℝ)^p)*(R x+I x):=by
    intro x
    apply finiteMaxPower_le
    intro i
    let z:=heatConvolution (t i) f x
    let u:=heatReal (t i) fr x
    let v:=heatReal (t i) fi x
    have he:z=(z.re:ℂ)+(z.im:ℂ)*Complex.I:=(Complex.re_add_im _).symm
    have hh:=norm_add_le ((z.re:ℂ)) ((z.im:ℂ)*Complex.I)
    rw [←he,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Complex.norm_real] at hh
    have h1:‖z‖≤|u|+|v|:=by simpa only [z,u,v,fr,fi,heatConvolution_re _ hmf hM,heatConvolution_im _ hmf hM,Real.norm_eq_abs] using hh
    have h2:‖z‖≤2*max |u| |v|:=h1.trans (by linarith [le_max_left |u| |v|,le_max_right |u| |v|])
    change ENNReal.ofReal (‖z‖^p)≤_
    refine (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (norm_nonneg _) h2 (by linarith))).trans ?_
    rw [Real.mul_rpow (by norm_num) (le_trans (abs_nonneg _) (le_max_left _ _)),ENNReal.ofReal_mul (Real.rpow_nonneg (by norm_num) _)]
    apply mul_le_mul_right
    rcases le_total |u| |v| with huv|hvu
    · rw [max_eq_right huv]
      exact (show ENNReal.ofReal (‖v‖^p)≤ I x from finiteMaxPower_ge (fun j : Time N=>heatReal (t j) fi x) p i).trans le_add_self
    · rw [max_eq_left hvu]
      exact (show ENNReal.ofReal (‖u‖^p)≤ R x from finiteMaxPower_ge (fun j : Time N=>heatReal (t j) fr x) p i).trans le_self_add
  refine (lintegral_mono hPt).trans ?_
  rw [lintegral_const_mul _ (f:=fun x=>R x+I x) (hmR.add hmI),lintegral_add_left hmR]
  have hBr:(∫⁻x,ENNReal.ofReal (|fr x|^p))≤∫⁻x,ENNReal.ofReal (‖f x‖^p):=
    lintegral_mono fun x=>ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (abs_nonneg _) (Complex.abs_re_le_norm _) (by linarith))
  have hBi:(∫⁻x,ENNReal.ofReal (|fi x|^p))≤∫⁻x,ENNReal.ofReal (‖f x‖^p):=
    lintegral_mono fun x=>ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (abs_nonneg _) (Complex.abs_im_le_norm _) (by linarith))
  exact (mul_le_mul_right (add_le_add (hR.trans (mul_le_mul_right hBr _)) (hI.trans (mul_le_mul_right hBi _))) _).trans_eq (by ring)
end
end R324

end

/-! ## R324.ActualPowerBregman -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Finset Real
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 2500000

def powerPhi (p x:ℝ):ℝ:=|x|^p
def powerGrad (p x:ℝ):ℝ:=p*|x|^(p-2)*x
def powerBregman (p x y:ℝ):ℝ:=powerPhi p y-powerPhi p x-powerGrad p x*(y-x)

lemma powerPhi_hasDerivAt {p:ℝ}(hp:1<p)(x:ℝ):HasDerivAt (powerPhi p) (powerGrad p x) x:=
  hasDerivAt_abs_rpow x hp
lemma powerGrad_pos_eq {p:ℝ}(hp:1<p){x:ℝ}(hx:0≤ x):powerGrad p x=p*x^(p-1):=by
  unfold powerGrad
  rw [abs_of_nonneg hx]
  rcases eq_or_lt_of_le hx with h|h
  · rw [←h,mul_zero,Real.zero_rpow (by linarith:p-1≠0),mul_zero]
  · conv_lhs=>rw [mul_assoc,show x^(p-2)*x=x^(p-1) by
      calc
        _=x^(p-2)*x^(1:ℝ):=by rw [Real.rpow_one]
        _=x^(p-2+1):=(Real.rpow_add h _ _).symm
        _=_:=by congr 1;ring]
lemma powerGrad_neg (p x:ℝ):powerGrad p (-x)= -powerGrad p x:=by unfold powerGrad;rw [abs_neg];ring
lemma powerGrad_abs {p:ℝ}(hp:1<p)(x:ℝ):|powerGrad p x|=p*|x|^(p-1):=by
  by_cases h:0≤ x
  · rw [powerGrad_pos_eq hp h,abs_of_nonneg (mul_nonneg (by linarith) (Real.rpow_nonneg h _)),abs_of_nonneg h]
  · have hn:0≤-x:=by linarith
    have he:=powerGrad_pos_eq hp hn
    rw [powerGrad_neg] at he
    have hh:powerGrad p x= -(p*(-x)^(p-1)):=by linarith only [he]
    rw [hh,abs_neg,abs_of_nonneg (mul_nonneg (by linarith) (Real.rpow_nonneg hn _)),abs_of_neg (lt_of_not_ge h)]
lemma powerGrad_measurable (p:ℝ):Measurable (powerGrad p):=
  (measurable_const.mul ((measurable_id.abs).pow_const (p-2))).mul measurable_id
lemma powerPhi_measurable (p:ℝ):Measurable (powerPhi p):=measurable_id.abs.pow_const _
lemma powerBregman_nonneg {p:ℝ}(hp:1<p)(x y:ℝ):0≤ powerBregman p x y:=by
  have hp0:0<p:=by linarith
  have hp1:0<p-1:=by linarith
  have hXY:powerGrad p x*x=p*|x|^p:=by
    have hN:0≤ powerGrad p x*x:=by unfold powerGrad;rw [mul_assoc,mul_assoc,←pow_two];positivity
    calc
      _=|powerGrad p x*x|:=(abs_of_nonneg hN).symm
      _=(p*|x|^(p-1))*|x|:=by rw [abs_mul,powerGrad_abs hp]
      _=_:=by
        rw [mul_assoc]
        congr 1
        calc
          _=|x|^(p-1)*|x|^(1:ℝ):=by rw [Real.rpow_one]
          _=|x|^(p-1+1):=(Real.rpow_add_of_nonneg (abs_nonneg _) hp1.le (by norm_num)).symm
          _=_:=by congr 1;ring
  have hG:powerGrad p x*y≤ p*(|x|^(p-1)*|y|):=by
    calc
      _≤|powerGrad p x*y|:=le_abs_self _
      _=_:=by rw [abs_mul,powerGrad_abs hp,mul_assoc]
  have hY:=Real.young_inequality_of_nonneg (abs_nonneg y) (Real.rpow_nonneg (abs_nonneg x) (p-1))
    (Real.HolderConjugate.conjExponent hp)
  rw [←Real.rpow_mul (abs_nonneg x),Real.conjExponent,show (p-1)*(p/(p-1))=p by field_simp [hp1.ne']] at hY
  have hBY:=mul_le_mul_of_nonneg_right hY hp0.le
  have hBy:p*(|x|^(p-1)*|y|)≤|y|^p+(p-1)*|x|^p:=by field_simp at hBY ⊢;nlinarith
  unfold powerBregman powerPhi
  rw [mul_sub,hXY]
  linarith only [hG,hBy]

def lowerPowerCurvature (p G:ℝ):ℝ:=p*(p-1)*G^(p-2)

/-- For 1<p<2, the absolute p-power has a uniform quadratic
Bregman lower bound inside every actual bounded interval, including
segments crossing zero. -/
theorem powerBregman_strong_lower {p G x y:ℝ}(hp:1<p)(hp2:p≤2)(hG:0<G)
    (hx:|x|≤ G)(hy:|y|≤ G):
    (1/2:ℝ)*lowerPowerCurvature p G*(y-x)^2≤ powerBregman p x y:=by
  let K:=lowerPowerCurvature p G
  let g:ℝ→ℝ:=fun t=>powerGrad p t-K*t
  let g0:ℝ→ℝ:=fun t=>p*t^(p-1)-K*t
  have hK:0<K:=by unfold K lowerPowerCurvature;exact mul_pos (mul_pos (by linarith) (by linarith)) (Real.rpow_pos_of_pos hG _)
  have hPos:∀t≥0,g t=g0 t:=fun t ht=>by unfold g g0;rw [powerGrad_pos_eq hp ht]
  have hNeg:∀t,g (-t)= -g t:=fun t=>by unfold g;rw [powerGrad_neg];ring
  have hz:g 0=0:=by unfold g powerGrad;ring
  have hMono0:MonotoneOn g0 (Set.Icc 0 G):=by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · exact ((continuous_const.mul (Real.continuous_rpow_const (by linarith:0≤ p-1))).sub (continuous_const.mul continuous_id)).continuousOn
    · intro t ht
      have ht':0<t∧t<G:=by simpa only [interior_Icc,Set.mem_Ioo] using ht
      have hd:HasDerivAt g0 (p*((p-1)*t^(p-1-1))-K) t:=by
        unfold g0
        convert (((hasDerivAt_id t).rpow_const (p:=p-1) (Or.inl ht'.1.ne')).const_mul p).sub ((hasDerivAt_id t).const_mul K) using 1
        · funext y
          rfl
        · simp [id]
      exact hd.differentiableAt.differentiableWithinAt
    · intro t ht
      have ht':0<t∧t<G:=by simpa only [interior_Icc,Set.mem_Ioo] using ht
      have hd:HasDerivAt g0 (p*((p-1)*t^(p-1-1))-K) t:=by
        unfold g0
        convert (((hasDerivAt_id t).rpow_const (p:=p-1) (Or.inl ht'.1.ne')).const_mul p).sub ((hasDerivAt_id t).const_mul K) using 1
        · funext y
          rfl
        · simp [id]
      rw [hd.deriv,show p-1-1=p-2 by ring]
      unfold K lowerPowerCurvature
      have hh:=Real.rpow_le_rpow_of_nonpos ht'.1 ht'.2.le (sub_nonpos.mpr hp2)
      nlinarith only [mul_le_mul_of_nonneg_left hh (show 0≤ p*(p-1) from mul_nonneg (by linarith) (by linarith))]
  have hMonoP:MonotoneOn g (Set.Icc 0 G):=by
    intro a ha b hb hab
    rw [hPos a ha.1,hPos b hb.1]
    exact hMono0 ha hb hab
  have hMono:MonotoneOn g (Set.Icc (-G) G):=by
    intro a ha b hb hab
    by_cases ha0:0≤ a
    · exact hMonoP ⟨ha0,ha.2⟩ ⟨ha0.trans hab,hb.2⟩ hab
    · by_cases hb0:b≤0
      · have haN:-a∈Set.Icc 0 G:=⟨by linarith,by linarith [ha.1]⟩
        have hbN:-b∈Set.Icc 0 G:=⟨by linarith,by linarith [hb.1]⟩
        have hh:=hMonoP hbN haN (by linarith: -b≤ -a)
        rw [hNeg,hNeg] at hh
        linarith
      · have haN:-a∈Set.Icc 0 G:=⟨by linarith,by linarith [ha.1]⟩
        have hh:=hMonoP (show (0:ℝ)∈Set.Icc 0 G from ⟨le_rfl,hG.le⟩) haN haN.1
        have hw:=hMonoP (show (0:ℝ)∈Set.Icc 0 G from ⟨le_rfl,hG.le⟩) ⟨by linarith,hb.2⟩ (show 0≤ b by linarith)
        rw [hz,hNeg] at hh
        rw [hz] at hw
        linarith
  let F:ℝ→ℝ:=fun t=>powerPhi p t-(K/2)*t^2
  have hD:∀t,HasDerivAt F (g t) t:=by
    intro t
    unfold F g
    convert (powerPhi_hasDerivAt hp t).sub (((hasDerivAt_id t).pow 2).const_mul (K/2)) using 1
    · funext y
      rfl
    · simp [id]
      <;> ring
  have hConv:ConvexOn ℝ (Set.Icc (-G) G) F:=MonotoneOn.convexOn_of_deriv (convex_Icc _ _)
    (fun t ht=>(hD t).continuousAt.continuousWithinAt) (fun t ht=>(hD t).differentiableAt.differentiableWithinAt)
    (fun a ha b hb hab=>by rw [(hD a).deriv,(hD b).deriv];exact hMono (interior_subset ha) (interior_subset hb) hab)
  have hxI:x∈Set.Icc (-G) G:=abs_le.mp hx
  have hyI:y∈Set.Icc (-G) G:=abs_le.mp hy
  have hTang:F x+g x*(y-x)≤ F y:=by
    rcases lt_trichotomy x y with h|rfl|h
    · have hS:=hConv.le_slope_of_hasDerivAt hxI hyI h (hD x)
      rw [slope_def_field] at hS
      linarith [(le_div_iff₀ (sub_pos.mpr h)).mp hS]
    · simp
    · have hS:=hConv.slope_le_of_hasDerivAt hyI hxI h (hD x)
      rw [slope_def_field] at hS
      linarith [(div_le_iff₀ (sub_pos.mpr h)).mp hS]
  unfold F g at hTang
  unfold powerBregman
  change (1/2:ℝ)*K*(y-x)^2≤_
  nlinarith only [hTang]
end
end R324

end

/-! ## R324.ActualAdaptivePowerAlgebra -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Finset Real
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 2500000

lemma adaptiveCompleted_zero (a:ℕ→ℝ)(c:ℝ):adaptiveCompletedEnergy a c 0=0:=by simp [adaptiveCompletedEnergy,adaptiveResetSquare]
lemma adaptiveCompleted_step (a:ℕ→ℝ)(c:ℝ)(k:ℕ):
    adaptiveCompletedEnergy a c (k+1)=adaptiveCompletedEnergy a c k+adaptiveResetSquare a c (k+1):=by
  unfold adaptiveCompletedEnergy
  rw [Finset.sum_range_succ]
lemma adaptiveCompleted_mono (a:ℕ→ℝ)(c:ℝ):Monotone (adaptiveCompletedEnergy a c):=
  monotone_nat_of_le_succ (fun k=>by rw [adaptiveCompleted_step];exact le_add_of_nonneg_right (adaptiveResetSquare_nonneg _ _ _))
lemma adaptiveResetSquare_le_absMax (a:ℕ→ℝ)(c:ℝ)(k:ℕ):
    adaptiveResetSquare a c k≤4*(runningAbsMax a k)^2:=by
  unfold adaptiveResetSquare
  split_ifs with hj hr
  · positivity
  · have hB:|a k-adaptiveHeld a c (k-1)|≤2*runningAbsMax a k:=
      (abs_sub _ _).trans (by linarith [runningAbsMax_ge a (show k≤ k from le_rfl),
        (adaptiveHeld_bound a c (k-1)).trans (runningAbsMax_mono a (Nat.sub_le _ _))])
    have h:=pow_le_pow_left₀ (abs_nonneg _) hB 2
    rw [sq_abs] at h
    nlinarith only [h]
  · positivity
lemma adaptiveWeight_increment_pending_zero (a:ℕ→ℝ)(c r:ℝ)(k:ℕ):
    ((adaptiveCompletedEnergy a c (k+1))^(r-1)-(adaptiveCompletedEnergy a c k)^(r-1))*
      (adaptivePending a c (k+1))^2=0:=by
  by_cases h:c*runningAbsMax a (k+1) < |a (k+1)-adaptiveHeld a c k|
  · rw [adaptivePending,adaptiveHeld,if_pos h,sub_self,zero_pow (by norm_num:2≠0),mul_zero]
  · rw [adaptiveCompleted_step]
    have he:adaptiveResetSquare a c (k+1)=0:=by unfold adaptiveResetSquare;rw [if_neg (by omega),Nat.add_sub_cancel,if_neg h]
    rw [he,add_zero,sub_self,zero_mul]

/-- Literal predictable weighted completed-energy payment; exact
compensation term vanishes whenever a new adaptive reset occurs. -/
lemma adaptive_weighted_completed_le_total (a:ℕ→ℝ)(c r:ℝ)(N:ℕ):
    (∑k∈Finset.range N,(adaptiveCompletedEnergy a c k)^(r-1)*adaptiveResetSquare a c (k+1))≤
    ∑k∈Finset.range N,(adaptiveCompletedEnergy a c k)^(r-1)*
      (adaptiveTotalEnergy a c (k+1)-adaptiveTotalEnergy a c k):=by
  let w:=fun k=>(adaptiveCompletedEnergy a c k)^(r-1)
  let H:=fun k=>w k*(adaptivePending a c k)^2
  have hIdentity:∀k,w k*(adaptiveTotalEnergy a c (k+1)-adaptiveTotalEnergy a c k)=
      w k*adaptiveResetSquare a c (k+1)+(H (k+1)-H k):=by
    intro k
    unfold adaptiveTotalEnergy H
    rw [adaptiveCompleted_step]
    have h:=adaptiveWeight_increment_pending_zero a c r k
    change (w (k+1)-w k)*(adaptivePending a c (k+1))^2=0 at h
    rw [sub_mul] at h
    ring_nf at h ⊢
    linarith only [h]
  change (∑k∈Finset.range N,w k*adaptiveResetSquare a c (k+1))≤∑k∈Finset.range N,w k*(adaptiveTotalEnergy a c (k+1)-adaptiveTotalEnergy a c k)
  simp_rw [hIdentity,Finset.sum_add_distrib]
  have hTel:∑k∈Finset.range N,(H (k+1)-H k)=H N-H 0:=Finset.sum_range_sub H N
  have h0:H 0=0:=by unfold H; simp [adaptivePending,adaptiveHeld]
  rw [hTel,h0,sub_zero]
  exact le_add_of_nonneg_right (mul_nonneg (Real.rpow_nonneg (adaptiveCompleted_nonneg _ _ _) _) (sq_nonneg _))

lemma weighted_increasing_square_payment (w a:ℕ→ℝ)(hw:Monotone w)(hw0:∀k,0≤ w k)(N:ℕ):
    (∑k∈Finset.range N,w k*((a (k+1))^2-(a k)^2))≤ w N*(a N)^2:=by
  induction N with
  | zero=>simp only [Finset.range_zero,Finset.sum_empty];exact mul_nonneg (hw0 _) (sq_nonneg _)
  | succ k ih=>
    rw [Finset.sum_range_succ]
    refine (add_le_add_left ih _).trans ?_
    calc
      _=w k*(a (k+1))^2:=by ring
      _≤_:=mul_le_mul_of_nonneg_right (hw (Nat.le_succ _)) (sq_nonneg _)

lemma power_increment_upper {a b r:ℝ}(ha:0≤ a)(hb:a≤ b)(hr:1<r):
    b^r-a^r≤ r*b^(r-1)*(b-a):=by
  have hb0:=ha.trans hb
  have hr0:0<r:=by linarith
  have hrr:0<r-1:=by linarith
  have hY:=Real.young_inequality_of_nonneg ha (Real.rpow_nonneg hb0 (r-1)) (Real.HolderConjugate.conjExponent hr)
  rw [←Real.rpow_mul hb0,Real.conjExponent,show (r-1)*(r/(r-1))=r by field_simp [hrr.ne']] at hY
  have hbPow:b^(r-1)*b=b^r:=by
    calc
      _=b^(r-1)*b^(1:ℝ):=by rw [Real.rpow_one]
      _=b^(r-1+1):=(Real.rpow_add_of_nonneg hb0 hrr.le (by norm_num)).symm
      _=_:=by congr 1;ring
  have h1:a*b^(r-1)*r≤ a^r+(r-1)*b^r:=by
    have hh:=mul_le_mul_of_nonneg_right hY hr0.le
    field_simp at hh ⊢
    nlinarith
  conv_rhs=>rw [mul_sub,show r*b^(r-1)*b=r*(b^(r-1)*b) by ring,hbPow]
  nlinarith only [h1]

lemma real_rpow_add_coarse {a b r:ℝ}(ha:0≤ a)(hb:0≤ b)(hr:0≤ r):
    (a+b)^r≤(2:ℝ)^r*(a^r+b^r):=by
  have h:a+b≤2*max a b:=by linarith [le_max_left a b,le_max_right a b]
  refine (Real.rpow_le_rpow (add_nonneg ha hb) h hr).trans ?_
  rw [Real.mul_rpow (by norm_num) (ha.trans (le_max_left _ _))]
  apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (by norm_num) _)
  rcases le_total a b with h|h
  · rw [max_eq_right h];exact le_add_of_nonneg_left (Real.rpow_nonneg ha _)
  · rw [max_eq_left h];exact le_add_of_nonneg_right (Real.rpow_nonneg hb _)

lemma adaptive_completed_power_budget (a:ℕ→ℝ)(c:ℝ){r:ℝ}(hr:1<r)(N:ℕ):
    (adaptiveCompletedEnergy a c N)^r≤ r*(2:ℝ)^(r-1)*
      ((∑k∈Finset.range N,(adaptiveCompletedEnergy a c k)^(r-1)*adaptiveResetSquare a c (k+1))+
      (4*(runningAbsMax a N)^2)^(r-1)*adaptiveCompletedEnergy a c N):=by
  let C:=adaptiveCompletedEnergy a c
  let d:=fun k=>adaptiveResetSquare a c (k+1)
  let G:=4*(runningAbsMax a N)^2
  let H:=r*(2:ℝ)^(r-1)
  have hH:0≤ H:=by unfold H;positivity
  have hC:∀k,0≤ C k:=fun k=>adaptiveCompleted_nonneg a c k
  have hd:∀k,0≤ d k:=fun k=>adaptiveResetSquare_nonneg _ _ _
  have hInc:∀k,C (k+1)=C k+d k:=adaptiveCompleted_step a c
  have hB:∀k<N,d k≤ G:=fun k hk=>(adaptiveResetSquare_le_absMax _ _ _).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (runningAbsMax_nonneg _ _) (runningAbsMax_mono a (by omega)) 2) (by norm_num))
  have hPay:∀k<N,C (k+1)^r-C k^r≤ H*(C k^(r-1)*d k+G^(r-1)*d k):=by
    intro k hk
    refine (power_increment_upper (hC k) (adaptiveCompleted_mono a c (Nat.le_succ _)) hr).trans ?_
    change r*C (k+1)^(r-1)*(C (k+1)-C k)≤_
    rw [hInc,add_sub_cancel_left,show H*(C k^(r-1)*d k+G^(r-1)*d k)=r*((2:ℝ)^(r-1)*(C k^(r-1)+G^(r-1)))*d k by unfold H;ring]
    apply mul_le_mul_of_nonneg_right _ (hd k)
    apply mul_le_mul_of_nonneg_left _ (by linarith)
    exact (real_rpow_add_coarse (hC k) (hd k) (by linarith:0≤ r-1)).trans
      (mul_le_mul_of_nonneg_left (add_le_add_right (Real.rpow_le_rpow (hd k) (hB k hk) (by linarith)) _) (Real.rpow_nonneg (by norm_num) _))
  have hTel:∑k∈Finset.range N,(C (k+1)^r-C k^r)=C N^r:=by
    have h:=Finset.sum_range_sub (fun k=>C k^r) N
    change (∑k∈Finset.range N,(C (k+1)^r-C k^r))=C N^r-C 0^r at h
    rw [show C 0=0 from adaptiveCompleted_zero a c,Real.zero_rpow (by linarith:r≠0),sub_zero] at h
    exact h
  have hdSum:∑k∈Finset.range N,d k=C N:=by
    have h:∀J:ℕ,∑k∈Finset.range J,d k=C J:=by
      intro J
      induction J with
      | zero=>simp [C,adaptiveCompleted_zero]
      | succ J ih=>rw [Finset.sum_range_succ,ih,hInc]
    exact h N
  rw [←hTel]
  refine (Finset.sum_le_sum (fun k hk=>hPay k (Finset.mem_range.mp hk))).trans_eq ?_
  rw [←Finset.mul_sum,Finset.sum_add_distrib,←Finset.mul_sum,hdSum]
end
end R324

end

/-! ## R324.ActualAdaptiveBregmanEnergy -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Finset Real
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 2800000

def adaptiveBregmanReset (a:ℕ→ℝ)(c p:ℝ)(j:ℕ):ℝ:=
  if j=0 then 0 else if c*runningAbsMax a j < |a j-adaptiveHeld a c (j-1)| then
    powerBregman p (adaptiveHeld a c (j-1)) (a j) else 0
def adaptiveBregmanCompleted (a:ℕ→ℝ)(c p:ℝ)(N:ℕ):ℝ:=
  ∑j∈Finset.range (N+1),adaptiveBregmanReset a c p j
def adaptiveBregmanTotal (a:ℕ→ℝ)(c p:ℝ)(N:ℕ):ℝ:=
  adaptiveBregmanCompleted a c p N+powerBregman p (adaptiveHeld a c N) (a N)

lemma adaptiveBregmanReset_nonneg (a:ℕ→ℝ)(c:ℝ){p:ℝ}(hp:1<p)(j:ℕ):0≤ adaptiveBregmanReset a c p j:=by
  unfold adaptiveBregmanReset
  split_ifs <;> first | exact le_rfl | exact powerBregman_nonneg hp _ _
lemma adaptiveBregmanTotal_nonneg (a:ℕ→ℝ)(c:ℝ){p:ℝ}(hp:1<p)(N:ℕ):0≤ adaptiveBregmanTotal a c p N:=
  add_nonneg (Finset.sum_nonneg (fun j _=>adaptiveBregmanReset_nonneg a c hp j)) (powerBregman_nonneg hp _ _)
lemma adaptiveBregmanTotal_zero (a:ℕ→ℝ)(c p:ℝ):adaptiveBregmanTotal a c p 0=0:=by
  simp [adaptiveBregmanTotal,adaptiveBregmanCompleted,adaptiveBregmanReset,powerBregman,adaptiveHeld]
lemma adaptiveBregmanTotal_step (a:ℕ→ℝ)(c p:ℝ)(k:ℕ):
    adaptiveBregmanTotal a c p (k+1)=adaptiveBregmanTotal a c p k+
      (powerPhi p (a (k+1))-powerPhi p (a k))-powerGrad p (adaptiveHeld a c k)*(a (k+1)-a k):=by
  unfold adaptiveBregmanTotal adaptiveBregmanCompleted
  rw [Finset.sum_range_succ,adaptiveBregmanReset,if_neg (by omega),Nat.add_sub_cancel]
  rw [adaptiveHeld]
  split_ifs <;> unfold powerBregman <;> ring

lemma adaptiveCompleted_le_absMax (a:ℕ→ℝ)(c:ℝ)(N:ℕ):
    adaptiveCompletedEnergy a c N≤(N+1:ℝ)*(4*(runningAbsMax a N)^2):=by
  unfold adaptiveCompletedEnergy
  refine (Finset.sum_le_sum (g:=fun (_:ℕ)=>4*(runningAbsMax a N)^2) fun j hj=>?_).trans_eq ?_
  · exact (adaptiveResetSquare_le_absMax _ _ _).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (runningAbsMax_nonneg _ _) (runningAbsMax_mono a (Nat.le_of_lt_succ (Finset.mem_range.mp hj))) 2) (by norm_num))
  · simp [Finset.sum_const,nsmul_eq_mul]

lemma adaptive_completed_lt_two_budget (a:ℕ→ℝ)(c:ℝ){p:ℝ}(hp:1<p)(hp2:p≤2)(N:ℕ):
    (runningAbsMax a N)^(p-2)*adaptiveCompletedEnergy a c N≤
      (2/(p*(p-1)))*adaptiveBregmanTotal a c p N:=by
  let G:=runningAbsMax a N
  have hG0:0≤ G:=runningAbsMax_nonneg _ _
  have hP:0<p*(p-1):=mul_pos (by linarith) (by linarith)
  rcases eq_or_lt_of_le hG0 with hz|hG
  · have hC:adaptiveCompletedEnergy a c N=0:=le_antisymm (by
        have hh:=adaptiveCompleted_le_absMax a c N
        change adaptiveCompletedEnergy a c N≤(N+1:ℝ)*(4*G^2) at hh
        rw [←hz] at hh
        simpa using hh) (adaptiveCompleted_nonneg _ _ _)
    rw [hC,mul_zero]
    exact mul_nonneg (div_nonneg (by norm_num) (hP.le)) (adaptiveBregmanTotal_nonneg _ _ hp _)
  have hK:∀j≤ N,(1/2:ℝ)*lowerPowerCurvature p G*adaptiveResetSquare a c j≤ adaptiveBregmanReset a c p j:=by
    intro j hj
    unfold adaptiveResetSquare adaptiveBregmanReset
    by_cases hj0:j=0
    · simp [hj0]
    · rw [if_neg hj0,if_neg hj0]
      split_ifs with hr
      · exact powerBregman_strong_lower hp hp2 hG ((adaptiveHeld_bound a c (j-1)).trans (runningAbsMax_mono a (by omega))) (runningAbsMax_ge a hj)
      · simp
  have hS:(1/2:ℝ)*lowerPowerCurvature p G*adaptiveCompletedEnergy a c N≤ adaptiveBregmanCompleted a c p N:=by
    unfold adaptiveCompletedEnergy adaptiveBregmanCompleted
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun j hj=>hK j (Nat.le_of_lt_succ (Finset.mem_range.mp hj)))
  have hE:=hS.trans (show adaptiveBregmanCompleted a c p N≤ adaptiveBregmanTotal a c p N from
    le_add_of_nonneg_right (powerBregman_nonneg hp _ _))
  unfold lowerPowerCurvature at hE
  change G^(p-2)*adaptiveCompletedEnergy a c N≤_
  calc
    _=(2/(p*(p-1)))*((1/2:ℝ)*(p*(p-1)*G^(p-2))*adaptiveCompletedEnergy a c N):=by field_simp [hP.ne'] <;> ring
    _≤_:=mul_le_mul_of_nonneg_left hE (by positivity)

lemma adaptive_completed_power_lt_two_bound (a:ℕ→ℝ)(c:ℝ){p:ℝ}(hp:1<p)(hp2:p≤2)(N:ℕ):
    (adaptiveCompletedEnergy a c N)^(p/2)≤
      (2/(p*(p-1)))*adaptiveBregmanTotal a c p N+(runningAbsMax a N)^p:=by
  let G:=runningAbsMax a N
  let C:=adaptiveCompletedEnergy a c N
  have hG0:0≤ G:=runningAbsMax_nonneg _ _
  have hC:0≤ C:=adaptiveCompleted_nonneg _ _ _
  have hP:0<p:=by linarith
  have h1:0≤ p/2:=by positivity
  have h2:0≤1-p/2:=by linarith
  rcases eq_or_lt_of_le hG0 with hz|hG
  · have hh:=adaptiveCompleted_le_absMax a c N
    change C≤(N+1:ℝ)*(4*G^2) at hh
    have hC0:C=0:=le_antisymm (by simpa [←hz] using hh) hC
    change C^(p/2)≤_
    rw [hC0,Real.zero_rpow (ne_of_gt (div_pos hP (by norm_num)))]
    exact add_nonneg (mul_nonneg (div_nonneg (by norm_num) (mul_nonneg hP.le (by linarith))) (adaptiveBregmanTotal_nonneg _ _ hp _)) (Real.rpow_nonneg hG0 _)
  let Z:=G^(p-2)*C
  have hZ:0≤ Z:=mul_nonneg (Real.rpow_nonneg hG0 _) hC
  have he:C^(p/2)=Z^(p/2)*(G^p)^(1-p/2):=by
    unfold Z
    rw [Real.mul_rpow (Real.rpow_nonneg hG0 _) hC,←Real.rpow_mul hG0,←Real.rpow_mul hG0]
    rw [mul_comm (G^((p-2)*(p/2))) (C^(p/2)),mul_assoc,←Real.rpow_add hG]
    rw [show (p-2)*(p/2)+p*(1-p/2)=0 by ring,Real.rpow_zero,mul_one]
  change C^(p/2)≤_
  rw [he]
  calc
    _≤(Z+G^p)^(p/2)*(Z+G^p)^(1-p/2):=mul_le_mul
      (Real.rpow_le_rpow hZ (le_add_of_nonneg_right (Real.rpow_nonneg hG0 _)) h1)
      (Real.rpow_le_rpow (Real.rpow_nonneg hG0 _) (le_add_of_nonneg_left hZ) h2)
      (Real.rpow_nonneg (Real.rpow_nonneg hG0 _) _) (Real.rpow_nonneg (add_nonneg hZ (Real.rpow_nonneg hG0 _)) _)
    _=(Z+G^p)^(p/2+(1-p/2)):=(Real.rpow_add_of_nonneg (add_nonneg hZ (Real.rpow_nonneg hG0 _)) h1 h2).symm
    _=Z+G^p:=by rw [show p/2+(1-p/2)=1 by ring,Real.rpow_one]
    _≤_:=add_le_add_left (adaptive_completed_lt_two_budget a c hp hp2 N) _
end
end R324

end

/-! ## R324.ActualAdaptiveBregmanLp -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Finset Real
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 2800000
variable {X:Type*}[MeasurableSpace X]{μ:Measure X}{f:ℕ→X→ℝ}
lemma actual_cross_zero_Bregman_energy (hm:∀k,Measurable (f k))(hf:∀k,Integrable (f k) μ)
    {M c p:ℝ}(hM0:0≤ M)(hM:∀k x,|f k x|≤ M)(hp:1<p)(N:ℕ)
    (hCross:∀k,(∫x,powerGrad p (adaptiveHeld (fun i=>f i x) c k)*(f (k+1) x-f k x) ∂μ)=0):
    Integrable (fun x=>adaptiveBregmanTotal (fun i=>f i x) c p N) μ∧
      (∫x,adaptiveBregmanTotal (fun i=>f i x) c p N ∂μ)≤∫x,powerPhi p (f N x) ∂μ:=by
  let e:ℕ→X→ℝ:=fun k x=>adaptiveBregmanTotal (fun i=>f i x) c p k
  let H:ℕ→X→ℝ:=fun k x=>powerGrad p (adaptiveHeld (fun i=>f i x) c k)
  let d:ℕ→X→ℝ:=fun k x=>f (k+1) x-f k x
  let P:ℕ→X→ℝ:=fun k x=>powerPhi p (f k x)
  have hP:∀k,Integrable (P k) μ:=fun k=>integrable_power_of_bounded (hf k) (hM k) hM0 hp.le
  have hD:∀k,Integrable (d k) μ:=fun k=>(hf _).sub (hf _)
  have hHm:∀k,Measurable (H k):=fun k=>(powerGrad_measurable p).comp (adaptiveHeld_measurable hm c k)
  have hHb:∀k x,|H k x|≤ p*M^(p-1):=by
    intro k x
    unfold H
    rw [powerGrad_abs hp]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) ((adaptiveHeld_bound _ _ _).trans
      (runningAbsMax_le _ (fun j=>hM j x) _)) (by linarith)) (by linarith)
  have hHd:∀k,Integrable (fun x=>H k x*d k x) μ:=fun k=>by
    simpa only [mul_comm] using (hD k).bdd_mul_uniform (hHm k).aestronglyMeasurable
      ⟨p*M^(p-1),fun x=>by simpa only [Real.norm_eq_abs] using hHb k x⟩
  have he:∀k,e (k+1)=(fun x=>e k x+(P (k+1) x-P k x)-H k x*d k x):=fun k=>funext fun x=>adaptiveBregmanTotal_step _ _ _ _
  have hI:∀k,Integrable (e k) μ:=by
    intro k
    induction k with
    | zero=>simpa [e,adaptiveBregmanTotal_zero] using (integrable_zero X ℝ μ)
    | succ k ih=>rw [he];exact (ih.add ((hP _).sub (hP _))).sub (hHd k)
  have hB:∀k,(∫x,e k x ∂μ)≤∫x,P k x ∂μ:=by
    intro k
    induction k with
    | zero=>
      rw [show e 0=(fun _=>0) from funext fun x=>adaptiveBregmanTotal_zero _ _ _]
      simp only [integral_zero]
      exact integral_nonneg fun x=>Real.rpow_nonneg (abs_nonneg _) _
    | succ k ih=>
      rw [he]
      have hE:=integral_sub ((hI k).add ((hP (k+1)).sub (hP k))) (hHd k)
      simp only [Pi.add_apply,Pi.sub_apply] at hE
      have hAdd:=integral_add (hI k) ((hP (k+1)).sub (hP k))
      have hSub:=integral_sub (hP (k+1)) (hP k)
      simp only [Pi.add_apply,Pi.sub_apply] at hAdd hSub
      rw [hE,hAdd,hSub,
        show (∫x,H k x*d k x ∂μ)=0 from hCross k,sub_zero]
      linarith
  exact ⟨hI N,hB N⟩

theorem actual_adaptive_completed_Lp_below_two (hm:∀k,Measurable (f k))(hf:∀k,Integrable (f k) μ)
    {M c p:ℝ}(hM0:0≤ M)(hM:∀k x,|f k x|≤ M)(hp:1<p)(hp2:p≤2)(N:ℕ)
    (hCross:∀k,(∫x,powerGrad p (adaptiveHeld (fun i=>f i x) c k)*(f (k+1) x-f k x) ∂μ)=0)
    (hMax:(∫⁻x,ENNReal.ofReal ((runningAbsMax (fun i=>f i x) N)^p) ∂μ)≤
      heatMaxLpC p*(∫⁻x,ENNReal.ofReal (|f N x|^p) ∂μ)):
    (∫⁻x,ENNReal.ofReal ((adaptiveCompletedEnergy (fun i=>f i x) c N)^(p/2)) ∂μ)≤
      (ENNReal.ofReal (2/(p*(p-1)))+heatMaxLpC p)*(∫⁻x,ENNReal.ofReal (|f N x|^p) ∂μ):=by
  obtain ⟨hI,hB⟩:=actual_cross_zero_Bregman_energy hm hf hM0 hM hp N hCross
  have hN:∀x,0≤ adaptiveBregmanTotal (fun i=>f i x) c p N:=fun x=>adaptiveBregmanTotal_nonneg _ _ hp _
  let C:=2/(p*(p-1))
  have hC:0<C:=div_pos (by norm_num) (mul_pos (by linarith) (by linarith))
  let G:=fun x=>runningAbsMax (fun i=>f i x) N
  let e:=fun x=>adaptiveBregmanTotal (fun i=>f i x) c p N
  have hEm:Measurable e:=by
    unfold e adaptiveBregmanTotal adaptiveBregmanCompleted
    apply Measurable.add
    · exact Finset.measurable_sum _ (fun j _=>by
        unfold adaptiveBregmanReset
        by_cases hj:j=0
        · simp [hj]
        · simp only [if_neg hj]
          apply Measurable.ite (measurableSet_lt (measurable_const.mul (runningAbsMax_measurable hm j))
            ((hm j).sub (adaptiveHeld_measurable hm c (j-1))).abs)
          unfold powerBregman
          exact (((powerPhi_measurable p).comp (hm j)).sub ((powerPhi_measurable p).comp (adaptiveHeld_measurable hm c (j-1)))).sub
            (((powerGrad_measurable p).comp (adaptiveHeld_measurable hm c (j-1))).mul ((hm j).sub (adaptiveHeld_measurable hm c (j-1))))
          exact measurable_const)
    · unfold powerBregman
      exact (((powerPhi_measurable p).comp (hm N)).sub ((powerPhi_measurable p).comp (adaptiveHeld_measurable hm c N))).sub
        (((powerGrad_measurable p).comp (adaptiveHeld_measurable hm c N)).mul ((hm N).sub (adaptiveHeld_measurable hm c N)))
  have hFp:Integrable (fun x=>|f N x|^p) μ:=integrable_power_of_bounded (hf N) (hM N) hM0 hp.le
  have hE:(∫⁻x,ENNReal.ofReal (e x) ∂μ)≤∫⁻x,ENNReal.ofReal (|f N x|^p) ∂μ:=by
    rw [←ofReal_integral_eq_lintegral_ofReal hI (Eventually.of_forall hN),
      ←ofReal_integral_eq_lintegral_ofReal hFp (Eventually.of_forall fun _=>Real.rpow_nonneg (abs_nonneg _) _)]
    exact ENNReal.ofReal_le_ofReal hB
  have hPt:∀x,ENNReal.ofReal ((adaptiveCompletedEnergy (fun i=>f i x) c N)^(p/2))≤
      ENNReal.ofReal C*ENNReal.ofReal (e x)+ENNReal.ofReal ((G x)^p):=by
    intro x
    refine (ENNReal.ofReal_le_ofReal (adaptive_completed_power_lt_two_bound (fun i=>f i x) c hp hp2 N)).trans_eq ?_
    change ENNReal.ofReal (C*e x+(G x)^p)=_
    rw [ENNReal.ofReal_add (mul_nonneg hC.le (hN x)) (Real.rpow_nonneg (runningAbsMax_nonneg _ _) _),ENNReal.ofReal_mul hC.le]
  refine (lintegral_mono hPt).trans ?_
  rw [lintegral_add_left (f:=fun x=>ENNReal.ofReal C*ENNReal.ofReal (e x)) (measurable_const.mul hEm.ennreal_ofReal) _,lintegral_const_mul _ hEm.ennreal_ofReal]
  exact (add_le_add (mul_le_mul_right hE _) hMax).trans_eq (by unfold C;ring)

theorem actual_heatPath_adaptive_completed_Lp_below_two {n:ℕ}(s:ℕ→ℝ≥0)(hs:Antitone s){g:Plane→ℝ}
    (hmg:Measurable g)(hg:Integrable g){M c p:ℝ}(hM:∀x,|g x|≤ M)(hp:1<p)(hp2:p≤2):
    (∫⁻z,ENNReal.ofReal ((adaptiveCompletedEnergy (fun i=>heatPath s g i z) c (n+1))^(p/2)) ∂gaussianPathMeasure n s)≤
      (ENNReal.ofReal (2/(p*(p-1)))+heatMaxLpC p)*(∫⁻z,ENNReal.ofReal (|heatPath s g (n+1) z|^p) ∂gaussianPathMeasure n s):=by
  have hM0:0≤ M:=(abs_nonneg (g 0)).trans (hM 0)
  apply actual_adaptive_completed_Lp_below_two (fun k=>heatPath_measurable s hmg k)
    (fun k=>heatPath_integrable s hmg hg hM k) hM0 (heatPath_bound s hmg hM) hp hp2 (n+1) _
    (actual_heatPath_max_Lp s hs hmg hg hM hp)
  intro k
  let B:=fun z:Plane×(Fin (n+1)→Plane)=>powerGrad p (adaptiveHeld (fun j=>heatPath s g j z) c k)
  apply actual_heatPath_cross_zero s hs hmg hg hM k B
    ((powerGrad_measurable p).comp (adaptiveHeld_measurable (fun j=>heatPath_measurable s hmg j) c k))
    (fun z=>by unfold B;rw [powerGrad_abs hp];exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _)
      ((adaptiveHeld_bound _ _ _).trans (runningAbsMax_le _ (fun j=>heatPath_bound s hmg hM j z) _)) (by linarith)) (by linarith))
  intro i hi x z t
  unfold B
  congr 1
  apply adaptiveHeld_prefix_congr
  intro j hj
  exact heatPath_update_before s g x z i t (hj.trans_eq hi.symm)
end
end R324

end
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

/-! ## R324.ActualHeatPairSquareLp -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Finset Real
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 3400000
lemma heatScale_succ_four (j:ℤ):heatScale (j+1)=4*heatScale j:=by
  unfold heatScale
  rw [zpow_add₀ (by norm_num:(2:ℝ≥0)≠0),zpow_one,mul_pow]
  norm_num [mul_comm]
def heatPairDifference (u v:ℝ≥0)(j:ℤ)(f:Plane→ℂ)(x:Plane):ℂ:=
  heatConvolution (u*heatScale j) f x-heatConvolution (v*heatScale j) f x
lemma heatPairTime_monotone {n:ℕ}(a:ℤ)(u v:ℝ≥0)(huv:u≤ v)(hv:v≤4*u):
    Monotone (fun i:Fin (2*n+1)=>(if i.val%2=0 then u else v)*heatScale (a+(i.val/2:ℕ))) :=by
  intro i j hij
  dsimp only
  have hI:i.val≤ j.val:=hij
  have hQ:i.val/2≤ j.val/2:=Nat.div_le_div_right hI
  by_cases he:i.val/2=j.val/2
  · have hR:i.val%2≤ j.val%2:=by omega
    have hS:(if i.val%2=0 then u else v)≤(if j.val%2=0 then u else v):=by
      split_ifs <;> first | exact le_rfl | exact huv | omega
    rw [he]
    exact mul_le_mul_left hS _
  · have hQ':i.val/2+1≤ j.val/2:=by omega
    have hs:heatScale (a+(i.val/2:ℕ)+1)≤ heatScale (a+(j.val/2:ℕ)):=heatScale_mono (by push_cast; omega)
    have hI':(if i.val%2=0 then u else v)≤ v:=by split_ifs <;> first | exact le_rfl | exact huv
    have hJ':u≤(if j.val%2=0 then u else v):=by split_ifs <;> first | exact le_rfl | exact huv
    calc
      _≤ v*heatScale (a+(i.val/2:ℕ)):=mul_le_mul_left hI' _
      _≤(4*u)*heatScale (a+(i.val/2:ℕ)):=mul_le_mul_left hv _
      _=u*heatScale (a+(i.val/2:ℕ)+1):=by rw [heatScale_succ_four];ring
      _≤ u*heatScale (a+(j.val/2:ℕ)):=mul_le_mul_right hs _
      _≤_:=mul_le_mul_left hJ' _

/-- Genuine heat ℓ² estimate at independently scaled dyadic pairs,
whose endpoints interlace because v≤4u. All finite sparse j subsets
are embedded as actual adjacent intervals, without arbitrary pair
assumptions. -/
theorem actual_heatPairDifference_square_Lp (u v:ℝ≥0)(huv:u≤ v)(hv:v≤4*u)(S:Finset ℤ)
    {f:Plane→ℂ}(hmf:Measurable f)(hf:Integrable f){M p:ℝ}(hM:∀x,‖f x‖≤ M)(hp:1<p):
    (∫⁻x,(∑j∈S,ENNReal.ofReal (‖heatPairDifference u v j f x‖^2))^(p/2))≤
      2*2^(p/2)*heatAdaptiveLpC p*(∫⁻x,ENNReal.ofReal (‖f x‖^p)):=by
  by_cases hs:S.Nonempty
  · let a:=S.min' hs
    let b:=S.max' hs
    let n:ℕ:=(b-a+1).toNat
    have hn:(n:ℤ)=b-a+1:=Int.toNat_of_nonneg (by linarith [Finset.min'_le S b (Finset.max'_mem _ _)])
    let t:Time (2*n)→ℝ≥0:=fun i=>(if i.val%2=0 then u else v)*heatScale (a+(i.val/2:ℕ))
    have ht:Monotone t:=heatPairTime_monotone a u v huv hv
    have h:=actual_complex_heat_monotone_square_Lp t ht hmf hf hM hp
    refine (lintegral_mono (fun x=>?_)).trans h
    unfold squareMoment
    apply ENNReal.rpow_le_rpow _ (by positivity)
    let e:=fun i:Fin n=>(⟨2*i.val,by omega⟩:Fin (2*n))
    have hInject:Function.Injective e:=fun i j he=>Fin.ext (by have hh:=congrArg Fin.val he;unfold e at hh;dsimp at hh;omega)
    let B:=fun i:Fin (2*n)=>ENNReal.ofReal (‖heatConvolution (t i.succ) f x-heatConvolution (t i.castSucc) f x‖^2)
    have he:∀i:Fin n,B (e i)=ENNReal.ofReal (‖heatPairDifference u v (a+(i.val:ℤ)) f x‖^2):=by
      intro i
      have hu:t (e i).castSucc=u*heatScale (a+(i.val:ℤ)):=by
        change (if (2*i.val)%2=0 then u else v)*heatScale (a+((2*i.val)/2:ℕ))=_
        rw [show (2*i.val)%2=0 by omega,if_pos rfl,show (2*i.val)/2=i.val by omega]
      have hv':t (e i).succ=v*heatScale (a+(i.val:ℤ)):=by
        change (if (2*i.val+1)%2=0 then u else v)*heatScale (a+((2*i.val+1)/2:ℕ))=_
        rw [if_neg (show (2*i.val+1)%2≠0 by omega),show (2*i.val+1)/2=i.val by omega]
      unfold B heatPairDifference
      rw [hu,hv',norm_sub_rev]
    have hPay:∑i:Fin n,ENNReal.ofReal (‖heatPairDifference u v (a+(i.val:ℤ)) f x‖^2)≤∑i:Fin (2*n),B i:=by
      simp_rw [←he]
      rw [←Finset.sum_image (f:=B) hInject.injOn]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _=>bot_le)
    refine le_trans ?_ hPay
    let k:=fun i:Fin n=>a+(i.val:ℤ)
    have hInj:Function.Injective k:=fun i j h=>Fin.ext (by unfold k at h;exact_mod_cast add_left_cancel h)
    change (∑j∈S,ENNReal.ofReal (‖heatPairDifference u v j f x‖^2))≤∑i:Fin n,ENNReal.ofReal (‖heatPairDifference u v (k i) f x‖^2)
    rw [←Finset.sum_image (f:=fun j=>ENNReal.ofReal (‖heatPairDifference u v j f x‖^2)) hInj.injOn]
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

