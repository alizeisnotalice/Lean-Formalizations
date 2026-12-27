module

public import R324.ActualPositiveDualLp
public import R324.ActualJointJumpAverageLp
public import R324.ActualAngularSymbolLinearity
public import R324.ActualComplexDualLp
public import R324.ActualFiniteMinkowski
public import R324.ActualPredictablePowerMax
public import R324.ActualAdaptiveGreedy

/-! ## R324.ActualHeatJumpLp -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Finset Real
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 3400000

lemma fixedCompleted_jump_bound (a:ℕ→ℝ){c:ℝ}(hc:0≤c)(N:ℕ):
    c^2*(finiteJumpCount (fun i:Time N=>a i.val) (2*c):ℝ)≤fixedCompletedEnergy a c N:=by
  let b:Time N→ℝ:=fun i=>a i.val
  have hC:finiteJumpCount b (2*c)≤(acceptedTimes b c).card:=finiteJumpCount_le_greedyStops b hc
  have hE:=greedyStops_energy_bound b hc
  have hC':(finiteJumpCount b (2*c):ℝ)≤((acceptedTimes b c).card:ℝ):=by exact_mod_cast hC
  refine (mul_le_mul_of_nonneg_left hC' (sq_nonneg c)).trans ?_
  rw [fixedCompleted_eq,completedEnergy_finite_eq a c (N:=N) (k:=N) le_rfl]
  exact hE

theorem actual_heatPath_fixed_completed_Lp {n:ℕ}(s:ℕ→ℝ≥0)(hs:Antitone s){g:Plane→ℝ}
    (hmg:Measurable g)(hg:Integrable g){M c p:ℝ}(hM:∀x,|g x|≤M)(hc:0≤c)(hp:1<p):
    (∫⁻z,ENNReal.ofReal ((fixedCompletedEnergy (fun i=>heatPath s g i z) c (n+1))^(p/2)) ∂gaussianPathMeasure n s)≤
      heatAdaptiveLpC p*(∫⁻z,ENNReal.ofReal (|heatPath s g (n+1) z|^p) ∂gaussianPathMeasure n s):=by
  unfold heatAdaptiveLpC
  split_ifs with h
  · exact actual_heatPath_fixed_completed_Lp_below_two s hs hmg hg hM hp h
  · have ht:=actual_heatPath_fixed_completed_Lp_above_two (n:=n) s hs hmg hg hM hc (r:=p/2) (by linarith)
    rw [show 2*(p/2)=p by ring] at ht
    exact ht

theorem actual_heatPath_jump_Lp {n:ℕ}(s:ℕ→ℝ≥0)(hs:Antitone s){g:Plane→ℝ}
    (hmg:Measurable g)(hg:Integrable g){M c p:ℝ}(hM:∀x,|g x|≤M)(hc:0<c)(hp:1<p):
    ENNReal.ofReal (c^p)*(∫⁻z,(finiteJumpCount (fun i:Time (n+1)=>heatPath s g i.val z) (2*c):ℝ≥0∞)^(p/2) ∂gaussianPathMeasure n s)≤
      heatAdaptiveLpC p*(∫⁻z,ENNReal.ofReal (|heatPath s g (n+1) z|^p) ∂gaussianPathMeasure n s):=by
  let N:=fun z:Plane×(Fin (n+1)→Plane)=>finiteJumpCount (fun i:Time (n+1)=>heatPath s g i.val z) (2*c)
  have hN:Measurable (fun z=>(N z:ℝ≥0∞)):=jumpCount_ennreal_measurable _ (fun i=>heatPath_measurable s hmg i.val) _
  have hPt:∀z,ENNReal.ofReal (c^p)*(N z:ℝ≥0∞)^(p/2)≤ENNReal.ofReal ((fixedCompletedEnergy (fun i=>heatPath s g i z) c (n+1))^(p/2)):=by
    intro z
    have h:=Real.rpow_le_rpow (mul_nonneg (sq_nonneg c) (Nat.cast_nonneg _)) (fixedCompleted_jump_bound (fun i=>heatPath s g i z) hc.le (n+1)) (show 0≤p/2 by positivity)
    rw [Real.mul_rpow (sq_nonneg c) (Nat.cast_nonneg _),←Real.rpow_natCast,←Real.rpow_mul hc.le] at h
    norm_num at h
    rw [show 2*(p/2)=p by ring] at h
    have hE:=ENNReal.ofReal_le_ofReal h
    rw [ENNReal.ofReal_mul (Real.rpow_nonneg hc.le _),←ENNReal.ofReal_rpow_of_nonneg (Nat.cast_nonneg _) (show 0≤p/2 by positivity)] at hE
    norm_cast at hE
    try exact hE
  rw [←lintegral_const_mul _ (hN.pow_const (p/2))]
  exact (lintegral_mono hPt).trans (actual_heatPath_fixed_completed_Lp s hs hmg hg hM hc.le hp)

def heatJumpR (p:ℝ):ℝ:=max 1 (2/p)
lemma heatJumpR_one_le (p:ℝ):1≤heatJumpR p:=le_max_left _ _
lemma heatJumpR_lt_two {p:ℝ}(hp:1<p):heatJumpR p<2:=max_lt (by norm_num) ((div_lt_iff₀ (by linarith)).2 (by linarith))
lemma heatJumpR_mul_half {p:ℝ}(hp:1<p):1≤heatJumpR p*(p/2):=by
  exact (show (2/p)*(p/2)=1 by field_simp).ge.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

/-- True heat path joint jump at all p>1, including probability averaging
where no fiberwise bound is asserted. -/
theorem actual_heatReal_long_jump_Lp {n:ℕ}(s:ℕ→ℝ≥0)(hs:Antitone s)(hEnd:s (n+1)=0)
    {f:Plane→ℝ}(hmf:Measurable f)(hf:Integrable f){M lam J p:ℝ}(hM:∀x,|f x|≤M)
    (hlam:0<lam)(hJ:0<J)(hp:1<p)
    (hBudget:heatAdaptiveLpC p*(∫⁻x,ENNReal.ofReal (|f x|^p))≤ENNReal.ofReal ((J/2)^p)):
    positiveMoment volume (p/2) (fun x=>(finiteJumpCount (fun i:Time (n+1)=>heatReal (s i.val+s i.val) f x) (4*lam):ℝ≥0∞))≤
      ENNReal.ofReal ((J/lam)^(2*min 1 (p/2)))*geometricJumpFactor (heatJumpR p) (p/2):=by
  let ν:=gaussianNoise n s
  let a:(Fin (n+1)→Plane)×Plane→Time (n+1)→ℝ:=fun z i=>rootedHeatPath s f i.val z
  have ha:∀i,Measurable (fun z=>a z i):=fun i=>rootedHeatPath_measurable s hmf i.val
  have hi:∀x i,Integrable (fun z=>a (z,x) i) ν:=by
    intro x i
    apply (integrable_const M).mono' ((ha i).comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
    apply Eventually.of_forall
    intro z
    have hh:=heatPath_bound s hmf hM i.val (x+(∑j:Fin (n+1),z j),z)
    simpa only [a,rootedHeatPath,Real.norm_eq_abs,Function.comp_apply,id_eq] using hh
  have hp0:0<p:=by linarith
  have hJump:∀u,0<u→positiveMoment (ν.prod volume) (p/2) (fun z=>(finiteJumpCount (a z) u:ℝ≥0∞))≤
      ENNReal.ofReal ((J/u)^(2*min 1 (p/2))):=by
    intro u hu
    rw [positiveMoment_le_iff _ (by positivity)]
    let F:Plane×(Fin (n+1)→Plane)→ℝ≥0∞:=fun z=>(finiteJumpCount (fun i:Time (n+1)=>heatPath s f i.val z) u:ℝ≥0∞)^(p/2)
    have hmF:Measurable F:=(jumpCount_ennreal_measurable _ (fun i=>heatPath_measurable s hmf i.val) _).pow_const _
    change (∫⁻z,F (z.2+(∑i:Fin (n+1),z.1 i),z.1) ∂ν.prod volume)≤_
    rw [actual_shifted_path_lintegral s F hmF]
    have hh:=actual_heatPath_jump_Lp (n:=n) s hs hmf hf hM (c:=u/2) (by positivity) hp
    rw [show 2*(u/2)=u by ring,actual_terminal_path_energy_Lp s hEnd f hmf p] at hh
    have hP:ENNReal.ofReal ((u/2)^p)*(∫⁻z,F z ∂gaussianPathMeasure n s)≤ENNReal.ofReal ((J/2)^p):=hh.trans hBudget
    have hEq:ENNReal.ofReal ((J/2)^p)=ENNReal.ofReal ((u/2)^p)*ENNReal.ofReal ((J/u)^p):=by
      rw [←ENNReal.ofReal_mul (Real.rpow_nonneg (by positivity) _),←Real.mul_rpow (by positivity) (by positivity)]
      congr 2
      field_simp <;> ring
    rw [hEq] at hP
    have hRaw:∫⁻z,F z ∂gaussianPathMeasure n s≤ENNReal.ofReal ((J/u)^p):=
      (ENNReal.mul_le_mul_iff_right (ne_of_gt (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos (by positivity) _))) ENNReal.ofReal_ne_top).1 hP
    refine hRaw.trans_eq ?_
    rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (by positivity) _) (by positivity),←Real.rpow_mul (by positivity)]
    congr 2
    rcases le_total (p/2) 1 with h|h
    · rw [min_eq_right h,max_eq_left h];ring
    · rw [min_eq_left h,max_eq_right h];ring
  have hh:=actual_joint_normalized_jump_average volume ν a ha hi (r:=heatJumpR p) (s:=p/2)
    (heatJumpR_one_le _) (heatJumpR_lt_two hp) (by positivity) (heatJumpR_mul_half hp) hlam hJ hJump
  have he:∀x i,(∫z,a (z,x) i ∂ν)=heatReal (s i.val+s i.val) f x:=fun x i=>
    actual_rootedHeatPath_average s hs hEnd hmf hM (Nat.le_of_lt_succ i.isLt) x
  simp_rw [he] at hh
  exact hh
end
end R324

end

/-! ## R324.ActualHeatSequenceJumpLp -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Finset Real Complex
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 2600000
variable {N:ℕ}
theorem actual_heatReal_antitone_sequence_jump_Lp (t:Time N→ℝ≥0)(ht:Antitone t)
    {f:Plane→ℝ}(hmf:Measurable f)(hf:Integrable f){M lam J p:ℝ}(hM:∀x,|f x|≤M)
    (hlam:0<lam)(hJ:0<J)(hp:1<p)
    (hBudget:heatAdaptiveLpC p*(∫⁻x,ENNReal.ofReal (|f x|^p))≤ENNReal.ofReal ((J/2)^p)):
    positiveMoment volume (p/2) (fun x=>(finiteJumpCount (fun i:Time N=>heatReal (t i) f x) lam:ℝ≥0∞))≤
      ENNReal.ofReal ((J/(lam/4))^(2*min 1 (p/2)))*geometricJumpFactor (heatJumpR p) (p/2):=by
  let s:=reversedHalfTimes t
  have hs:=reversedHalfTimes_antitone ht
  have hh:=actual_heatReal_long_jump_Lp (n:=N) s hs (reversedHalfTimes_end t) hmf hf hM (lam:=lam/4) (by positivity) hJ hp hBudget
  rw [show 4*(lam/4)=lam by ring] at hh
  refine (positiveMoment_mono volume (by positivity:p/2>0) (fun x=>?_)).trans hh
  have he:∀i:Time N,heatReal (t i) f x=heatReal (s (Fin.castSucc i).val+s (Fin.castSucc i).val) f x:=by
    intro i
    unfold s
    change heatReal (t i) f x=heatReal (reversedHalfTimes t i.val+reversedHalfTimes t i.val) f x
    rw [reversedHalfTimes_twice]
  simp_rw [he]
  exact_mod_cast finiteJumpCount_subsequence (fun i:Time (N+1)=>heatReal (s i.val+s i.val) f x)
    Fin.castSucc (fun i j hij=>hij) lam

theorem actual_heatReal_monotone_sequence_jump_Lp (t:Time N→ℝ≥0)(ht:Monotone t)
    {f:Plane→ℝ}(hmf:Measurable f)(hf:Integrable f){M lam J p:ℝ}(hM:∀x,|f x|≤M)
    (hlam:0<lam)(hJ:0<J)(hp:1<p)
    (hBudget:heatAdaptiveLpC p*(∫⁻x,ENNReal.ofReal (|f x|^p))≤ENNReal.ofReal ((J/2)^p)):
    positiveMoment volume (p/2) (fun x=>(finiteJumpCount (fun i:Time N=>heatReal (t i) f x) lam:ℝ≥0∞))≤
      ENNReal.ofReal ((J/(lam/4))^(2*min 1 (p/2)))*geometricJumpFactor (heatJumpR p) (p/2):=by
  have hA:Antitone (fun i:Time N=>t i.rev):=fun i j hij=>ht (Fin.rev_le_rev.mpr hij)
  have hh:=actual_heatReal_antitone_sequence_jump_Lp (fun i:Time N=>t i.rev) hA hmf hf hM hlam hJ hp hBudget
  have he:∀x:Plane,finiteJumpCount (fun i:Time N=>heatReal (t i.rev) f x) lam=
    finiteJumpCount (fun i:Time N=>heatReal (t i) f x) lam:=fun x=>finiteJumpCount_reverse_eq (fun i:Time N=>heatReal (t i) f x) lam
  simp_rw [he] at hh
  exact hh
theorem actual_complex_heat_sequence_jump_Lp (t:Time N→ℝ≥0)(ht:Monotone t)
    {f:Plane→ℂ}(hmf:Measurable f)(hf:Integrable f){M lam J p:ℝ}(hM:∀x,‖f x‖≤M)
    (hlam:0<lam)(hJ:0<J)(hp:1<p)
    (hBudget:heatAdaptiveLpC p*(∫⁻x,ENNReal.ofReal (‖f x‖^p))≤ENNReal.ofReal ((J/2)^p)):
    positiveMoment volume (p/2) (fun x=>(finiteJumpCount (fun i:Time N=>heatConvolution (t i) f x) lam:ℝ≥0∞))≤
      2*ENNReal.ofReal ((J/(lam/8))^(2*min 1 (p/2)))*geometricJumpFactor (heatJumpR p) (p/2):=by
  let fr:Plane→ℝ:=fun x=>(f x).re
  let fi:Plane→ℝ:=fun x=>(f x).im
  have hmr:Measurable fr:=Complex.continuous_re.measurable.comp hmf
  have hmi:Measurable fi:=Complex.continuous_im.measurable.comp hmf
  have hr:Integrable fr:=Complex.reCLM.integrable_comp hf
  have hi:Integrable fi:=Complex.imCLM.integrable_comp hf
  have hMr:∀x,|fr x|≤M:=fun x=>(Complex.abs_re_le_norm _).trans (hM _)
  have hMi:∀x,|fi x|≤M:=fun x=>(Complex.abs_im_le_norm _).trans (hM _)
  have hBr:heatAdaptiveLpC p*(∫⁻x,ENNReal.ofReal (|fr x|^p))≤ENNReal.ofReal ((J/2)^p):=
    (mul_le_mul_right (lintegral_mono fun x=>ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (abs_nonneg _) (Complex.abs_re_le_norm _) (by linarith))) _).trans hBudget
  have hBi:heatAdaptiveLpC p*(∫⁻x,ENNReal.ofReal (|fi x|^p))≤ENNReal.ofReal ((J/2)^p):=
    (mul_le_mul_right (lintegral_mono fun x=>ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (abs_nonneg _) (Complex.abs_im_le_norm _) (by linarith))) _).trans hBudget
  have hhR:=actual_heatReal_monotone_sequence_jump_Lp t ht hmr hr hMr (lam:=lam/2) (by positivity) hJ hp hBr
  have hhI:=actual_heatReal_monotone_sequence_jump_Lp t ht hmi hi hMi (lam:=lam/2) (by positivity) hJ hp hBi
  let R:Plane→ℝ≥0∞:=fun x=>(finiteJumpCount (fun i:Time N=>heatReal (t i) fr x) (lam/2):ℝ≥0∞)
  let I:Plane→ℝ≥0∞:=fun x=>(finiteJumpCount (fun i:Time N=>heatReal (t i) fi x) (lam/2):ℝ≥0∞)
  have hmR:Measurable R:=jumpCount_ennreal_measurable _ (fun i=>heatReal_measurable _ hmr) _
  have hmI:Measurable I:=jumpCount_ennreal_measurable _ (fun i=>heatReal_measurable _ hmi) _
  have hPoint:∀x:Plane,(finiteJumpCount (fun i:Time N=>heatConvolution (t i) f x) lam:ℝ≥0∞)≤R x+I x:=by
    intro x
    have h:=finiteJumpCount_complex_split (fun i:Time N=>heatConvolution (t i) f x) (lam/2)
    rw [show 2*(lam/2)=lam by ring] at h
    simp_rw [heatConvolution_re _ hmf hM,heatConvolution_im _ hmf hM] at h
    unfold R I fr fi
    exact_mod_cast h
  refine (positiveMoment_mono volume (by positivity:p/2>0) hPoint).trans
    ((positiveMoment_add volume (by positivity:p/2>0) hmR hmI).trans ?_)
  rw [show lam/2/4=lam/8 by ring] at hhR hhI
  exact (add_le_add hhR hhI).trans_eq (by ring)
end
end R324

end

/-! ## R324.ActualHeatJumpUnnormalizedLp -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Real
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 3300000
lemma boundedData_power_finite {f:Plane→ℂ}(hf:BoundedData volume f){p:ℝ}(hp:1<p):
    (∫⁻x,ENNReal.ofReal (‖f x‖^p))≠⊤:=by
  obtain ⟨hm,hi,M,hM,hB⟩:=hf
  have hI:Integrable (fun x=>‖f x‖^p):=by
    apply (hi.norm.const_mul (M^(p-1))).mono' (hm.norm.pow_const p).aestronglyMeasurable
    apply Eventually.of_forall
    intro x
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    have hExp:‖f x‖^(p-1)≤M^(p-1):=Real.rpow_le_rpow (norm_nonneg _) (hB x) (by linarith)
    calc
      _=‖f x‖^(p-1+1):=by congr 1;ring
      _=‖f x‖^(p-1)*‖f x‖:=by rw [Real.rpow_add_of_nonneg (norm_nonneg _) (by linarith:0≤p-1) (by norm_num:0≤(1:ℝ)),Real.rpow_one]
      _≤_:=mul_le_mul_of_nonneg_right hExp (norm_nonneg _)
  exact (ofReal_integral_eq_lintegral_ofReal hI (Eventually.of_forall fun _=>Real.rpow_nonneg (norm_nonneg _) _)).symm ▸ ENNReal.ofReal_ne_top

lemma min_max_mul_self (s:ℝ):min 1 s*max 1 s=s:=by
  rcases le_total 1 s with h|h
  · rw [min_eq_left h,max_eq_right h,one_mul]
  · rw [min_eq_right h,max_eq_left h,mul_one]
def heatJumpUnnormalizedC (p:ℝ):ℝ≥0∞:=
  (2*geometricJumpFactor (heatJumpR p) (p/2))^(max 1 (p/2))*16^p*heatAdaptiveLpC p
lemma heatJumpUnnormalizedC_finite {p:ℝ}(hp:1<p):heatJumpUnnormalizedC p≠⊤:=by
  have hR:=heatJumpR_lt_two hp
  unfold heatJumpUnnormalizedC
  exact ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by positivity)
    (ENNReal.mul_ne_top (by norm_num) (geometricJumpFactor_ne_top (by linarith) hR)))
    (ENNReal.rpow_ne_top_of_nonneg (by linarith) (by norm_num))) (heatAdaptiveLpC_ne_top p)

lemma heatJump_normalization (p lam J:ℝ)(hp:1<p)(hlam:0<lam)(hJ:0<J):
    (ENNReal.ofReal (lam^2))^(p/2)*
      (2*ENNReal.ofReal ((J/(lam/8))^(2*min 1 (p/2)))*geometricJumpFactor (heatJumpR p) (p/2))^(max 1 (p/2))=
      (2*geometricJumpFactor (heatJumpR p) (p/2))^(max 1 (p/2))*ENNReal.ofReal ((8*J)^p):=by
  let s:=p/2
  let a:=min 1 s
  let b:=max 1 s
  let c:=geometricJumpFactor (heatJumpR p) s
  have hs:0<s:=by unfold s;linarith
  have ha:0≤a:=le_min (by norm_num) hs.le
  have hb:0≤b:=le_trans (by norm_num:0≤(1:ℝ)) (le_max_left _ _)
  change (ENNReal.ofReal (lam^2))^s*(2*ENNReal.ofReal ((J/(lam/8))^(2*a))*c)^b=
    (2*c)^b*ENNReal.ofReal ((8*J)^p)
  rw [show (2:ℝ≥0∞)*ENNReal.ofReal ((J/(lam/8))^(2*a))*c=
     (2*c)*ENNReal.ofReal ((J/(lam/8))^(2*a)) by ring,
    ENNReal.mul_rpow_of_nonneg _ _ hb,
    ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (by positivity) _) hb,
    ←Real.rpow_mul (by positivity),show (2*a)*b=p by unfold a b s;rw [mul_assoc,min_max_mul_self];ring,
    ENNReal.ofReal_rpow_of_nonneg (sq_nonneg _) hs.le,
    ←Real.rpow_natCast,←Real.rpow_mul hlam.le,show (2:ℕ)*s=p by unfold s;push_cast;ring]
  rw [show ENNReal.ofReal (lam^p)*((2*c)^b*ENNReal.ofReal ((J/(lam/8))^p))=
    (2*c)^b*(ENNReal.ofReal (lam^p)*ENNReal.ofReal ((J/(lam/8))^p)) by ring,
    ←ENNReal.ofReal_mul (Real.rpow_nonneg hlam.le _),←Real.mul_rpow hlam.le (by positivity)]
  congr 3
  field_simp [hlam.ne'] <;> ring

theorem actual_complex_heat_jump_unnormalized_Lp {N:ℕ}(t:Time N→ℝ≥0)(ht:Monotone t)
    {f:Plane→ℂ}(hf:BoundedData volume f){p lam:ℝ}(hp:1<p)(hlam:0<lam):
    (∫⁻x,(ENNReal.ofReal (lam^2)*(finiteJumpCount (fun i=>heatConvolution (t i) f x) lam:ℝ≥0∞))^(p/2))≤
       heatJumpUnnormalizedC p*(∫⁻x,ENNReal.ofReal (‖f x‖^p)):=by
  let s:=p/2
  have hs:0<s:=by unfold s;linarith
  let E:=heatAdaptiveLpC p*(∫⁻x,ENNReal.ofReal (‖f x‖^p))
  have hEt:E≠⊤:=ENNReal.mul_ne_top (heatAdaptiveLpC_ne_top p) (boundedData_power_finite hf hp)
  let e:=fun n:ℕ=>E+ENNReal.ofReal (1/((n:ℝ)+1))
  let J:=fun n:ℕ=>2*(e n).toReal^(1/p)
  have hEpos:∀n,0<e n:=fun n=>(ENNReal.ofReal_pos.mpr (by positivity)).trans_le le_add_self
  have hEt':∀n,e n≠⊤:=fun n=>ENNReal.add_ne_top.mpr ⟨hEt,ENNReal.ofReal_ne_top⟩
  have hJ:∀n,0<J n:=fun n=>mul_pos (by norm_num) (Real.rpow_pos_of_pos (ENNReal.toReal_pos (ne_of_gt (hEpos n)) (hEt' n)) _)
  have heJ:∀n,ENNReal.ofReal ((J n/2)^p)=e n:=by
    intro n
    unfold J
    rw [mul_comm (2:ℝ),mul_div_cancel_right₀ _ (by norm_num: (2:ℝ)≠0),←Real.rpow_mul ENNReal.toReal_nonneg,show 1/p*p=1 by field_simp [ne_of_gt (by linarith:0<p)],Real.rpow_one,ENNReal.ofReal_toReal (hEt' n)]
  obtain ⟨hmf,hif,M,hM,hB⟩:=hf
  let F:=fun x=>(finiteJumpCount (fun i=>heatConvolution (t i) f x) lam:ℝ≥0∞)
  have hmF:Measurable F:=jumpCount_ennreal_measurable _ (fun i=>heatConvolution_measurable_actual (t i) hmf) _
  have hBd:∀n,(∫⁻x,(ENNReal.ofReal (lam^2)*F x)^s)≤
      (2*geometricJumpFactor (heatJumpR p) s)^(max 1 s)*16^p*e n:=by
    intro n
    have hHeat:=actual_complex_heat_sequence_jump_Lp t ht hmf hif hB hlam (hJ n) hp
      (show E≤ENNReal.ofReal ((J n/2)^p) by rw [heJ];exact le_self_add)
    have hMoment: (∫⁻x,(F x)^s)≤(2*ENNReal.ofReal ((J n/(lam/8))^(2*min 1 s))*geometricJumpFactor (heatJumpR p) s)^(max 1 s):=
      (positiveMoment_le_iff volume hs F _).1 hHeat
    simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hs.le,lintegral_const_mul _ (hmF.pow_const s)]
    refine (mul_le_mul_right hMoment _).trans_eq ?_
    rw [heatJump_normalization p lam (J n) hp hlam (hJ n)]
    have hN:ENNReal.ofReal ((8*J n)^p)=16^p*e n:=by
      rw [show (8*J n)=16*(J n/2) by ring,Real.mul_rpow (by norm_num) (by positivity),
        ENNReal.ofReal_mul (Real.rpow_nonneg (by norm_num) _),heJ,
        ←ENNReal.ofReal_rpow_of_nonneg (by norm_num) (by linarith),ENNReal.ofReal_ofNat]
    rw [hN]
    ring
  have heLim:Tendsto e atTop (𝓝 E):=by
    have ht:Tendsto (fun n:ℕ=>(1:ℝ)/((n:ℝ)+1)) atTop (𝓝 0):=by
      exact tendsto_one_div_add_atTop_nhds_zero_nat
    simpa [e] using tendsto_const_nhds.add (ENNReal.continuous_ofReal.continuousAt.tendsto.comp ht)
  unfold heatJumpUnnormalizedC
  change (∫⁻x,(ENNReal.ofReal (lam^2)*F x)^s)≤_
  have hC:((2*geometricJumpFactor (heatJumpR p) s)^(max 1 s)*16^p:ℝ≥0∞)≠⊤:=
    ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by positivity) (ENNReal.mul_ne_top (by norm_num)
      (geometricJumpFactor_ne_top hs (heatJumpR_lt_two hp)))) (ENNReal.rpow_ne_top_of_nonneg (by linarith) (by norm_num))
  refine (ge_of_tendsto (ENNReal.Tendsto.const_mul heLim (Or.inr hC)) (Eventually.of_forall hBd)).trans_eq ?_
  unfold E
  ring
end
end R324

end

/-! ## R324.ActualHeatVariationLp -/

@[expose] public section
namespace R324
open MeasureTheory ProbabilityTheory Set Filter Complex Real Finset
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 2300000
variable {N:ℕ}

theorem actual_heatPath_variation_Lp {n:ℕ}(s:ℕ→ℝ≥0)(hs:Antitone s){f:Plane→ℝ}
    (hmf:Measurable f)(hf:Integrable f){M p q:ℝ}(hM:∀x,|f x|≤M)(hp:1<p)(hq:2<q):
    (∫⁻z,(finiteVariationPower (fun i:Time (n+1)=>heatPath s f i.val z) q)^(p/q) ∂gaussianPathMeasure n s)≤
      heatVarLpC p q*(∫⁻z,ENNReal.ofReal (|heatPath s f (n+1) z|^p) ∂gaussianPathMeasure n s):=by
  apply actual_adaptive_variation_Lp (fun i=>heatPath_measurable s hmf i) hp hq (n+1) _
      (actual_heatPath_max_Lp s hs hmf hf hM hp)
  intro m
  exact actual_heatPath_adaptive_completed_Lp s hs hmf hf hM (adaptiveLevel_pos m).le hp

theorem actual_heatReal_long_variation_Lp {n:ℕ}(s:ℕ→ℝ≥0)(hs:Antitone s)(hEnd:s (n+1)=0)
    {f:Plane→ℝ}(hmf:Measurable f)(hf:Integrable f){M p q:ℝ}(hM:∀x,|f x|≤M)(hp:1<p)(hq:2<q):
    (∫⁻x,(finiteVariationPower (fun i:Time (n+1)=>heatReal (s i.val+s i.val) f x) q)^(p/q))≤
      heatVarLpC p q*(∫⁻x,ENNReal.ofReal (|f x|^p)):=by
  let ν:=gaussianNoise n s
  let a:(Fin (n+1)→Plane)×Plane→Time (n+1)→ℝ:=fun z0 k=>rootedHeatPath s f k.val z0
  have ha:∀i:Time (n+1),Measurable (fun z0=>a z0 i):=fun i=>rootedHeatPath_measurable s hmf i.val
  have hI:∀x i,Integrable (fun z=>a (z,x) i) ν:=fun x i=>(integrable_const M).mono'
    ((ha i).comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
    (Eventually.of_forall fun z=>by simpa only [a,rootedHeatPath,Real.norm_eq_abs] using heatPath_bound s hmf hM i.val (x+(∑j:Fin (n+1),z j),z))
  have hPt:∀x,(finiteVariationPower (fun i:Time (n+1)=>heatReal (s i.val+s i.val) f x) q)^(p/q)≤
      ∫⁻z,(finiteVariationPower (a (z,x)) q)^(p/q) ∂ν:=by
    intro x
    have he:∀i:Time (n+1),heatReal (s i.val+s i.val) f x=(∫z,a (z,x) i ∂ν):=fun i=>
      (actual_rootedHeatPath_average s hs hEnd hmf hM (Nat.le_of_lt_succ i.isLt) x).symm
    simp_rw [he]
    have h:=finiteVariation_average_le (μ:=ν) (fun z=>a (z,x))
      (fun i=>(ha i).comp (measurable_id.prodMk measurable_const)) (hI x) (show 1≤q by linarith)
    have hh:=ENNReal.rpow_le_rpow h (show 0≤p by linarith)
    unfold finiteVariation at hh
    rw [←ENNReal.rpow_mul,show 1/q*p=p/q by ring] at hh
    refine hh.trans ?_
    have hJ:=lintegral_prob_power_le ν (fun z=>finiteVariation (a (z,x)) q)
      (finiteVariation_measurable _ (fun i=>(ha i).comp (measurable_id.prodMk measurable_const)) _) hp.le
    unfold finiteVariation at hJ
    simp_rw [←ENNReal.rpow_mul,show 1/q*p=p/q by ring] at hJ
    exact hJ
  refine (lintegral_mono hPt).trans ?_
  have hMe:Measurable (fun z0:(Fin (n+1)→Plane)×Plane=>(finiteVariationPower (a z0) q)^(p/q)):=
    (finiteVariationPower_measurable _ ha _).pow_const _
  rw [←lintegral_prod_symm _ hMe.aemeasurable]
  let F:Plane×(Fin (n+1)→Plane)→ℝ≥0∞:=fun z0=>(finiteVariationPower (fun i:Time (n+1)=>heatPath s f i.val z0) q)^(p/q)
  have hF:Measurable F:=(finiteVariationPower_measurable _ (fun i=>heatPath_measurable s hmf i.val) _).pow_const _
  change (∫⁻z0,F (z0.2+(∑i:Fin (n+1),z0.1 i),z0.1) ∂ν.prod volume)≤_
  rw [actual_shifted_path_lintegral s F hF,←actual_terminal_path_energy_Lp s hEnd f hmf p]
  exact actual_heatPath_variation_Lp s hs hmf hf hM hp hq

set_option maxHeartbeats 9000000 in
theorem actual_heatReal_monotone_variation_Lp (t:Time N→ℝ≥0)(ht:Monotone t)
    {f:Plane→ℝ}(hmf:Measurable f)(hf:Integrable f){M p q:ℝ}(hM:∀x,|f x|≤M)(hp:1<p)(hq:2<q):
    (∫⁻x,(finiteVariationPower (fun i:Time N=>heatReal (t i) f x) q)^(p/q))≤
      heatVarLpC p q*(∫⁻x,ENNReal.ofReal (|f x|^p)):=by
  let u:Time N→ℝ≥0:=fun i=>t i.rev
  have hu:Antitone u:=fun i j hij=>ht (Fin.rev_le_rev.mpr hij)
  let s:=reversedHalfTimes u
  have h:=actual_heatReal_long_variation_Lp s (reversedHalfTimes_antitone hu) (reversedHalfTimes_end u) hmf hf hM hp hq
  have hPt:∀x:Plane,finiteVariationPower (fun i:Time N=>heatReal (t i) f x) q≤finiteVariationPower (fun i:Time (N+1)=>heatReal (s i.val+s i.val) f x) q:=by
    intro x
    have he:∀i:Time N,heatReal (s (Fin.castSucc i.rev).val+s (Fin.castSucc i.rev).val) f x=heatReal (t i) f x:=by
      intro i
      change heatReal (reversedHalfTimes u i.rev.val+reversedHalfTimes u i.rev.val) f x=_
      rw [reversedHalfTimes_twice]
      simp [u]
    let g:Time (N+1)→ℝ:=fun i=>heatReal (s i.val+s i.val) f x
    let e:Time N→Time (N+1):=fun i=>Fin.castSucc i.rev
    have he':(fun i:Time N=>heatReal (t i) f x)=(fun i=>g (e i)):=funext fun i=>(he i).symm
    rw [he']
    exact finiteVariationPower_reverse_subsequence g e (fun i j hij=>show j.rev.val < i.rev.val from Fin.rev_lt_rev.mpr hij) q
  exact (lintegral_mono (fun x=>ENNReal.rpow_le_rpow (hPt x) (show 0≤p/q by positivity))).trans h


theorem actual_complex_heat_monotone_variation_Lp (t:Time N→ℝ≥0)(ht:Monotone t)
    {f:Plane→ℂ}(hmf:Measurable f)(hf:Integrable f){M p q:ℝ}(hM:∀x,‖f x‖≤M)(hp:1<p)(hq:2<q):
    (∫⁻x,(finiteVariationPower (fun i:Time N=>heatConvolution (t i) f x) q)^(p/q))≤
      2*((2:ℝ≥0∞)^p*(2:ℝ≥0∞)^(p/q))*heatVarLpC p q*(∫⁻x,ENNReal.ofReal (‖f x‖^p)):=by
  let fr:Plane→ℝ:=fun x=>(f x).re
  let fi:Plane→ℝ:=fun x=>(f x).im
  let R:Plane→ℝ≥0∞:=fun x=>(finiteVariationPower (fun i=>heatReal (t i) fr x) q)^(p/q)
  let I:Plane→ℝ≥0∞:=fun x=>(finiteVariationPower (fun i=>heatReal (t i) fi x) q)^(p/q)
  have hmr:Measurable fr:=Complex.continuous_re.measurable.comp hmf
  have hmi:Measurable fi:=Complex.continuous_im.measurable.comp hmf
  have hr:Integrable fr:=Complex.reCLM.integrable_comp hf
  have hi:Integrable fi:=Complex.imCLM.integrable_comp hf
  have hMr:∀x,|fr x|≤M:=fun x=>(Complex.abs_re_le_norm _).trans (hM _)
  have hMi:∀x,|fi x|≤M:=fun x=>(Complex.abs_im_le_norm _).trans (hM _)
  have hR:=actual_heatReal_monotone_variation_Lp t ht hmr hr hMr hp hq
  have hI:=actual_heatReal_monotone_variation_Lp t ht hmi hi hMi hp hq
  have hmR:Measurable R:=(finiteVariationPower_measurable _ (fun i=>heatReal_measurable (t i) hmr) _).pow_const _
  have hmI:Measurable I:=(finiteVariationPower_measurable _ (fun i=>heatReal_measurable (t i) hmi) _).pow_const _
  have hPt:∀x:Plane,(finiteVariationPower (fun i=>heatConvolution (t i) f x) q)^(p/q)≤((2:ℝ≥0∞)^p*(2:ℝ≥0∞)^(p/q))*(R x+I x):=by
    intro x
    have hTri:∀i j:Time N,‖heatConvolution (t j) f x-heatConvolution (t i) f x‖≤‖heatReal (t j) fr x-heatReal (t i) fr x‖+‖heatReal (t j) fi x-heatReal (t i) fi x‖:=by
      intro i j
      let z:=heatConvolution (t j) f x-heatConvolution (t i) f x
      have he:z=(z.re:ℂ)+(z.im:ℂ)*Complex.I:=(Complex.re_add_im _).symm
      have h:=norm_add_le ((z.re:ℂ)) ((z.im:ℂ)*Complex.I)
      rw [←he,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Complex.norm_real] at h
      unfold z at h
      simp_rw [Complex.sub_re,Complex.sub_im,heatConvolution_re _ hmf hM,heatConvolution_im _ hmf hM] at h
      exact h
    have hs:0≤p/q:=by positivity
    have hh:=ENNReal.rpow_le_rpow (finiteVariationPower_triangle_gate _ _ _ (show 0≤q by linarith) hTri) hs
    rw [ENNReal.mul_rpow_of_nonneg _ _ hs,ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (by norm_num) _) hs,
      ←Real.rpow_mul (by norm_num:0≤(2:ℝ)),show q*(p/q)=p by field_simp,
      ←ENNReal.ofReal_rpow_of_nonneg (by norm_num:0≤(2:ℝ)) (by linarith:0≤p)] at hh
    norm_num at hh
    exact (hh.trans (mul_le_mul_right (ennreal_rpow_add_coarse _ _ hs) _)).trans_eq (by unfold R I;rw [mul_assoc])

  refine (lintegral_mono hPt).trans ?_
  rw [lintegral_const_mul _ (hmR.fun_add hmI),lintegral_add_left hmR]
  have hBr:(∫⁻x,ENNReal.ofReal (|fr x|^p))≤∫⁻x,ENNReal.ofReal (‖f x‖^p):=
    lintegral_mono fun x=>ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (abs_nonneg _) (Complex.abs_re_le_norm (f x)) (by linarith))
  have hBi:(∫⁻x,ENNReal.ofReal (|fi x|^p))≤∫⁻x,ENNReal.ofReal (‖f x‖^p):=
    lintegral_mono fun x=>ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (abs_nonneg _) (Complex.abs_im_le_norm (f x)) (by linarith))
  exact (mul_le_mul_right (add_le_add (hR.trans (mul_le_mul_right hBr _)) (hI.trans (mul_le_mul_right hBi _))) _).trans_eq (by ring)
end
end R324

end

/-! ## R324.ActualDoubleLongRawMVJ -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Finset Real Complex
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 3600000
variable {N:ℕ}
lemma finiteMaxSq_rpow_eq (a:Time N→ℂ){p:ℝ}(hp:0<p):
    (finiteMaxSq a)^(p/2)=finiteMaxPower a p:=by
  unfold finiteMaxSq finiteMaxPower
  have hne:(Finset.univ:Finset (Time N)).Nonempty:=Finset.univ_nonempty
  have hP:∀i,(ENNReal.ofReal (‖a i‖^2))^(p/2)=ENNReal.ofReal (‖a i‖^p):=by
    intro i
    rw [ENNReal.ofReal_rpow_of_nonneg (sq_nonneg _) (by positivity),←Real.rpow_natCast,
      ←Real.rpow_mul (norm_nonneg _),show (2:ℕ)*(p/2)=p by push_cast;ring]
  apply le_antisymm
  · obtain ⟨i,hi,he⟩:=Finset.exists_mem_eq_sup' hne (fun i=>ENNReal.ofReal (‖a i‖^2))
    rw [←Finset.sup'_eq_sup hne,he,hP]
    exact Finset.le_sup (f:=fun i=>ENNReal.ofReal (‖a i‖^p)) hi
  · apply Finset.sup_le
    intro i hi
    rw [←hP]
    exact ENNReal.rpow_le_rpow (Finset.le_sup (f:=fun i=>ENNReal.ofReal (‖a i‖^2)) hi) (by positivity)

def doubleLongRawMaxC (K:Circle→ℂ)(p:ℝ):ℝ≥0∞:=
  2^p*(ENNReal.ofReal ((2:ℝ)^p)*2*heatMaxLpC p*(doubleTotalNormC K p)^p+(doubleBoundaryNormC K p)^p)
def doubleLongRawVarC (K:Circle→ℂ)(p q:ℝ):ℝ≥0∞:=
  4^(p/2)*2^(p/2)*(2*((2:ℝ≥0∞)^p*(2:ℝ≥0∞)^(p/q))*heatVarLpC p q*(doubleTotalNormC K p)^p+
    4^(p/2)*(doubleBoundaryNormC K p)^p)
def doubleLongRawJumpC (K:Circle→ℂ)(p:ℝ):ℝ≥0∞:=
  4^(p/2)*2^(p/2)*(heatJumpUnnormalizedC p*(doubleTotalNormC K p)^p+
    4^(p/2)*(doubleBoundaryNormC K p)^p)

theorem actual_doubleLong_raw_MVJ {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (S:Finset ℤ)(l:Time N→ℤ)(hl:StrictMono l)(h:ℤ){f:Plane→ℂ}(hf:BoundedData volume f)
    {p q lam:ℝ}(hp:1<p)(hq:2<q)(hlam:0<lam):
    (∫⁻x,(finiteMaxSq (fun i=>doubleLocalizedTail K S h (l i) f x))^(p/2))≤
      doubleLongRawMaxC K p*(∫⁻x,ENNReal.ofReal (‖f x‖^p)) ∧
    (∫⁻x,(finiteVariationPower (fun i=>doubleLocalizedTail K S h (l i) f x) q)^(p/q))≤
      doubleLongRawVarC K p q*(∫⁻x,ENNReal.ofReal (‖f x‖^p)) ∧
    (∫⁻x,(ENNReal.ofReal (lam^2)*(finiteJumpCount (fun i=>doubleLocalizedTail K S h (l i) f x) lam:ℝ≥0∞))^(p/2))≤
      doubleLongRawJumpC K p*(∫⁻x,ENNReal.ofReal (‖f x‖^p)):=by
  let t:=fun i:Time N=>heatScale (l i-h)
  have ht:Monotone t:=fun i j hij=>heatScale_mono (sub_le_sub_right (hl.monotone hij) _)
  let g:=doubleLocalizedTotal K S h f
  let a:=fun x i=>heatConvolution (t i) g x
  let b:=fun x i=>doubleLocalizedBoundary K S h (l i) f x
  let G:=fun x=>∑i:Time N,ENNReal.ofReal (‖b x i‖^2)
  let J:ℝ≥0∞:=∫⁻x,ENNReal.ofReal (‖f x‖^p)
  let T:ℝ≥0∞:=(doubleTotalNormC K p)^p
  let B:ℝ≥0∞:=(doubleBoundaryNormC K p)^p
  have hg:=doubleLocalizedTotal_boundedData hmK hK S h hf
  have hmg:=hg.1
  have hmA:∀i,Measurable (fun x=>a x i):=fun i=>(hg.heat _).1
  have hmB:∀i,Measurable (fun x=>b x i):=fun i=>(doubleLocalizedBoundary_boundedData hmK hK S h (l i) hf).1
  have hmG:Measurable G:=Finset.measurable_sum _ (fun i _=>((hmB i).norm.pow_const (2:ℕ)).ennreal_ofReal)
  have he:∀x i,a x i+b x i=doubleLocalizedTail K S h (l i) f x:=by
    intro x i;unfold a b g t doubleLocalizedBoundary;ring
  have hTot:(∫⁻x,ENNReal.ofReal (‖g x‖^p))≤T*J:=actual_doubleTotal_uniform_Lp hmK hK S h hf hp
  have hBnd:(∫⁻x,(G x)^(p/2))≤B*J:=by
    have hh:=actual_doubleLocalizedBoundary_Lp hmK hK S l hl h hf hp
    unfold vectorLpNorm vectorSq at hh
    have hP:=ENNReal.rpow_le_rpow hh (by linarith:0≤p)
    rw [←ENNReal.rpow_mul,show 1/p*p=1 by field_simp [ne_of_gt (by linarith:0<p)],ENNReal.rpow_one,
      ENNReal.mul_rpow_of_nonneg _ _ (by linarith:0≤p),←ENNReal.rpow_mul,
      show 1/p*p=1 by field_simp [ne_of_gt (by linarith:0<p)],ENNReal.rpow_one] at hP
    exact hP
  have hp2:0<p/2:=by linarith
  have hM: (∫⁻x,(finiteMaxSq (a x))^(p/2))≤ENNReal.ofReal ((2:ℝ)^p)*2*heatMaxLpC p*T*J:=by
    simp_rw [finiteMaxSq_rpow_eq _ (by linarith:0<p)]
    exact (actual_complex_heat_monotone_max_Lp t ht hmg hg.2.1 hg.2.2.choose_spec.2 hp).trans
      ((mul_le_mul_right hTot _).trans_eq (by ring))
  refine ⟨?_,?_,?_⟩
  · have hPt:∀x,(finiteMaxSq (fun i=>doubleLocalizedTail K S h (l i) f x))^(p/2)≤
        2^p*((finiteMaxSq (a x))^(p/2)+(G x)^(p/2)):=by
      intro x
      simp_rw [←he]
      have hh:finiteMaxSq (fun i=>a x i+b x i)≤2*(finiteMaxSq (a x)+G x):=
        (finiteMaxSq_add (a x) (b x)).trans (mul_le_mul_right (add_le_add_right (finiteMaxSq_le_square_sum (b x)) _) _)
      have hP:=ENNReal.rpow_le_rpow hh hp2.le
      rw [ENNReal.mul_rpow_of_nonneg (2:ℝ≥0∞) _ hp2.le] at hP
      refine hP.trans ?_
      exact (mul_le_mul_right (ennreal_rpow_add_coarse _ _ hp2.le) _).trans_eq (by rw [←mul_assoc,←ENNReal.rpow_add_of_nonneg _ _ hp2.le hp2.le,show p/2+p/2=p by ring])
    have hmMax:Measurable (fun x=>(finiteMaxSq (a x))^(p/2)):=(finiteMaxSq_measurable _ hmA).pow_const _
    refine (lintegral_mono hPt).trans ?_
    rw [lintegral_const_mul _ (hmMax.fun_add (hmG.pow_const _)),lintegral_add_left hmMax]
    exact (mul_le_mul_right (add_le_add hM hBnd) _).trans_eq (by unfold doubleLongRawMaxC T J B;ring)
  · let V:=fun x=>(finiteVariationPower (a x) q)^(p/q)
    have hmV:Measurable V:=(finiteVariationPower_measurable _ hmA q).pow_const _
    have hV:(∫⁻x,V x)≤2*((2:ℝ≥0∞)^p*(2:ℝ≥0∞)^(p/q))*heatVarLpC p q*T*J:=
      (actual_complex_heat_monotone_variation_Lp t ht hmg hg.2.1 hg.2.2.choose_spec.2 hp hq).trans
        ((mul_le_mul_right hTot _).trans_eq (by ring))
    have hPt:∀x,(finiteVariationPower (fun i=>doubleLocalizedTail K S h (l i) f x) q)^(p/q)≤
      4^(p/2)*2^(p/2)*(V x+4^(p/2)*(G x)^(p/2)):=by
      intro x
      have h1:=finiteVariationSquared_triangle_gate (fun i=>doubleLocalizedTail K S h (l i) f x) (a x) (b x) hq.le
        (fun i j=>by simp_rw [←he];rw [show a x j+b x j-(a x i+b x i)=(a x j-a x i)+(b x j-b x i) by ring];exact norm_add_le _ _)
      have h2:=h1.trans (mul_le_mul_right (add_le_add_right (finiteVariationSquared_le_square_sum (b x) hq.le) _) _)
      have h3:=ENNReal.rpow_le_rpow h2 hp2.le
      rw [←ENNReal.rpow_mul,show 2/q*(p/2)=p/q by field_simp [ne_of_gt (by linarith:0<q)] <;> ring,
        ENNReal.mul_rpow_of_nonneg _ _ hp2.le] at h3
      refine h3.trans ?_
      have h4:=ennreal_rpow_add_coarse ((finiteVariationPower (a x) q)^(2/q)) (4*G x) hp2.le
      rw [←ENNReal.rpow_mul,show 2/q*(p/2)=p/q by field_simp [ne_of_gt (by linarith:0<q)] <;> ring,
        ENNReal.mul_rpow_of_nonneg _ _ hp2.le] at h4
      exact (mul_le_mul_right h4 _).trans_eq (by unfold V;ring)
    refine (lintegral_mono hPt).trans ?_
    rw [lintegral_const_mul _ (hmV.fun_add (measurable_const.fun_mul (hmG.pow_const _))),lintegral_add_left hmV,
      lintegral_const_mul _ (hmG.pow_const _)]
    exact (mul_le_mul_right (add_le_add hV (mul_le_mul_right hBnd _)) _).trans_eq (by unfold doubleLongRawVarC T J B;ring)
  · let U:=fun x=>(ENNReal.ofReal ((lam/2)^2)*(finiteJumpCount (a x) (lam/2):ℝ≥0∞))^(p/2)
    have hmU:Measurable U:=(measurable_const.mul (jumpCount_ennreal_measurable _ hmA _)).pow_const _
    have hU:(∫⁻x,U x)≤heatJumpUnnormalizedC p*T*J:=
      (actual_complex_heat_jump_unnormalized_Lp t ht hg hp (by positivity:0<lam/2)).trans ((mul_le_mul_right hTot _).trans_eq (by ring))
    have hPt:∀x,(ENNReal.ofReal (lam^2)*(finiteJumpCount (fun i=>doubleLocalizedTail K S h (l i) f x) lam:ℝ≥0∞))^(p/2)≤
      4^(p/2)*2^(p/2)*(U x+4^(p/2)*(G x)^(p/2)):=by
      intro x
      have hJ1:=finiteJumpCount_add (a x) (b x) (lam/2) (lam/2)
      rw [show lam/2+lam/2=lam by ring] at hJ1
      simp_rw [he] at hJ1
      have hL:ENNReal.ofReal (lam^2)=4*ENNReal.ofReal ((lam/2)^2):=by
        rw [←ENNReal.ofReal_ofNat (n:=4),←ENNReal.ofReal_mul (by norm_num)];congr 1;ring
      have hJ2:=mul_le_mul_right (show (finiteJumpCount (fun i=>doubleLocalizedTail K S h (l i) f x) lam:ℝ≥0∞)≤
         (finiteJumpCount (a x) (lam/2):ℝ≥0∞)+(finiteJumpCount (b x) (lam/2):ℝ≥0∞) by exact_mod_cast hJ1) (ENNReal.ofReal (lam^2))
      have hJ3:ENNReal.ofReal (lam^2)*(finiteJumpCount (fun i=>doubleLocalizedTail K S h (l i) f x) lam:ℝ≥0∞)≤
          4*(ENNReal.ofReal ((lam/2)^2)*(finiteJumpCount (a x) (lam/2):ℝ≥0∞)+
             ENNReal.ofReal ((lam/2)^2)*(finiteJumpCount (b x) (lam/2):ℝ≥0∞)):=hJ2.trans_eq (by rw [hL];ring)
      have hP:=ENNReal.rpow_le_rpow hJ3 hp2.le
      rw [ENNReal.mul_rpow_of_nonneg (4:ℝ≥0∞) _ hp2.le] at hP
      refine hP.trans ?_
      have hErr:=finiteJumpCount_square_error (b x) (lam:=lam/2) (by positivity)
      rw [ENNReal.ofReal_mul (by norm_num:0≤(4:ℝ)),ENNReal.ofReal_ofNat,
          ENNReal.ofReal_sum_of_nonneg (fun i _=>sq_nonneg _)] at hErr
      have hCut:=ennreal_rpow_add_coarse (ENNReal.ofReal ((lam/2)^2)*(finiteJumpCount (a x) (lam/2):ℝ≥0∞))
         (ENNReal.ofReal ((lam/2)^2)*(finiteJumpCount (b x) (lam/2):ℝ≥0∞)) hp2.le
      have hE:=ENNReal.rpow_le_rpow hErr hp2.le
      rw [ENNReal.mul_rpow_of_nonneg (4:ℝ≥0∞) _ hp2.le] at hE
      refine (mul_le_mul_right hCut (4^(p/2):ℝ≥0∞)).trans ?_
      change (4:ℝ≥0∞)^(p/2)*(2^(p/2)*(U x+
        (ENNReal.ofReal ((lam/2)^2)*(finiteJumpCount (b x) (lam/2):ℝ≥0∞))^(p/2)))≤_
      exact (mul_le_mul_right (mul_le_mul_right (add_le_add_right hE (U x)) (2^(p/2):ℝ≥0∞))
        (4^(p/2):ℝ≥0∞)).trans_eq (by unfold G;ring)
    refine (lintegral_mono hPt).trans ?_
    rw [lintegral_const_mul _ (hmU.fun_add (measurable_const.fun_mul (hmG.pow_const _))),lintegral_add_left hmU,
      lintegral_const_mul _ (hmG.pow_const _)]
    exact (mul_le_mul_right (add_le_add hU (mul_le_mul_right hBnd _)) _).trans_eq (by unfold doubleLongRawJumpC T B J;ring)
end
end R324

end

/-! ## R324.ActualLongRawUniformC -/

@[expose] public section
namespace R324
open MeasureTheory Real Finset
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 3500000
def unitReferenceKernel:Circle→ℂ:=fun _=>1
lemma angularMass_reference:angularMass unitReferenceKernel=1:=by
  unfold angularMass unitReferenceKernel
  simp
lemma positiveAnnularVectorC_reference_le {K:Circle→ℂ}(hK:Integrable K circleProb)(hLA:annularL1 K≤1){p:ℝ}(hp:1<p):
    positiveAnnularVectorC K p≤positiveAnnularVectorC unitReferenceKernel p:=by
  have hW:angularMass K≤angularMass unitReferenceKernel:=by rw [angularMass_reference,angularMass_eq_annularL1 hK];exact hLA
  have hW2:(angularMass K)^2≤(angularMass unitReferenceKernel)^2:=pow_le_pow_left' hW 2
  unfold positiveAnnularVectorC
  split_ifs
  · apply ENNReal.rpow_le_rpow _ (by positivity)
    unfold vectorAnnularHighC
    exact mul_le_mul_left (mul_le_mul_left hW2 _) _
  · apply ENNReal.rpow_le_rpow _ (by positivity)
    unfold vectorAnnularHighC
    exact mul_le_mul_left (mul_le_mul_left hW2 _) _
  · exact hW2
lemma positiveAnnularVectorC_reference_finite {p:ℝ}(hp:1<p):
    positiveAnnularVectorC unitReferenceKernel p≠⊤:=by
  unfold positiveAnnularVectorC
  split_ifs with h h'
  · apply ENNReal.rpow_ne_top_of_nonneg (by positivity)
    unfold vectorAnnularHighC
    rw [angularMass_reference]
    refine ENNReal.mul_ne_top (by norm_num) (ENNReal.rpow_ne_top_of_nonneg ?_ ENNReal.ofReal_ne_top)
    exact one_div_nonneg.mpr (div_nonneg (by positivity) (by linarith))
  · apply ENNReal.rpow_ne_top_of_nonneg (by positivity)
    unfold vectorAnnularHighC
    rw [angularMass_reference]
    refine ENNReal.mul_ne_top (by norm_num) (ENNReal.rpow_ne_top_of_nonneg ?_ ENNReal.ofReal_ne_top)
    have hq:1<p/(p-1)/2:=by
      rw [lt_div_iff₀ (by norm_num:0<(2:ℝ)),lt_div_iff₀ (by linarith:0<p-1)]
      linarith
    exact one_div_nonneg.mpr (div_nonneg (by linarith) (by linarith))
  · rw [angularMass_reference];norm_num
lemma positiveHeatVectorC_finite {p:ℝ}(hp:1<p):positiveHeatVectorC p≠⊤:=by
  unfold positiveHeatVectorC
  split_ifs with h h'
  · exact ENNReal.rpow_ne_top_of_nonneg (by linarith) ENNReal.ofReal_ne_top
  · apply ENNReal.rpow_ne_top_of_nonneg _ ENNReal.ofReal_ne_top
    have hq:1<p/(p-1)/2:=by
      rw [lt_div_iff₀ (by norm_num:0<(2:ℝ)),lt_div_iff₀ (by linarith:0<p-1)]
      linarith
    exact mul_nonneg (by linarith) (by linarith)
  · norm_num
lemma boundarySmallVectorC_finite {p:ℝ}(hp:1<p):boundarySmallVectorC p≠⊤:=by
  unfold boundarySmallVectorC
  exact ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top (by norm_num)
    (ENNReal.rpow_ne_top_of_nonneg (by positivity) (by norm_num))) (ENNReal.rpow_ne_top_of_nonneg (by positivity) (by norm_num)))
      (ENNReal.rpow_ne_top_of_nonneg (by positivity) (by norm_num))) (positiveHeatVectorC_finite hp)
lemma doubleTotalNormC_reference_le {K:Circle→ℂ}(hK:Integrable K circleProb)(hLA:annularL1 K≤1){p:ℝ}(hp:1<p):
    doubleTotalNormC K p≤doubleTotalNormC unitReferenceKernel p:=by
  unfold doubleTotalNormC
  exact mul_le_mul_right (ENNReal.rpow_le_rpow
    (mul_le_mul_left (mul_le_mul_right (positiveAnnularVectorC_reference_le hK hLA hp) _) _) (by positivity)) _
lemma doubleTotalNormC_reference_finite {p:ℝ}(hp:1<p):doubleTotalNormC unitReferenceKernel p≠⊤:=by
  unfold doubleTotalNormC
  have hs:1<p/(p-1):=by rw [lt_div_iff₀ (by linarith:0<p-1)];linarith
  exact ENNReal.mul_ne_top (ENNReal.sum_ne_top.mpr fun _ _=>ENNReal.natCast_ne_top _)
    (ENNReal.rpow_ne_top_of_nonneg (by positivity) (ENNReal.mul_ne_top (ENNReal.mul_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (by positivity) (heatSqC_finite hs))
      (positiveAnnularVectorC_reference_finite hp)) (heatSqC_finite hp)))
lemma doubleBoundaryNormC_reference_le {K:Circle→ℂ}(hK:Integrable K circleProb)(hLA:annularL1 K≤1){p:ℝ}(hp:1<p):
    doubleBoundaryNormC K p≤doubleBoundaryNormC unitReferenceKernel p:=by
  unfold doubleBoundaryNormC boundaryComponentNormC
  gcongr
  exact positiveAnnularVectorC_reference_le hK hLA hp
lemma doubleBoundaryNormC_reference_finite {p:ℝ}(hp:1<p):doubleBoundaryNormC unitReferenceKernel p≠⊤:=by
  unfold doubleBoundaryNormC boundaryComponentNormC
  exact ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.sum_ne_top.mpr fun _ _=>ENNReal.natCast_ne_top _) (by norm_num))
    (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by positivity) (boundarySmallVectorC_finite hp))
      (ENNReal.rpow_ne_top_of_nonneg (by positivity) (ENNReal.mul_ne_top (positiveAnnularVectorC_reference_finite hp) (heatSqC_finite hp))))
def longRawC (kind:Fin 3)(p q:ℝ)(K:Circle→ℂ):ℝ≥0∞:=
  if kind=0 then doubleLongRawMaxC K p else if kind=1 then doubleLongRawVarC K p q else doubleLongRawJumpC K p
lemma longRawC_reference_le (kind:Fin 3){K:Circle→ℂ}(hK:Integrable K circleProb)(hLA:annularL1 K≤1){p q:ℝ}(hp:1<p):
    longRawC kind p q K≤longRawC kind p q unitReferenceKernel:=by
  have hT:=doubleTotalNormC_reference_le hK hLA hp
  have hB:=doubleBoundaryNormC_reference_le hK hLA hp
  unfold longRawC
  split_ifs
  · unfold doubleLongRawMaxC;gcongr
  · unfold doubleLongRawVarC;gcongr
  · unfold doubleLongRawJumpC;gcongr
lemma longRawC_reference_finite (kind:Fin 3){p q:ℝ}(hp:1<p)(hq:2<q):
    longRawC kind p q unitReferenceKernel≠⊤:=by
  have hT:=ENNReal.rpow_ne_top_of_nonneg (by linarith:0≤p) (doubleTotalNormC_reference_finite hp)
  have hB:=ENNReal.rpow_ne_top_of_nonneg (by linarith:0≤p) (doubleBoundaryNormC_reference_finite hp)
  have h2:∀x:ℝ,0≤x→(2:ℝ≥0∞)^x≠⊤:=fun x hx=>ENNReal.rpow_ne_top_of_nonneg hx (by norm_num)
  have h4:∀x:ℝ,0≤x→(4:ℝ≥0∞)^x≠⊤:=fun x hx=>ENNReal.rpow_ne_top_of_nonneg hx (by norm_num)
  unfold longRawC
  split_ifs
  · unfold doubleLongRawMaxC
    exact ENNReal.mul_ne_top (h2 _ (by positivity)) (ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top
      (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by norm_num)) ENNReal.ofReal_ne_top) hT,hB⟩)
  · unfold doubleLongRawVarC
    refine ENNReal.mul_ne_top (ENNReal.mul_ne_top (h4 _ (by positivity)) (h2 _ (by positivity)))
      (ENNReal.add_ne_top.mpr ⟨?_,ENNReal.mul_ne_top (h4 _ (by positivity)) hB⟩)
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top (by norm_num) (ENNReal.mul_ne_top (h2 _ (by positivity)) (h2 _ (by positivity)))) (heatVarLpC_ne_top hp hq)) hT
  · unfold doubleLongRawJumpC
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top (h4 _ (by positivity)) (h2 _ (by positivity)))
      (ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top (heatJumpUnnormalizedC_finite hp) hT,ENNReal.mul_ne_top (h4 _ (by positivity)) hB⟩)
end
end R324

end

/-! ## R324.ActualRadialGrid -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Finset Real Metric
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 2000000

def radialGridN (m:ℕ):ℕ:=2^(2*m)
def radialGrid (m:ℕ)(i:Time (radialGridN m)):ℝ:=((i.val:ℝ)+1)/(2:ℝ)^m
lemma radialGrid_pos (m:ℕ)(i:Time (radialGridN m)):0<radialGrid m i:=by unfold radialGrid;positivity
lemma radialGrid_strictMono (m:ℕ):StrictMono (radialGrid m):=by
  intro i j hij
  unfold radialGrid
  exact div_lt_div_of_pos_right (add_lt_add_left (by exact_mod_cast hij) _) (by positivity)

lemma radialGridN_succ (m:ℕ):radialGridN (m+1)=4*radialGridN m:=by
  unfold radialGridN
  rw [show 2*(m+1)=2+2*m by omega,pow_add]
  norm_num

def radialGridEmbed (m:ℕ)(i:Time (radialGridN m)):Time (radialGridN (m+1)):=
  ⟨2*i.val+1,by
    have hi:i.val≤radialGridN m:=Nat.le_of_lt_succ i.isLt
    have hp:0<radialGridN m:=by unfold radialGridN;positivity
    rw [radialGridN_succ]
    omega⟩
lemma radialGridEmbed_strictMono (m:ℕ):StrictMono (radialGridEmbed m):=by
  intro i j hij
  change 2*i.val+1<2*j.val+1
  change i.val<j.val at hij
  omega
lemma radialGridEmbed_eq (m:ℕ)(i:Time (radialGridN m)):radialGrid (m+1) (radialGridEmbed m i)=radialGrid m i:=by
  unfold radialGrid radialGridEmbed
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one,pow_succ]
  field_simp
  ring

def radialGridApprox (m:ℕ)(r:ℝ):Time (radialGridN m):=
  ⟨min ⌊(2:ℝ)^m*r⌋₊ (radialGridN m),Nat.lt_succ_of_le (min_le_right _ _)⟩

lemma radialGridApprox_mono (m:ℕ):Monotone (radialGridApprox m):=by
  intro r s hrs
  change min ⌊(2:ℝ)^m*r⌋₊ (radialGridN m) ≤ min ⌊(2:ℝ)^m*s⌋₊ (radialGridN m)
  exact min_le_min (Nat.floor_mono (mul_le_mul_of_nonneg_left hrs (by positivity))) le_rfl

lemma radialGridApprox_tendsto {r:ℝ}(hr:0<r):Tendsto (fun m=>radialGrid m (radialGridApprox m r)) atTop (𝓝 r):=by
  have hPow:Tendsto (fun m:ℕ=>(2:ℝ)^m) atTop atTop:=tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have hR:∀ᶠm:ℕ in atTop,r≤(2:ℝ)^m:=hPow.eventually (eventually_ge_atTop r)
  have hB:∀ᶠm:ℕ in atTop,r≤radialGrid m (radialGridApprox m r)∧radialGrid m (radialGridApprox m r)≤r+((2:ℝ)^m)⁻¹:=by
    filter_upwards [hR] with m hm
    have hp:0<(2:ℝ)^m:=by positivity
    have hFloor:⌊(2:ℝ)^m*r⌋₊≤radialGridN m:=by
      apply Nat.floor_le_of_le
      unfold radialGridN
      push_cast
      rw [mul_comm 2 m,pow_mul,pow_two]
      simpa only [pow_two] using mul_le_mul_of_nonneg_left hm hp.le
    have hA:radialGrid m (radialGridApprox m r)=(↑⌊(2:ℝ)^m*r⌋₊+1)/(2:ℝ)^m:=by
      change ((↑(min ⌊(2:ℝ)^m*r⌋₊ (radialGridN m)):ℝ)+1)/(2:ℝ)^m=_
      rw [min_eq_left hFloor]
    rw [hA]
    constructor
    · apply (le_div_iff₀ hp).2
      rw [mul_comm]
      exact (Nat.lt_floor_add_one ((2:ℝ)^m*r)).le
    · apply (div_le_iff₀ hp).2
      have hf:=Nat.floor_le (mul_nonneg hp.le hr.le)
      rw [add_mul,inv_mul_cancel₀ hp.ne']
      linarith [mul_comm r ((2:ℝ)^m)]
  have hT:=tendsto_inv_atTop_zero.comp hPow
  have hUpper:Tendsto (fun m:ℕ=>r+((2:ℝ)^m)⁻¹) atTop (𝓝 r):=by simpa only [add_zero,Function.comp_apply] using hT.const_add r
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hUpper (hB.mono fun _ h=>h.1) (hB.mono fun _ h=>h.2)
end
end R324

end

/-! ## R324.ActualRadialContinuum -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Finset Real Metric
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 6000000
variable {N:ℕ}{E:Type*}[NormedAddCommGroup E]
attribute [local irreducible] radialGridN radialGrid

abbrev PositiveSample (N:ℕ):Type:={r:Time N→ℝ // Monotone r∧∀i,0<r i}

def allPositiveVariationSq (a:ℝ→E)(q:ℝ):ℝ≥0∞:=
  ⨆N:ℕ,⨆r:PositiveSample N,(finiteVariationPower (fun i=>a (r.val i)) q)^(2/q)
def allPositiveJumpCount (a:ℝ→E)(lam:ℝ):ℝ≥0∞:=
  ⨆N:ℕ,⨆r:PositiveSample N,(finiteJumpCount (fun i=>a (r.val i)) lam:ℝ≥0∞)
def allPositiveMaxSq (a:ℝ→E):ℝ≥0∞:=
  ⨆u:{u:ℝ // 0<u},⨆v:{v:ℝ // 0<v},ENNReal.ofReal (‖a u-a v‖^2)

def gridVariationSq (a:ℝ→E)(q:ℝ)(m:ℕ):ℝ≥0∞:=
  (finiteVariationPower (fun i=>a (radialGrid m i)) q)^(2/q)
def gridJumpCount (a:ℝ→E)(lam:ℝ)(m:ℕ):ℝ≥0∞:=
  (finiteJumpCount (fun i=>a (radialGrid m i)) lam:ℝ≥0∞)
def pathDiameterSq (a:Time N→E):ℝ≥0∞:=
  Finset.univ.sup (fun p:Interval N=>ENNReal.ofReal (‖a p.1-a p.2‖^2))
lemma pathDiameterSq_ge (a:Time N→E)(i j:Time N):
    ENNReal.ofReal (‖a i-a j‖^2)≤pathDiameterSq a:=
  Finset.le_sup (f:=fun p:Interval N=>ENNReal.ofReal (‖a p.1-a p.2‖^2)) (Finset.mem_univ (i,j))
def gridMaxSq (a:ℝ→E)(m:ℕ):ℝ≥0∞:=pathDiameterSq (fun i:Time (radialGridN m)=>a (radialGrid m i))
lemma gridMaxSq_ge (a:ℝ→E)(m:ℕ)(i j:Time (radialGridN m)):
    ENNReal.ofReal (‖a (radialGrid m i)-a (radialGrid m j)‖^2)≤gridMaxSq a m:=
  pathDiameterSq_ge (N:=radialGridN m) (fun i=>a (radialGrid m i)) i j

lemma gridVariationSq_mono (a:ℝ→E){q:ℝ}(hq:0<q):Monotone (gridVariationSq a q):=by
  apply monotone_nat_of_le_succ
  intro m
  unfold gridVariationSq
  apply ENNReal.rpow_le_rpow _ (by positivity)
  have he:∀i:Time (radialGridN m),a (radialGrid m i)=a (radialGrid (m+1) (radialGridEmbed m i)):=fun i=>by rw [radialGridEmbed_eq]
  simp_rw [he]
  exact finiteVariationPower_subsequence (fun i=>a (radialGrid (m+1) i)) (radialGridEmbed m) (radialGridEmbed_strictMono m) q
lemma gridJumpCount_mono (a:ℝ→E)(lam:ℝ):Monotone (gridJumpCount a lam):=by
  apply monotone_nat_of_le_succ
  intro m
  unfold gridJumpCount
  have he:∀i:Time (radialGridN m),a (radialGrid m i)=a (radialGrid (m+1) (radialGridEmbed m i)):=fun i=>by rw [radialGridEmbed_eq]
  simp_rw [he]
  exact_mod_cast finiteJumpCount_subsequence (fun i=>a (radialGrid (m+1) i)) (radialGridEmbed m) (radialGridEmbed_strictMono m) lam
lemma gridMaxSq_mono (a:ℝ→E):Monotone (gridMaxSq a):=by
  apply monotone_nat_of_le_succ
  intro m
  unfold gridMaxSq pathDiameterSq
  apply Finset.sup_le
  intro p hp
  have h:=gridMaxSq_ge a (m+1) (radialGridEmbed m p.1) (radialGridEmbed m p.2)
  simp_rw [radialGridEmbed_eq] at h
  exact h

lemma actual_radialGrid_continuous_tendsto (a:ℝ→E)(ha:ContinuousOn a (Set.Ioi 0)){r:ℝ}(hr:0<r):
    Tendsto (fun m=>a (radialGrid m (radialGridApprox m r))) atTop (𝓝 (a r)):=by
  apply (ha r hr).tendsto.comp
  exact tendsto_nhdsWithin_iff.mpr ⟨radialGridApprox_tendsto hr,Eventually.of_forall fun m=>radialGrid_pos m _⟩

lemma finiteVariationSquared_le_of_path_limit (a:Time N→E)(b:ℕ→Time N→E){q:ℝ}(hq:0<q)
    (h:∀i,Tendsto (fun m=>b m i) atTop (𝓝 (a i)))(B:ℝ≥0∞)
    (hB:∀m,(finiteVariationPower (b m) q)^(2/q)≤B):(finiteVariationPower a q)^(2/q)≤B:=by
  unfold finiteVariationPower
  have hn:((allFamilies N).filter DisjointFamily).Nonempty:=⟨∅,Finset.mem_filter.mpr ⟨mem_allFamilies _,disjointFamily_empty N⟩⟩
  obtain ⟨S,hS,he⟩:=Finset.exists_mem_eq_sup' hn (fun S=>∑p∈S,ENNReal.ofReal (‖a p.2-a p.1‖^q))
  rw [←Finset.sup'_eq_sup hn,he]
  have ht:Tendsto (fun m=>(∑p∈S,ENNReal.ofReal (‖b m p.2-b m p.1‖^q))^(2/q)) atTop
      (𝓝 ((∑p∈S,ENNReal.ofReal (‖a p.2-a p.1‖^q))^(2/q))):=by
    apply ENNReal.continuous_rpow_const.continuousAt.tendsto.comp
    exact tendsto_finsetSum _ (fun p hp=>ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      ((Real.continuous_rpow_const hq.le).continuousAt.tendsto.comp ((h p.2).sub (h p.1)).norm))
  exact le_of_tendsto ht (Eventually.of_forall fun m=>(ENNReal.rpow_le_rpow
    (finiteVariationPower_ge (a:=b m) (r:=q) (Finset.mem_filter.mp hS).2) (by positivity)).trans (hB m))

/-- All real positive sample lists, not merely dyadic, are exactly
received by the nested finite grids for any continuous radial path. -/
theorem allPositiveVariationSq_eq_grid (a:ℝ→E)(ha:ContinuousOn a (Set.Ioi 0)){q:ℝ}(hq:0<q):
    allPositiveVariationSq a q=⨆m,gridVariationSq a q m:=by
  apply le_antisymm
  · unfold allPositiveVariationSq
    apply iSup_le
    intro N
    apply iSup_le
    intro r
    let b:ℕ→Time N→E:=fun m i=>a (radialGrid m (radialGridApprox m (r.val i)))
    apply finiteVariationSquared_le_of_path_limit _ b hq (fun i=>actual_radialGrid_continuous_tendsto a ha (r.prop.2 i))
    intro m
    refine (ENNReal.rpow_le_rpow (finiteVariationPower_monotone_reindex (fun i=>a (radialGrid m i))
      (fun i=>radialGridApprox m (r.val i)) ((radialGridApprox_mono m).comp r.prop.1) hq) (by positivity)).trans ?_
    exact le_iSup (gridVariationSq a q) m
  · apply iSup_le
    intro m
    unfold allPositiveVariationSq gridVariationSq
    let r:PositiveSample (radialGridN m):=⟨radialGrid m,(radialGrid_strictMono m).monotone,radialGrid_pos m⟩
    exact le_iSup_of_le (radialGridN m) (le_iSup (fun r:PositiveSample (radialGridN m)=>(finiteVariationPower (fun i=>a (r.val i)) q)^(2/q)) r)

theorem allPositiveJumpCount_eq_grid (a:ℝ→E)(ha:ContinuousOn a (Set.Ioi 0)){lam:ℝ}(hlam:0<lam):
    allPositiveJumpCount a lam=⨆m,gridJumpCount a lam m:=by
  apply le_antisymm
  · unfold allPositiveJumpCount
    apply iSup_le
    intro N
    apply iSup_le
    intro r
    let b:ℕ→Time N→E:=fun m i=>a (radialGrid m (radialGridApprox m (r.val i)))
    have h:=finiteJumpCount_eventually_le_of_tendsto b (fun i=>a (r.val i))
      (fun i=>actual_radialGrid_continuous_tendsto a ha (r.prop.2 i)) lam
    have hM:∀m,(finiteJumpCount (b m) lam:ℝ≥0∞)≤⨆m,gridJumpCount a lam m:=by
      intro m
      have hm:=finiteJumpCount_monotone_subsequence (fun i=>a (radialGrid m i))
        (fun i=>radialGridApprox m (r.val i)) ((radialGridApprox_mono m).comp r.prop.1) hlam
      have hh:(finiteJumpCount (b m) lam:ℝ≥0∞)≤gridJumpCount a lam m:=by
        unfold gridJumpCount b
        exact_mod_cast hm
      exact hh.trans (le_iSup _ m)
    obtain ⟨m,hm⟩:=h.exists
    exact (show (finiteJumpCount (fun i=>a (r.val i)) lam:ℝ≥0∞)≤(finiteJumpCount (b m) lam:ℝ≥0∞) by exact_mod_cast hm).trans (hM m)
  · apply iSup_le
    intro m
    unfold allPositiveJumpCount gridJumpCount
    let r:PositiveSample (radialGridN m):=⟨radialGrid m,(radialGrid_strictMono m).monotone,radialGrid_pos m⟩
    exact le_iSup_of_le (radialGridN m) (le_iSup (fun r:PositiveSample (radialGridN m)=>(finiteJumpCount (fun i=>a (r.val i)) lam:ℝ≥0∞)) r)

theorem allPositiveMaxSq_eq_grid (a:ℝ→E)(ha:ContinuousOn a (Set.Ioi 0)):
    allPositiveMaxSq a=⨆m,gridMaxSq a m:=by
  apply le_antisymm
  · unfold allPositiveMaxSq
    apply iSup_le
    intro u
    apply iSup_le
    intro v
    have hu:=actual_radialGrid_continuous_tendsto a ha u.prop
    have hv:=actual_radialGrid_continuous_tendsto a ha v.prop
    have ht:=ENNReal.continuous_ofReal.continuousAt.tendsto.comp ((hu.sub hv).norm.pow 2)
    exact le_of_tendsto ht (Eventually.of_forall fun m=>(gridMaxSq_ge a m (radialGridApprox m u) (radialGridApprox m v)).trans (le_iSup (gridMaxSq a) m))
  · apply iSup_le
    intro m
    unfold gridMaxSq pathDiameterSq
    apply Finset.sup_le
    intro p hp
    exact le_iSup_of_le ⟨radialGrid m p.1,radialGrid_pos m p.1⟩
      (le_iSup (fun v:{v:ℝ // 0<v}=>ENNReal.ofReal (‖a (radialGrid m p.1)-a v‖^2)) ⟨radialGrid m p.2,radialGrid_pos m p.2⟩)

end
end R324

end

/-! ## R324.ActualContinuumMJV -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Finset Complex Real
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 3200000
variable {n N:ℕ}
attribute [local irreducible] radialGridN radialGrid

lemma finiteJumpCount_congr_differences {E:Type*}[NormedAddCommGroup E](a b:Time N→E)(lam:ℝ)
    (h:∀i j,i<j→‖a j-a i‖=‖b j-b i‖):
    finiteJumpCount a lam=finiteJumpCount b lam:=by
  unfold finiteJumpCount
  congr 1
  apply Finset.filter_congr
  intro S hS
  constructor
  · intro hJ
    exact ⟨hJ.1,fun p hp=>by rw [←h _ _ (hJ.1.1 p hp)];exact hJ.2 p hp⟩
  · intro hJ
    exact ⟨hJ.1,fun p hp=>by rw [h _ _ (hJ.1.1 p hp)];exact hJ.2 p hp⟩

lemma actual_signedTail_truncation_diff_norm {Ω f:Vec (n+2)→ℂ}{x:Vec (n+2)}(h:angularLocalGood Ω f x)
    (r:Time N→ℝ)(hr:Monotone r)(R:ℝ)(hR:∀i,0<r i∧r i<R):
    ∀i j:Time N,i<j→‖angularSignedTail Ω f (r j) x-angularSignedTail Ω f (r i) x‖=
      ‖angularTruncation Ω f (r j) R x-angularTruncation Ω f (r i) R x‖:=by
  intro i j hij
  rw [←angularSignedTail_sub_good h (hR i).1 (hR i).2.le,←angularSignedTail_sub_good h (hR j).1 (hR j).2.le]
  congr 1
  ring

def actualFullAngularMaxSq (Ω f:Vec (n+2)→ℂ)(x:Vec (n+2)):ℝ≥0∞:=
  ⨆u:{u:ℝ // 0<u},⨆v:{v:ℝ // 0<v},ENNReal.ofReal (‖angularTruncation Ω f u v x‖^2)
def actualFullAngularVariationSq (Ω f:Vec (n+2)→ℂ)(q:ℝ)(x:Vec (n+2)):ℝ≥0∞:=
  allPositiveVariationSq (fun r=>angularSignedTail Ω f r x) q
def actualFullAngularJumpCount (Ω f:Vec (n+2)→ℂ)(lam:ℝ)(x:Vec (n+2)):ℝ≥0∞:=
  allPositiveJumpCount (fun r=>angularSignedTail Ω f r x) lam

lemma actualFullAngularMaxSq_eq_path {Ω f:Vec (n+2)→ℂ}{x:Vec (n+2)}(h:angularLocalGood Ω f x):
    actualFullAngularMaxSq Ω f x=allPositiveMaxSq (fun r=>angularSignedTail Ω f r x):=by
  unfold actualFullAngularMaxSq allPositiveMaxSq
  apply le_antisymm
  · apply iSup_le
    intro u
    apply iSup_le
    intro v
    by_cases huv:u.val≤v.val
    · rw [←angularSignedTail_sub_good h u.prop huv]
      exact le_iSup_of_le u (le_iSup (fun v:{v:ℝ // 0<v}=>ENNReal.ofReal (‖angularSignedTail Ω f u x-angularSignedTail Ω f v x‖^2)) v)
    · have he:Set.Ioc u.val v.val=∅:=Set.Ioc_eq_empty (not_lt_of_ge (le_of_not_ge huv))
      simp [angularTruncation,radialResponse,he]
  · apply iSup_le
    intro u
    apply iSup_le
    intro v
    rcases le_total u.val v.val with huv|hvu
    · rw [angularSignedTail_sub_good h u.prop huv]
      exact le_iSup_of_le u (le_iSup (fun v:{v:ℝ // 0<v}=>ENNReal.ofReal (‖angularTruncation Ω f u v x‖^2)) v)
    · rw [norm_sub_rev,angularSignedTail_sub_good h v.prop hvu]
      exact le_iSup_of_le v (le_iSup (fun u:{u:ℝ // 0<u}=>ENNReal.ofReal (‖angularTruncation Ω f v u x‖^2)) u)

lemma gridMaxSq_le_angular {Ω f:Vec (n+2)→ℂ}{x:Vec (n+2)}(h:angularLocalGood Ω f x)(m:ℕ):
    gridMaxSq (fun r=>angularSignedTail Ω f r x) m≤finiteAngularMaxSq Ω f (radialGrid m) x:=by
  unfold gridMaxSq pathDiameterSq
  apply Finset.sup_le
  intro p hp
  rcases le_total p.1 p.2 with h1|h2
  · change ENNReal.ofReal (‖angularSignedTail Ω f (radialGrid m p.1) x-angularSignedTail Ω f (radialGrid m p.2) x‖^2)≤_
    rw [angularSignedTail_sub_good h (radialGrid_pos m _) ((radialGrid_strictMono m).monotone h1)]
    exact familyMaxSq_ge (I:=Interval (radialGridN m)) (fun p=>angularTruncation Ω f (radialGrid m p.1) (radialGrid m p.2) x) p
  · change ENNReal.ofReal (‖angularSignedTail Ω f (radialGrid m p.1) x-angularSignedTail Ω f (radialGrid m p.2) x‖^2)≤_
    rw [norm_sub_rev,angularSignedTail_sub_good h (radialGrid_pos m _) ((radialGrid_strictMono m).monotone h2)]
    exact familyMaxSq_ge (I:=Interval (radialGridN m)) (fun p=>angularTruncation Ω f (radialGrid m p.1) (radialGrid m p.2) x) (p.2,p.1)

/-- Full maximal truncation over all real positive inner/outer radii,
arbitrary measurable L² input and mean-zero LlogL angular kernel. -/
theorem actual_L2_full_max {Ω f:Vec (n+2)→ℂ}(hmΩ:Measurable Ω)(hmf:Measurable f)
    (hZero:(∫z,Ω z ∂sphereLaw n)=0){A:ℝ}(hA:0<A)(hMod:orliczModular (sphereLaw n) Ω A≤1)
    (hF:(∫⁻x,ENNReal.ofReal (‖f x‖^2))<⊤):
    (∫⁻x,actualFullAngularMaxSq Ω f x)≤ENNReal.ofReal ((4*A)^2)*planarUnitMaxBudget*(∫⁻x,ENNReal.ofReal (‖f x‖^2)):=by
  have hΩ:=orlicz_g_integrable hmΩ hA (hMod.trans_lt ENNReal.one_lt_top)
  let a:=fun (x:Vec (n+2)) r=>angularSignedTail Ω f r x
  let F:ℕ→Vec (n+2)→ℝ≥0∞:=fun m x=>gridMaxSq (a x) m
  have hg:=actual_angularLocalGood_ae hmΩ hΩ hmf hF
  have he:∀ᵐx:Vec (n+2)∂volume,actualFullAngularMaxSq Ω f x=⨆m,F m x:=by
    filter_upwards [hg] with x hx
    rw [actualFullAngularMaxSq_eq_path hx,allPositiveMaxSq_eq_grid _ (actual_angularSignedTail_good_continuousOn hx)]
  rw [lintegral_congr_ae he]
  have hM:∀m,Measurable (F m):=fun m=>familyMaxSq_measurable _ (fun p:Interval (radialGridN m)=>
    (angularSignedTail_measurable hmΩ hmf (radialGrid m p.1)).sub (angularSignedTail_measurable hmΩ hmf (radialGrid m p.2)))
  rw [lintegral_iSup hM (fun m k hmk x=>gridMaxSq_mono (a x) hmk)]
  apply iSup_le
  intro m
  exact (lintegral_mono_ae (hg.mono fun x hx=>gridMaxSq_le_angular hx m)).trans
    (actual_L2_finite_max (radialGrid m) (radialGrid_strictMono m).monotone (radialGrid_pos m) hmΩ hmf hZero hA hMod hF)

theorem actual_L2_full_variation {q:ℝ}(hq:2<q){Ω f:Vec (n+2)→ℂ}(hmΩ:Measurable Ω)(hmf:Measurable f)
    (hZero:(∫z,Ω z ∂sphereLaw n)=0){A L:ℝ}(hA:0<A)(hL:0<L)(hMod:orliczModular (sphereLaw n) Ω A≤1)
    (hInput:(∫⁻x,ENNReal.ofReal (‖f x‖^2))≤ENNReal.ofReal (L^2)):
    (∫⁻x,actualFullAngularVariationSq Ω f q x)≤ENNReal.ofReal ((4*planarVariationC2 q*A*L)^2):=by
  have hΩ:=orlicz_g_integrable hmΩ hA (hMod.trans_lt ENNReal.one_lt_top)
  let a:=fun (x:Vec (n+2)) r=>angularSignedTail Ω f r x
  let F:ℕ→Vec (n+2)→ℝ≥0∞:=fun m x=>gridVariationSq (a x) q m
  have hg:=actual_angularLocalGood_ae hmΩ hΩ hmf (hInput.trans_lt ENNReal.ofReal_lt_top)
  have he:∀ᵐx:Vec (n+2)∂volume,actualFullAngularVariationSq Ω f q x=⨆m,F m x:=by
    filter_upwards [hg] with x hx
    exact allPositiveVariationSq_eq_grid _ (actual_angularSignedTail_good_continuousOn hx) (by linarith:0<q)
  rw [lintegral_congr_ae he]
  have hM:∀m,Measurable (F m):=fun m=>(finiteVariationPower_measurable _
    (fun i=>angularSignedTail_measurable hmΩ hmf (radialGrid m i)) _).pow_const _
  rw [lintegral_iSup hM (fun m k hmk x=>gridVariationSq_mono (a x) (by linarith:0<q) hmk)]
  apply iSup_le
  intro m
  let R:=radialGrid m (Fin.last (radialGridN m))+1
  have hR:∀i:Time (radialGridN m),0<radialGrid m i∧radialGrid m i<R:=fun i=>⟨radialGrid_pos m i,
    lt_of_le_of_lt ((radialGrid_strictMono m).monotone (Fin.le_last i)) (lt_add_one _)⟩
  have hEq:∀ᵐx:Vec (n+2)∂volume,F m x=(finiteVariationPower (fun i=>angularTruncation Ω f (radialGrid m i) R x) q)^(2/q):=by
    filter_upwards [hg] with x hx
    unfold F gridVariationSq a
    rw [finiteVariationPower_congr_differences _ _ q (actual_signedTail_truncation_diff_norm hx (radialGrid m) (radialGrid_strictMono m).monotone R hR)]
  rw [lintegral_congr_ae hEq]
  exact actual_L2_finite_variation hq (radialGrid m) R (radialGrid_strictMono m).monotone hR hmΩ hmf hZero hA hL hMod hInput

theorem actual_L2_full_jump {Ω f:Vec (n+2)→ℂ}(hmΩ:Measurable Ω)(hmf:Measurable f)
    (hZero:(∫z,Ω z ∂sphereLaw n)=0){A L lam:ℝ}(hA:0<A)(hL:0<L)(hlam:0<lam)(hMod:orliczModular (sphereLaw n) Ω A≤1)
    (hInput:(∫⁻x,ENNReal.ofReal (‖f x‖^2))≤ENNReal.ofReal (L^2)):
    (∫⁻x,actualFullAngularJumpCount Ω f (4*lam) x)≤
      ENNReal.ofReal ((4*planarJumpC2*A*L/lam)^2)*geometricJumpFactor 1 1:=by
  have hΩ:=orlicz_g_integrable hmΩ hA (hMod.trans_lt ENNReal.one_lt_top)
  let a:=fun (x:Vec (n+2)) r=>angularSignedTail Ω f r x
  let F:ℕ→Vec (n+2)→ℝ≥0∞:=fun m x=>gridJumpCount (a x) (4*lam) m
  have hg:=actual_angularLocalGood_ae hmΩ hΩ hmf (hInput.trans_lt ENNReal.ofReal_lt_top)
  have he:∀ᵐx:Vec (n+2)∂volume,actualFullAngularJumpCount Ω f (4*lam) x=⨆m,F m x:=by
    filter_upwards [hg] with x hx
    exact allPositiveJumpCount_eq_grid _ (actual_angularSignedTail_good_continuousOn hx) (by positivity:0<4*lam)
  rw [lintegral_congr_ae he]
  have hM:∀m,Measurable (F m):=fun m=>jumpCount_ennreal_measurable _
    (fun i=>angularSignedTail_measurable hmΩ hmf (radialGrid m i)) _
  rw [lintegral_iSup hM (fun m k hmk x=>gridJumpCount_mono (a x) (4*lam) hmk)]
  apply iSup_le
  intro m
  let R:=radialGrid m (Fin.last (radialGridN m))+1
  have hR:∀i:Time (radialGridN m),0<radialGrid m i∧radialGrid m i<R:=fun i=>⟨radialGrid_pos m i,
    lt_of_le_of_lt ((radialGrid_strictMono m).monotone (Fin.le_last i)) (lt_add_one _)⟩
  have hEq:∀ᵐx:Vec (n+2)∂volume,F m x=(finiteJumpCount (fun i=>angularTruncation Ω f (radialGrid m i) R x) (4*lam):ℝ≥0∞):=by
    filter_upwards [hg] with x hx
    unfold F gridJumpCount a
    rw [finiteJumpCount_congr_differences _ _ _ (actual_signedTail_truncation_diff_norm hx (radialGrid m) (radialGrid_strictMono m).monotone R hR)]
  rw [lintegral_congr_ae hEq]
  exact actual_L2_finite_jump (radialGrid m) R (radialGrid_strictMono m).monotone hR hmΩ hmf hZero hA hL hlam hMod hInput
end
end R324

end

/-! ## R324.ActualFiniteJumpCauchy -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Finset Real Metric
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 2700000
variable {E:Type*}[NormedAddCommGroup E]

/-- Actual infinite-jump obstruction: if a jump of fixed positive size
can always be found after each positive start, every finite count is
realized by an ordered sample. -/
theorem allPositiveJumpCount_eq_top_of_far (a:ℝ→E)(lam:ℝ)
    (h:∀R:ℝ,0<R→∃u v:ℝ,R≤u∧u<v∧lam<‖a v-a u‖):
    allPositiveJumpCount a lam=⊤:=by
  let next:(R:{r:ℝ // 0<r})→ℝ×ℝ:=fun R=>(Classical.choose (h R R.prop),Classical.choose (Classical.choose_spec (h R R.prop)))
  have hNext:∀R:{r:ℝ // 0<r},R.val≤(next R).1∧(next R).1<(next R).2∧lam<‖a (next R).2-a (next R).1‖:=
    fun R=>Classical.choose_spec (Classical.choose_spec (h R R.prop))
  let seq:ℕ→{p:ℝ×ℝ // 0<p.2}:=Nat.rec
    ⟨next ⟨1,by norm_num⟩,lt_of_lt_of_le (by norm_num:0<(1:ℝ))
      ((hNext ⟨1,by norm_num⟩).1.trans (hNext ⟨1,by norm_num⟩).2.1.le)⟩
    (fun _ p=>⟨next ⟨p.val.2,p.prop⟩,lt_of_lt_of_le p.prop
      ((hNext ⟨p.val.2,p.prop⟩).1.trans (hNext ⟨p.val.2,p.prop⟩).2.1.le)⟩)
  let u:=fun k=>(seq k).val.1
  let v:=fun k=>(seq k).val.2
  have hUV:∀k,0<u k∧u k<v k∧lam<‖a (v k)-a (u k)‖:=by
    intro k
    cases k with
    | zero=>
      have hs:=hNext ⟨1,by norm_num⟩
      exact ⟨lt_of_lt_of_le (by norm_num:0<(1:ℝ)) hs.1,hs.2⟩
    | succ k=>
      have hs:=hNext ⟨(seq k).val.2,(seq k).prop⟩
      exact ⟨lt_of_lt_of_le (seq k).prop hs.1,hs.2⟩
  have hStep:∀k,v k≤u (k+1):=fun k=>(hNext ⟨(seq k).val.2,(seq k).prop⟩).1
  let r:ℕ→ℝ:=fun k=>if k%2=0 then u (k/2) else v (k/2)
  have hEven:∀k,r (2*k)=u k:=by
    intro k
    have h1:(2*k)%2=0:=by omega
    have h2:2*k/2=k:=by omega
    simp [r,h1,h2]
  have hOdd:∀k,r (2*k+1)=v k:=by
    intro k
    have h1:(2*k+1)%2=1:=by omega
    have h2:(2*k+1)/2=k:=by omega
    simp [r,h1,h2]
  have hPos:∀k,0<r k:=by
    intro k
    unfold r
    split_ifs
    · exact (hUV _).1
    · exact (hUV _).1.trans (hUV _).2.1
  have hMono:Monotone r:=by
    apply monotone_nat_of_le_succ
    intro k
    by_cases he:k%2=0
    · have hk:k=2*(k/2):=by omega
      conv_lhs=>rw [hk,hEven]
      conv_rhs=>rw [show k+1=2*(k/2)+1 by omega,hOdd]
      exact (hUV _).2.1.le
    · have hk:k=2*(k/2)+1:=by omega
      conv_lhs=>rw [hk,hOdd]
      conv_rhs=>rw [show k+1=2*(k/2+1) by omega,hEven]
      exact hStep _
  have hN:∀m:ℕ,(m+1:ℝ≥0∞)≤allPositiveJumpCount a lam:=by
    intro m
    let R:PositiveSample (2*m+1):=⟨fun i=>r i.val,fun i j hij=>hMono (show i.val≤j.val from hij),fun i=>hPos i.val⟩
    let e:Time m→Interval (2*m+1):=fun i=>(⟨2*i.val,by have hi:=i.isLt;omega⟩,⟨2*i.val+1,by have hi:=i.isLt;omega⟩)
    have he:Function.Injective e:=by
      intro i j he
      have hh:=congrArg (fun p:Interval (2*m+1)=>p.1.val) he
      apply Fin.ext
      change 2*i.val=2*j.val at hh
      omega
    let S:=Finset.univ.image e
    have hS:FiniteJumpFamily (fun i=>a (R.val i)) lam S:=by
      refine ⟨⟨?_,?_⟩,?_⟩
      · intro p hp
        obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hp
        change 2*i.val<2*i.val+1
        omega
      · intro p hp t ht hne
        obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hp
        obtain ⟨j,hj,rfl⟩:=Finset.mem_image.mp ht
        have hij:i≠j:=fun hh=>hne (congrArg e hh)
        have hV:i.val≠j.val:=fun hh=>hij (Fin.ext hh)
        change 2*i.val+1≤2*j.val∨2*j.val+1≤2*i.val
        omega
      · intro p hp
        obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hp
        change lam<‖a (r (2*i.val+1))-a (r (2*i.val))‖
        rw [hOdd,hEven]
        exact (hUV i.val).2.2
    have hCard:S.card=m+1:=by unfold S;rw [Finset.card_image_of_injective _ he,Finset.card_univ,Fintype.card_fin]
    have hc:=finiteJumpCount_ge hS
    rw [hCard] at hc
    refine (show (m+1:ℝ≥0∞)≤(finiteJumpCount (fun i=>a (R.val i)) lam:ℝ≥0∞) by exact_mod_cast hc).trans ?_
    unfold allPositiveJumpCount
    exact le_iSup_of_le (2*m+1) (le_iSup (fun r:PositiveSample (2*m+1)=>(finiteJumpCount (fun i=>a (r.val i)) lam:ℝ≥0∞)) R)
  have hi:⨆m:ℕ,(m:ℝ≥0∞)=⊤:=ENNReal.iSup_natCast
  apply top_unique
  rw [←hi]
  exact iSup_le fun m=> (show (m:ℝ≥0∞) ≤ m+1 from le_self_add).trans (hN m)

lemma allPositiveJumpCount_inv_le (a:ℝ→E)(lam:ℝ):
    allPositiveJumpCount (fun r=>a r⁻¹) lam≤allPositiveJumpCount a lam:=by
  unfold allPositiveJumpCount
  apply iSup_le
  intro N
  apply iSup_le
  intro r
  let s:PositiveSample N:=⟨fun i=>(r.val i.rev)⁻¹,fun i j hij=>inv_anti₀ (r.prop.2 _) (r.prop.1 (Fin.rev_le_rev.mpr hij)),
    fun i=>inv_pos.mpr (r.prop.2 _)⟩
  have h:=finiteJumpCount_reverse_eq (fun i:Time N=>a (s.val i)) lam
  have he:∀i:Time N,s.val i.rev=(r.val i)⁻¹:=fun i=>by unfold s;simp
  simp_rw [he] at h
  change (finiteJumpCount (fun i=>a (r.val i)⁻¹) lam:ℝ≥0∞)≤_
  rw [h]
  exact le_iSup_of_le N (le_iSup (fun r:PositiveSample N=>(finiteJumpCount (fun i=>a (r.val i)) lam:ℝ≥0∞)) s)

theorem actual_finite_jumps_cauchy_atTop (a:ℝ→E)(h:∀lam>0,allPositiveJumpCount a lam≠⊤):
    Cauchy (Filter.map a atTop):=by
  apply Metric.cauchy_iff.mpr
  refine ⟨inferInstance,?_⟩
  intro ε hε
  have hR:∃R:ℝ,0<R∧∀u v:ℝ,R≤u→R≤v→dist (a u) (a v)<ε:=by
    by_contra! hn
    have hb:∀R:ℝ,0<R→∃u v:ℝ,R≤u∧u<v∧ε/2<‖a v-a u‖:=by
      intro R hR
      obtain ⟨u,v,hu,hv,h1⟩:=hn R hR
      have hh:ε/2<‖a v-a u‖:=by rw [norm_sub_rev,←dist_eq_norm];linarith
      have hne:u≠v:=by intro he;rw [he,dist_self] at h1;linarith
      rcases lt_or_gt_of_ne hne with huv|hvu
      · exact ⟨u,v,hu,huv,hh⟩
      · exact ⟨v,u,hv,hvu,by simpa only [norm_sub_rev] using hh⟩
    exact h (ε/2) (by positivity) (allPositiveJumpCount_eq_top_of_far a (ε/2) hb)
  obtain ⟨R,hR,hB⟩:=hR
  refine ⟨a '' Set.Ici R,?_ ,?_⟩
  · change a ⁻¹' (a '' Set.Ici R)∈(atTop:Filter ℝ)
    exact Filter.mem_of_superset (Ici_mem_atTop R) (fun t ht=>⟨t,ht,rfl⟩)
  · intro p hp q hq
    obtain ⟨u,hu,rfl⟩:=hp
    obtain ⟨v,hv,rfl⟩:=hq
    exact hB u v hu hv

theorem actual_finite_jumps_limits [CompleteSpace E](a:ℝ→E)(h:∀lam>0,allPositiveJumpCount a lam≠⊤):
    ∃L0 Linf:E,Tendsto a (𝓝[>] (0:ℝ)) (𝓝 L0)∧Tendsto a atTop (𝓝 Linf):=by
  obtain ⟨Linf,hInf⟩:=cauchy_map_iff_exists_tendsto.mp (actual_finite_jumps_cauchy_atTop a h)
  have hInv:∀lam>0,allPositiveJumpCount (fun r=>a r⁻¹) lam≠⊤:=fun lam hlam=>
    ne_top_of_le_ne_top (h lam hlam) (allPositiveJumpCount_inv_le a lam)
  obtain ⟨L0,h0⟩:=cauchy_map_iff_exists_tendsto.mp (actual_finite_jumps_cauchy_atTop _ hInv)
  refine ⟨L0,Linf,?_ ,hInf⟩
  have hR:=h0.comp tendsto_inv_nhdsGT_zero
  simpa only [Function.comp_def,inv_inv] using hR
end
end R324

end

/-! ## R324.ActualPrincipalValue -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Finset Complex Real Metric
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 3000000
variable {n:ℕ}

lemma fullVariation_finite_implies_jump_finite {E:Type*}[NormedAddCommGroup E](a:ℝ→E){q:ℝ}(hq:0<q)
    (h:allPositiveVariationSq a q≠⊤):
    ∀lam>0,allPositiveJumpCount a lam≠⊤:=by
  intro lam hlam
  let B:=allPositiveVariationSq a q
  let c:=ENNReal.ofReal (lam^q)
  have hc:0<c:=ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hlam _)
  have hBound:allPositiveJumpCount a lam≤B^(q/2)/c:=by
    unfold allPositiveJumpCount
    apply iSup_le
    intro N
    apply iSup_le
    intro r
    have h1:(finiteVariationPower (fun i=>a (r.val i)) q)^(2/q)≤B:=
      le_iSup_of_le N (le_iSup (fun s:PositiveSample N=>(finiteVariationPower (fun i=>a (s.val i)) q)^(2/q)) r)
    have h2:=ENNReal.rpow_le_rpow h1 (show 0≤q/2 by positivity)
    rw [←ENNReal.rpow_mul,show 2/q*(q/2)=1 by field_simp,ENNReal.rpow_one] at h2
    apply (ENNReal.le_div_iff_mul_le (Or.inl hc.ne') (Or.inl ENNReal.ofReal_ne_top)).2
    rw [mul_comm]
    exact (finiteJumpCount_variation_power hq hlam).trans h2
  exact ne_top_of_le_ne_top (ENNReal.div_ne_top (ENNReal.rpow_ne_top_of_nonneg (by positivity) h) hc.ne') hBound

def principalRadiusFilter:Filter (ℝ×ℝ):=(𝓝[>] (0:ℝ)) ×ˢ (atTop : Filter ℝ)
def principalRadiusSequence (m:ℕ):ℝ×ℝ:=(1/((m:ℝ)+1),(m:ℝ)+1)
lemma principalRadiusSequence_tendsto:Tendsto principalRadiusSequence atTop principalRadiusFilter:=by
  have hL:Tendsto (fun m:ℕ=>1/((m:ℝ)+1)) atTop (𝓝[>] (0:ℝ)):=by
    exact tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,Eventually.of_forall fun m=>by change 0<1/((m:ℝ)+1);positivity⟩
  have hR:Tendsto (fun m:ℕ=>(m:ℝ)+1) atTop atTop:=tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  exact hL.prodMk hR
lemma principalRadiusFilter_good:∀ᶠp:ℝ×ℝ in principalRadiusFilter,0<p.1∧p.1≤p.2:=by
  have h1:∀ᶠr:ℝ in 𝓝[>] (0:ℝ),0<r∧r<1:=by
    have h:∀ᶠr:ℝ in 𝓝[>] (0:ℝ),r<1:=(nhdsWithin_le_nhds:𝓝[>] (0:ℝ)≤𝓝 0) (Iio_mem_nhds (by norm_num:0<(1:ℝ)))
    have hp:∀ᶠr:ℝ in 𝓝[>] (0:ℝ),0<r:=self_mem_nhdsWithin
    exact hp.and h
  have h2:∀ᶠr:ℝ in atTop,1≤r:=eventually_ge_atTop 1
  have hg:(∀ᶠp:ℝ×ℝ in principalRadiusFilter,(0<p.1∧p.1<1)∧1≤p.2):=(tendsto_fst.eventually h1).and (tendsto_snd.eventually h2)
  exact hg.mono (fun p hp=>⟨hp.1.1,hp.1.2.le.trans hp.2⟩)

lemma actual_pointwise_principal_exists {Ω f:Vec (n+2)→ℂ}{x:Vec (n+2)}(hg:angularLocalGood Ω f x)
    {q:ℝ}(hq:0<q)(h:actualFullAngularVariationSq Ω f q x≠⊤):
    ∃L:ℂ,Tendsto (fun p:ℝ×ℝ=>angularTruncation Ω f p.1 p.2 x) principalRadiusFilter (𝓝 L):=by
  let a:=fun r=>angularSignedTail Ω f r x
  obtain ⟨L0,Linf,h0,hInf⟩:=actual_finite_jumps_limits a (fullVariation_finite_implies_jump_finite a hq h)
  refine ⟨L0-Linf,?_⟩
  have hT:Tendsto (fun p:ℝ×ℝ=>a p.1-a p.2) principalRadiusFilter (𝓝 (L0-Linf)):=
    by simpa only [principalRadiusFilter,Function.comp_apply] using (h0.comp tendsto_fst).sub (hInf.comp tendsto_snd)
  apply hT.congr'
  filter_upwards [principalRadiusFilter_good] with p hp
  exact angularSignedTail_sub_good hg hp.1 hp.2

/-- Actual pointwise full two-sided principal limit, all ε↓0 and R↑∞.
A measurable representative is chosen by the actual fixed-sequence
limit (which agrees with the full limit a.e.). -/
theorem actual_L2_principal_measurable {Ω f:Vec (n+2)→ℂ}(hmΩ:Measurable Ω)(hmf:Measurable f)
    (hZero:(∫z,Ω z ∂sphereLaw n)=0){A L:ℝ}(hA:0<A)(hL:0<L)(hMod:orliczModular (sphereLaw n) Ω A≤1)
    (hInput:(∫⁻x,ENNReal.ofReal (‖f x‖^2))≤ENNReal.ofReal (L^2)):
    ∃P:Vec (n+2)→ℂ,Measurable P∧
      (∀ᵐx:Vec (n+2)∂volume,Tendsto (fun p:ℝ×ℝ=>angularTruncation Ω f p.1 p.2 x) principalRadiusFilter (𝓝 (P x))):=by
  have hΩ:=orlicz_g_integrable hmΩ hA (hMod.trans_lt ENNReal.one_lt_top)
  have hg:=actual_angularLocalGood_ae hmΩ hΩ hmf (hInput.trans_lt ENNReal.ofReal_lt_top)
  let F:Vec (n+2)→ℝ≥0∞:=fun x=>⨆m,gridVariationSq (fun r=>angularSignedTail Ω f r x) 3 m
  have hMe:Measurable F:=Measurable.iSup (fun m=>(finiteVariationPower_measurable _
    (fun i=>angularSignedTail_measurable hmΩ hmf (radialGrid m i)) _).pow_const _)
  have hEq:∀ᵐx:Vec (n+2)∂volume,actualFullAngularVariationSq Ω f 3 x=F x:=hg.mono (fun x hx=>
    allPositiveVariationSq_eq_grid _ (actual_angularSignedTail_good_continuousOn hx) (by norm_num:0<(3:ℝ)))
  have hFin:(∫⁻x,F x)<⊤:=by
    rw [←lintegral_congr_ae hEq]
    exact (actual_L2_full_variation (by norm_num:2<(3:ℝ)) hmΩ hmf hZero hA hL hMod hInput).trans_lt ENNReal.ofReal_lt_top
  have hAE:∀ᵐx:Vec (n+2)∂volume,∃P:ℂ,Tendsto (fun p:ℝ×ℝ=>angularTruncation Ω f p.1 p.2 x) principalRadiusFilter (𝓝 P):=by
    filter_upwards [hg,hEq,ae_lt_top hMe hFin.ne] with x hx hX hF
    exact actual_pointwise_principal_exists hx (by norm_num:0<(3:ℝ)) (by rw [hX];exact hF.ne)
  let g:ℕ→Vec (n+2)→ℂ:=fun m x=>angularTruncation Ω f (principalRadiusSequence m).1 (principalRadiusSequence m).2 x
  let P':Vec (n+2)→ℂ:=fun x=>limUnder atTop (fun m=>g m x)
  have hT:∀ᵐx:Vec (n+2)∂volume,Tendsto (fun p:ℝ×ℝ=>angularTruncation Ω f p.1 p.2 x) principalRadiusFilter (𝓝 (P' x)):=by
    filter_upwards [hAE] with x hx
    obtain ⟨p,hp⟩:=hx
    have hL:Tendsto (fun m=>g m x) atTop (𝓝 p):=hp.comp principalRadiusSequence_tendsto
    rw [show P' x=p from hL.limUnder_eq]
    exact hp
  have hSeq:∀ᵐx:Vec (n+2)∂volume,Tendsto (fun m=>g m x) atTop (𝓝 (P' x)):=hT.mono (fun x hx=>hx.comp principalRadiusSequence_tendsto)
  have hP:AEMeasurable P' (volume:Measure (Vec (n+2))):=aemeasurable_of_tendsto_metrizable_ae'
    (fun m=>(angularTruncation_any_measurable hmΩ hmf _ _).aemeasurable) hSeq
  refine ⟨hP.mk P',hP.measurable_mk,?_⟩
  filter_upwards [hP.ae_eq_mk,hT] with x hx hy
  rw [←hx]
  exact hy

end
end R324

end

/-! ## R324.ActualPrincipalValueStrong -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Finset Complex Real Metric
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 2800000
variable {n:ℕ}

lemma actualFullAngularMaxSq_ge (Ω f:Vec (n+2)→ℂ)(x:Vec (n+2)){u v:ℝ}(hu:0<u)(hv:0<v):
    ENNReal.ofReal (‖angularTruncation Ω f u v x‖^2)≤actualFullAngularMaxSq Ω f x:=by
  unfold actualFullAngularMaxSq
  exact le_iSup_of_le ⟨u,hu⟩ (le_iSup (fun v:{v:ℝ // 0<v}=>ENNReal.ofReal (‖angularTruncation Ω f u v x‖^2)) ⟨v,hv⟩)

lemma principalValue_norm_le_max {Ω f:Vec (n+2)→ℂ}{x:Vec (n+2)}{P:ℂ}
    (h:Tendsto (fun p:ℝ×ℝ=>angularTruncation Ω f p.1 p.2 x) principalRadiusFilter (𝓝 P)):
    ENNReal.ofReal (‖P‖^2)≤actualFullAngularMaxSq Ω f x:=by
  have ht:=ENNReal.continuous_ofReal.continuousAt.tendsto.comp ((h.comp principalRadiusSequence_tendsto).norm.pow 2)
  exact le_of_tendsto ht (Eventually.of_forall fun m=>actualFullAngularMaxSq_ge Ω f x (by change 0<1/((m:ℝ)+1);positivity) (by change 0<(m:ℝ)+1;positivity))

/-- Strong L² principal limit, with the same dimension-free actual
maximal bound and all real positive ε↓0 and R↑∞. -/
theorem actual_L2_principal_value_strong {Ω f:Vec (n+2)→ℂ}(hmΩ:Measurable Ω)(hmf:Measurable f)
    (hZero:(∫z,Ω z ∂sphereLaw n)=0){A L:ℝ}(hA:0<A)(hL:0<L)(hMod:orliczModular (sphereLaw n) Ω A≤1)
    (hInput:(∫⁻x,ENNReal.ofReal (‖f x‖^2))≤ENNReal.ofReal (L^2)):
    ∃P:Vec (n+2)→ℂ,Measurable P∧
      (∀ᵐx:Vec (n+2)∂volume,Tendsto (fun p:ℝ×ℝ=>angularTruncation Ω f p.1 p.2 x) principalRadiusFilter (𝓝 (P x)))∧
      (∫⁻x,ENNReal.ofReal (‖P x‖^2))≤ENNReal.ofReal ((4*A)^2)*planarUnitMaxBudget*(∫⁻x,ENNReal.ofReal (‖f x‖^2))∧
      Tendsto (fun p:ℝ×ℝ=>∫⁻x,ENNReal.ofReal (‖angularTruncation Ω f p.1 p.2 x-P x‖^2)) principalRadiusFilter (𝓝 0):=by
  obtain ⟨P,hP,hAE⟩:=actual_L2_principal_measurable hmΩ hmf hZero hA hL hMod hInput
  have hF:=hInput.trans_lt ENNReal.ofReal_lt_top
  have hMax:=actual_L2_full_max hmΩ hmf hZero hA hMod hF
  have hMfinite:(∫⁻x,actualFullAngularMaxSq Ω f x)<⊤:=hMax.trans_lt
    (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lt_top_iff_ne_top.mpr planarUnitMaxBudget_finite)) hF)
  have hB:∀ᵐx:Vec (n+2)∂volume,ENNReal.ofReal (‖P x‖^2)≤actualFullAngularMaxSq Ω f x:=
    hAE.mono fun x hx=>principalValue_norm_le_max hx
  refine ⟨P,hP,hAE,(lintegral_mono_ae hB).trans hMax,?_⟩
  haveI:(𝓝[>] (0:ℝ)).IsCountablyGenerated:=by unfold nhdsWithin;infer_instance
  haveI:(atTop:Filter ℝ).IsCountablyGenerated:=atTop_isCountablyGenerated_of_archimedean
  haveI:principalRadiusFilter.IsCountablyGenerated:=by unfold principalRadiusFilter; infer_instance
  let E:ℝ×ℝ→Vec (n+2)→ℝ≥0∞:=fun p x=>ENNReal.ofReal (‖angularTruncation Ω f p.1 p.2 x-P x‖^2)
  have hE:∀p:ℝ×ℝ,Measurable (E p):=fun p=>((angularTruncation_any_measurable hmΩ hmf p.1 p.2).sub hP).norm.pow_const 2 |>.ennreal_ofReal
  have hDom:∀ᶠp:ℝ×ℝ in principalRadiusFilter,∀ᵐx:Vec (n+2)∂volume,E p x≤4*actualFullAngularMaxSq Ω f x:=by
    filter_upwards [principalRadiusFilter_good] with p hp
    filter_upwards [hB] with x hx
    have h1:‖angularTruncation Ω f p.1 p.2 x-P x‖^2≤
       2*(‖angularTruncation Ω f p.1 p.2 x‖^2+‖P x‖^2):=
      (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2).trans (by nlinarith only [sq_nonneg (‖angularTruncation Ω f p.1 p.2 x‖-‖P x‖)])
    refine (ENNReal.ofReal_le_ofReal h1).trans ?_
    rw [ENNReal.ofReal_mul (by norm_num:0≤(2:ℝ)),ENNReal.ofReal_ofNat,ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
    exact (mul_le_mul_right (add_le_add (actualFullAngularMaxSq_ge Ω f x hp.1 (hp.1.trans_le hp.2)) hx) 2).trans_eq (by ring)
  have hDomFin:(∫⁻x,4*actualFullAngularMaxSq Ω f x)≠⊤:=by
    rw [lintegral_const_mul' _ _ (by norm_num)]
    exact ENNReal.mul_ne_top (by norm_num) hMfinite.ne
  have hLim:∀ᵐx:Vec (n+2)∂volume,Tendsto (fun p=>E p x) principalRadiusFilter (𝓝 0):=by
    filter_upwards [hAE] with x hx
    have hC:Tendsto (fun _:ℝ×ℝ=>P x) principalRadiusFilter (𝓝 (P x)):=tendsto_const_nhds
    have ht:=ENNReal.continuous_ofReal.continuousAt.tendsto.comp ((hx.sub hC).norm.pow 2)
    simpa [E,Function.comp_def] using ht
  simpa only [E,lintegral_zero] using tendsto_lintegral_filter_of_dominated_convergence
    (fun x=>4*actualFullAngularMaxSq Ω f x) (Eventually.of_forall hE) hDom hDomFin hLim
end
end R324

end

/-! ## R324.ActualInfiniteTail -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Finset Complex Real
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 2600000
variable {n:ℕ}

def actualAngularTail (Ω f:Vec (n+2)→ℂ)(r:ℝ)(x:Vec (n+2)):ℂ:=
  limUnder atTop (fun R:ℝ=>angularTruncation Ω f r R x)

lemma actualAngularTail_limit_and_eq {Ω f:Vec (n+2)→ℂ}{x:Vec (n+2)}
    (hg:angularLocalGood Ω f x){Linf:ℂ}(hInf:Tendsto (fun r=>angularSignedTail Ω f r x) atTop (𝓝 Linf))
    {r:ℝ}(hr:0<r):
    Tendsto (fun R=>angularTruncation Ω f r R x) atTop (𝓝 (angularSignedTail Ω f r x-Linf))∧
      actualAngularTail Ω f r x=angularSignedTail Ω f r x-Linf:=by
  have h:Tendsto (fun R=>angularTruncation Ω f r R x) atTop (𝓝 (angularSignedTail Ω f r x-Linf)):=by
    apply (tendsto_const_nhds.sub hInf).congr'
    filter_upwards [eventually_ge_atTop r] with R hR
    exact angularSignedTail_sub_good hg hr hR
  exact ⟨h,h.limUnder_eq⟩

lemma actualAngularTail_fullVariation_eq {Ω f:Vec (n+2)→ℂ}{x:Vec (n+2)}
    (hg:angularLocalGood Ω f x){Linf:ℂ}(hInf:Tendsto (fun r=>angularSignedTail Ω f r x) atTop (𝓝 Linf))(q:ℝ):
    allPositiveVariationSq (fun r=>actualAngularTail Ω f r x) q=actualFullAngularVariationSq Ω f q x:=by
  unfold allPositiveVariationSq actualFullAngularVariationSq
  unfold allPositiveVariationSq
  congr 1
  funext N
  congr 1
  funext r
  rw [finiteVariationPower_congr_differences _ (fun i=>angularSignedTail Ω f (r.val i) x) q]
  intro i j hij
  change ‖actualAngularTail Ω f (r.val j) x-actualAngularTail Ω f (r.val i) x‖=_
  rw [(actualAngularTail_limit_and_eq hg hInf (r.prop.2 i)).2,(actualAngularTail_limit_and_eq hg hInf (r.prop.2 j)).2]
  congr 1
  ring

lemma actualAngularTail_fullJump_eq {Ω f:Vec (n+2)→ℂ}{x:Vec (n+2)}
    (hg:angularLocalGood Ω f x){Linf:ℂ}(hInf:Tendsto (fun r=>angularSignedTail Ω f r x) atTop (𝓝 Linf))(lam:ℝ):
    allPositiveJumpCount (fun r=>actualAngularTail Ω f r x) lam=actualFullAngularJumpCount Ω f lam x:=by
  unfold allPositiveJumpCount actualFullAngularJumpCount
  unfold allPositiveJumpCount
  congr 1
  funext N
  congr 1
  funext r
  rw [finiteJumpCount_congr_differences _ (fun i=>angularSignedTail Ω f (r.val i) x) lam]
  intro i j hij
  change ‖actualAngularTail Ω f (r.val j) x-actualAngularTail Ω f (r.val i) x‖=_
  rw [(actualAngularTail_limit_and_eq hg hInf (r.prop.2 i)).2,(actualAngularTail_limit_and_eq hg hInf (r.prop.2 j)).2]
  congr 1
  ring

lemma actual_signedTail_limits_ae {Ω f:Vec (n+2)→ℂ}(hmΩ:Measurable Ω)(hmf:Measurable f)
    (hZero:(∫z,Ω z ∂sphereLaw n)=0){A L:ℝ}(hA:0<A)(hL:0<L)(hMod:orliczModular (sphereLaw n) Ω A≤1)
    (hInput:(∫⁻x,ENNReal.ofReal (‖f x‖^2))≤ENNReal.ofReal (L^2)):
    ∀ᵐx:Vec (n+2)∂volume,angularLocalGood Ω f x∧
      ∃L0 Linf:ℂ,Tendsto (fun r=>angularSignedTail Ω f r x) (𝓝[>] (0:ℝ)) (𝓝 L0)∧
        Tendsto (fun r=>angularSignedTail Ω f r x) atTop (𝓝 Linf):=by
  have hΩ:=orlicz_g_integrable hmΩ hA (hMod.trans_lt ENNReal.one_lt_top)
  have hg:=actual_angularLocalGood_ae hmΩ hΩ hmf (hInput.trans_lt ENNReal.ofReal_lt_top)
  let F:Vec (n+2)→ℝ≥0∞:=fun x=>⨆m,gridVariationSq (fun r=>angularSignedTail Ω f r x) 3 m
  have hMe:Measurable F:=Measurable.iSup (fun m=>(finiteVariationPower_measurable _
    (fun i=>angularSignedTail_measurable hmΩ hmf (radialGrid m i)) _).pow_const _)
  have hEq:∀ᵐx:Vec (n+2)∂volume,actualFullAngularVariationSq Ω f 3 x=F x:=hg.mono (fun x hx=>
    allPositiveVariationSq_eq_grid _ (actual_angularSignedTail_good_continuousOn hx) (by norm_num:0<(3:ℝ)))
  have hFin:(∫⁻x,F x)<⊤:=by
    rw [←lintegral_congr_ae hEq]
    exact (actual_L2_full_variation (by norm_num:2<(3:ℝ)) hmΩ hmf hZero hA hL hMod hInput).trans_lt ENNReal.ofReal_lt_top
  filter_upwards [hg,hEq,ae_lt_top hMe hFin.ne] with x hx hX hF
  exact ⟨hx,actual_finite_jumps_limits _ (fullVariation_finite_implies_jump_finite _ (by norm_num:0<(3:ℝ)) (by change actualFullAngularVariationSq Ω f 3 x≠⊤;rw [hX];exact hF.ne))⟩

/-- Literal infinite outer-tail interpretation in the source. All
epsilon>0 simultaneously, and its path differs from the normalized
primitive by one constant, so all disjoint-list variations/jumps are
exactly preserved. -/
theorem actual_L2_infinite_tail_path {Ω f:Vec (n+2)→ℂ}(hmΩ:Measurable Ω)(hmf:Measurable f)
    (hZero:(∫z,Ω z ∂sphereLaw n)=0){A L:ℝ}(hA:0<A)(hL:0<L)(hMod:orliczModular (sphereLaw n) Ω A≤1)
    (hInput:(∫⁻x,ENNReal.ofReal (‖f x‖^2))≤ENNReal.ofReal (L^2)):
    ∀ᵐx:Vec (n+2)∂volume,
      (∀r>0,Tendsto (fun R=>angularTruncation Ω f r R x) atTop (𝓝 (actualAngularTail Ω f r x)))∧
      (∀q:ℝ,allPositiveVariationSq (fun r=>actualAngularTail Ω f r x) q=actualFullAngularVariationSq Ω f q x)∧
      (∀lam:ℝ,allPositiveJumpCount (fun r=>actualAngularTail Ω f r x) lam=actualFullAngularJumpCount Ω f lam x)∧
      ∃P:ℂ,Tendsto (fun r=>actualAngularTail Ω f r x) (𝓝[>] (0:ℝ)) (𝓝 P):=by
  filter_upwards [actual_signedTail_limits_ae hmΩ hmf hZero hA hL hMod hInput] with x hx
  obtain ⟨hg,L0,Linf,h0,hInf⟩:=hx
  refine ⟨?_,fun q=>actualAngularTail_fullVariation_eq hg hInf q,fun lam=>actualAngularTail_fullJump_eq hg hInf lam,L0-Linf,?_⟩
  · intro r hr
    rw [(actualAngularTail_limit_and_eq hg hInf hr).2]
    exact (actualAngularTail_limit_and_eq hg hInf hr).1
  · apply (h0.sub tendsto_const_nhds).congr'
    filter_upwards [self_mem_nhdsWithin (s:=Set.Ioi (0:ℝ)) (a:=0)] with r hr
    exact (actualAngularTail_limit_and_eq hg hInf hr).2.symm

theorem actual_L2_tail_variation {q:ℝ}(hq:2<q){Ω f:Vec (n+2)→ℂ}(hmΩ:Measurable Ω)(hmf:Measurable f)
    (hZero:(∫z,Ω z ∂sphereLaw n)=0){A L:ℝ}(hA:0<A)(hL:0<L)(hMod:orliczModular (sphereLaw n) Ω A≤1)
    (hInput:(∫⁻x,ENNReal.ofReal (‖f x‖^2))≤ENNReal.ofReal (L^2)):
    (∫⁻x,allPositiveVariationSq (fun r=>actualAngularTail Ω f r x) q)≤ENNReal.ofReal ((4*planarVariationC2 q*A*L)^2):=by
  rw [lintegral_congr_ae ((actual_L2_infinite_tail_path hmΩ hmf hZero hA hL hMod hInput).mono fun x hx=>hx.2.1 q)]
  exact actual_L2_full_variation hq hmΩ hmf hZero hA hL hMod hInput

theorem actual_L2_tail_jump {Ω f:Vec (n+2)→ℂ}(hmΩ:Measurable Ω)(hmf:Measurable f)
    (hZero:(∫z,Ω z ∂sphereLaw n)=0){A L lam:ℝ}(hA:0<A)(hL:0<L)(hlam:0<lam)(hMod:orliczModular (sphereLaw n) Ω A≤1)
    (hInput:(∫⁻x,ENNReal.ofReal (‖f x‖^2))≤ENNReal.ofReal (L^2)):
    (∫⁻x,allPositiveJumpCount (fun r=>actualAngularTail Ω f r x) (4*lam))≤ENNReal.ofReal ((4*planarJumpC2*A*L/lam)^2)*geometricJumpFactor 1 1:=by
  rw [lintegral_congr_ae ((actual_L2_infinite_tail_path hmΩ hmf hZero hA hL hMod hInput).mono fun x hx=>hx.2.2.1 (4*lam))]
  exact actual_L2_full_jump hmΩ hmf hZero hA hL hlam hMod hInput

/-- The source's one-sided epsilon→0 limit after the genuine infinite
outer tail exists, with the same P as the two-sided strong limit. -/
theorem actual_L2_source_principal {Ω f:Vec (n+2)→ℂ}(hmΩ:Measurable Ω)(hmf:Measurable f)
    (hZero:(∫z,Ω z ∂sphereLaw n)=0){A L:ℝ}(hA:0<A)(hL:0<L)(hMod:orliczModular (sphereLaw n) Ω A≤1)
    (hInput:(∫⁻x,ENNReal.ofReal (‖f x‖^2))≤ENNReal.ofReal (L^2)):
    ∃P:Vec (n+2)→ℂ,Measurable P∧
      (∀ᵐx:Vec (n+2)∂volume,Tendsto (fun r=>actualAngularTail Ω f r x) (𝓝[>] (0:ℝ)) (𝓝 (P x)))∧
      (∫⁻x,ENNReal.ofReal (‖P x‖^2))≤ENNReal.ofReal ((4*A)^2)*planarUnitMaxBudget*(∫⁻x,ENNReal.ofReal (‖f x‖^2))∧
      Tendsto (fun p:ℝ×ℝ=>∫⁻x,ENNReal.ofReal (‖angularTruncation Ω f p.1 p.2 x-P x‖^2)) principalRadiusFilter (𝓝 0):=by
  obtain ⟨P,hP,hPae,hB,hStrong⟩:=actual_L2_principal_value_strong hmΩ hmf hZero hA hL hMod hInput
  refine ⟨P,hP,?_ ,hB,hStrong⟩
  filter_upwards [hPae,actual_signedTail_limits_ae hmΩ hmf hZero hA hL hMod hInput] with x hPx hx
  obtain ⟨hg,L0,Linf,h0,hInf⟩:=hx
  have hDouble:Tendsto (fun p:ℝ×ℝ=>angularTruncation Ω f p.1 p.2 x) principalRadiusFilter (𝓝 (L0-Linf)):=by
    apply ((h0.comp tendsto_fst).sub (hInf.comp tendsto_snd)).congr'
    filter_upwards [principalRadiusFilter_good] with p hp
    exact angularSignedTail_sub_good hg hp.1 hp.2
  have he:P x=L0-Linf:=tendsto_nhds_unique (hPx.comp principalRadiusSequence_tendsto) (hDouble.comp principalRadiusSequence_tendsto)
  rw [he]
  apply (h0.sub tendsto_const_nhds).congr'
  filter_upwards [self_mem_nhdsWithin (s:=Set.Ioi (0:ℝ)) (a:=0)] with r hr
  exact (actualAngularTail_limit_and_eq hg hInf hr).2.symm
end
end R324

end

/-! ## R324.ActualL2SourceNorm -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Finset Complex Real
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 3000000
variable {n:ℕ}

def angularAdmissibleScale (Ω:Vec (n+2)→ℂ):Set ℝ:={A|0<A∧orliczModular (sphereLaw n) Ω A≤1}
def angularLuxemburgNorm (Ω:Vec (n+2)→ℂ):ℝ:=sInf (angularAdmissibleScale Ω)
lemma angularLuxemburgNorm_nonneg {Ω:Vec (n+2)→ℂ}(h:(angularAdmissibleScale Ω).Nonempty):
    0≤angularLuxemburgNorm Ω:=le_csInf h (fun a ha=>ha.1.le)

lemma squared_bound_of_all_positive_budgets {B E C:ℝ≥0∞}(hE:E≠⊤)(hC:C≠⊤)
    (h:∀L:ℝ,0<L→E≤ENNReal.ofReal (L^2)→B≤C*ENNReal.ofReal (L^2)):B≤C*E:=by
  let J:ℕ→ℝ:=fun m=>Real.sqrt (E.toReal+1/((m:ℝ)+1))
  have hJ:∀m,0<J m:=fun m=>Real.sqrt_pos.mpr (by positivity)
  have hEq:∀m,J m^2=E.toReal+1/((m:ℝ)+1):=fun m=>Real.sq_sqrt (by positivity)
  have hI:∀m,E≤ENNReal.ofReal (J m^2):=by
    intro m
    rw [hEq,←ENNReal.ofReal_toReal hE,ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
    exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right (show 0≤1/((m:ℝ)+1) by positivity))
  have hT:Tendsto (fun m=>C*ENNReal.ofReal (J m^2)) atTop (𝓝 (C*E)):=by
    simp_rw [hEq]
    have ht:Tendsto (fun m:ℕ=>E.toReal+1/((m:ℝ)+1)) atTop (𝓝 E.toReal):=by
      simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_add E.toReal
    have hh:=ENNReal.continuous_ofReal.continuousAt.tendsto.comp ht
    rw [ENNReal.ofReal_toReal hE] at hh
    exact ENNReal.Tendsto.const_mul hh (Or.inr hC)
  exact ge_of_tendsto hT (Eventually.of_forall fun m=>h (J m) (hJ m) (hI m))

lemma squared_bound_of_all_angular_scales {Ω:Vec (n+2)→ℂ}(hΩ:(angularAdmissibleScale Ω).Nonempty)
    {B C:ℝ≥0∞}(hC:C≠⊤)(h:∀A∈angularAdmissibleScale Ω,B≤C*ENNReal.ofReal (A^2)):
    B≤C*ENNReal.ofReal ((angularLuxemburgNorm Ω)^2):=by
  let t:=angularLuxemburgNorm Ω
  have ht:0≤t:=angularLuxemburgNorm_nonneg hΩ
  have hAll:∀m:ℕ,B≤C*ENNReal.ofReal ((t+1/((m:ℝ)+1))^2):=by
    intro m
    obtain ⟨A,hA,hL⟩:=exists_lt_of_csInf_lt hΩ (show sInf (angularAdmissibleScale Ω)<t+1/((m:ℝ)+1) by
      change t< t+1/((m:ℝ)+1)
      exact lt_add_of_pos_right _ (by positivity))
    exact (h A hA).trans (mul_le_mul_right (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hA.1.le hL.le 2)) _)
  have hT:Tendsto (fun m:ℕ=>t+1/((m:ℝ)+1)) atTop (𝓝 t):=by
    simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_add t
  exact ge_of_tendsto (ENNReal.Tendsto.const_mul
    (ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hT.pow 2)) (Or.inr hC)) (Eventually.of_forall hAll)

def sourceMaxC2:ℝ≥0∞:=16*planarUnitMaxBudget
def sourceVariationC2 (q:ℝ):ℝ≥0∞:=ENNReal.ofReal ((4*planarVariationC2 q)^2)
def sourceJumpC2:ℝ≥0∞:=ENNReal.ofReal ((16*planarJumpC2)^2)*geometricJumpFactor 1 1
lemma sourceMaxC2_finite:sourceMaxC2≠⊤:=ENNReal.mul_ne_top (by norm_num) planarUnitMaxBudget_finite
lemma sourceVariationC2_finite (q:ℝ):sourceVariationC2 q≠⊤:=ENNReal.ofReal_ne_top
lemma sourceJumpC2_finite:sourceJumpC2≠⊤:=ENNReal.mul_ne_top ENNReal.ofReal_ne_top (geometricJumpFactor_ne_top (by norm_num:0<(1:ℝ)) (by norm_num:1<(2:ℝ)))

theorem actual_L2_max_Luxemburg {Ω f:Vec (n+2)→ℂ}(hmΩ:Measurable Ω)(hmf:Measurable f)
    (hZero:(∫z,Ω z ∂sphereLaw n)=0)(hΩ:(angularAdmissibleScale Ω).Nonempty)
    (hF:(∫⁻x,ENNReal.ofReal (‖f x‖^2))<⊤):
    (∫⁻x,actualFullAngularMaxSq Ω f x)≤ sourceMaxC2*(∫⁻x,ENNReal.ofReal (‖f x‖^2))*ENNReal.ofReal ((angularLuxemburgNorm Ω)^2):=by
  apply squared_bound_of_all_angular_scales hΩ (ENNReal.mul_ne_top sourceMaxC2_finite hF.ne)
  intro A hA
  refine (actual_L2_full_max hmΩ hmf hZero hA.1 hA.2 hF).trans_eq ?_
  have h:ENNReal.ofReal ((4*A)^2)=16*ENNReal.ofReal (A^2):=by
    rw [←ENNReal.ofReal_ofNat (n:=16),←ENNReal.ofReal_mul (by norm_num:0≤(16:ℝ))]
    congr 1
    ring
  rw [h]
  unfold sourceMaxC2
  ring

theorem actual_L2_variation_Luxemburg {Ω f:Vec (n+2)→ℂ}(hmΩ:Measurable Ω)(hmf:Measurable f)
    (hZero:(∫z,Ω z ∂sphereLaw n)=0)(hΩ:(angularAdmissibleScale Ω).Nonempty)
    (hF:(∫⁻x,ENNReal.ofReal (‖f x‖^2))<⊤){q:ℝ}(hq:2<q):
    (∫⁻x,allPositiveVariationSq (fun r=>actualAngularTail Ω f r x) q)≤
      sourceVariationC2 q*(∫⁻x,ENNReal.ofReal (‖f x‖^2))*ENNReal.ofReal ((angularLuxemburgNorm Ω)^2):=by
  apply squared_bound_of_all_angular_scales hΩ (ENNReal.mul_ne_top (sourceVariationC2_finite q) hF.ne)
  intro A hA
  have h: (∫⁻x,allPositiveVariationSq (fun r=>actualAngularTail Ω f r x) q)≤
      (sourceVariationC2 q*ENNReal.ofReal (A^2))*(∫⁻x,ENNReal.ofReal (‖f x‖^2)):=by
    apply squared_bound_of_all_positive_budgets hF.ne (ENNReal.mul_ne_top (sourceVariationC2_finite q) ENNReal.ofReal_ne_top)
    intro L hL hI
    refine (actual_L2_tail_variation hq hmΩ hmf hZero hA.1 hL hA.2 hI).trans_eq ?_
    unfold sourceVariationC2
    rw [←ENNReal.ofReal_mul (sq_nonneg _),←ENNReal.ofReal_mul (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
    congr 1
    ring
  exact h.trans_eq (by ring)

theorem actual_L2_jump_Luxemburg {Ω f:Vec (n+2)→ℂ}(hmΩ:Measurable Ω)(hmf:Measurable f)
    (hZero:(∫z,Ω z ∂sphereLaw n)=0)(hΩ:(angularAdmissibleScale Ω).Nonempty)
    (hF:(∫⁻x,ENNReal.ofReal (‖f x‖^2))<⊤){lam:ℝ}(hlam:0<lam):
    ENNReal.ofReal (lam^2)*(∫⁻x,allPositiveJumpCount (fun r=>actualAngularTail Ω f r x) lam)≤
      sourceJumpC2*(∫⁻x,ENNReal.ofReal (‖f x‖^2))*ENNReal.ofReal ((angularLuxemburgNorm Ω)^2):=by
  apply squared_bound_of_all_angular_scales hΩ (ENNReal.mul_ne_top sourceJumpC2_finite hF.ne)
  intro A hA
  have h:ENNReal.ofReal (lam^2)*(∫⁻x,allPositiveJumpCount (fun r=>actualAngularTail Ω f r x) lam)≤
      (sourceJumpC2*ENNReal.ofReal (A^2))*(∫⁻x,ENNReal.ofReal (‖f x‖^2)):=by
    apply squared_bound_of_all_positive_budgets hF.ne (ENNReal.mul_ne_top sourceJumpC2_finite ENNReal.ofReal_ne_top)
    intro L hL hI
    have h:=actual_L2_tail_jump hmΩ hmf hZero hA.1 hL (show 0<lam/4 by positivity) hA.2 hI
    rw [show 4*(lam/4)=lam by ring] at h
    refine (mul_le_mul_right h (ENNReal.ofReal (lam^2))).trans_eq ?_
    unfold sourceJumpC2
    rw [←mul_assoc,←ENNReal.ofReal_mul (sq_nonneg _)]
    have he:lam^2*(4*planarJumpC2*A*L/(lam/4))^2=((16*planarJumpC2)^2)*(A^2)*(L^2):=by field_simp;ring
    rw [he,ENNReal.ofReal_mul (mul_nonneg (sq_nonneg _) (sq_nonneg _)),ENNReal.ofReal_mul (sq_nonneg _)]
    ring
  exact h.trans_eq (by ring)

theorem actual_L2_source_principal_strong_tail {Ω f:Vec (n+2)→ℂ}(hmΩ:Measurable Ω)(hmf:Measurable f)
    (hZero:(∫z,Ω z ∂sphereLaw n)=0)(hΩ:(angularAdmissibleScale Ω).Nonempty)
    (hF:(∫⁻x,ENNReal.ofReal (‖f x‖^2))<⊤):
    ∃P:Vec (n+2)→ℂ,Measurable P∧
      (∀ᵐx:Vec (n+2)∂volume,Tendsto (fun r=>actualAngularTail Ω f r x) (𝓝[>] (0:ℝ)) (𝓝 (P x)))∧
      (∫⁻x,ENNReal.ofReal (‖P x‖^2))≤ sourceMaxC2*(∫⁻x,ENNReal.ofReal (‖f x‖^2))*ENNReal.ofReal ((angularLuxemburgNorm Ω)^2)∧
      Tendsto (fun r:ℝ=>∫⁻x,ENNReal.ofReal (‖actualAngularTail Ω f r x-P x‖^2)) (𝓝[>] (0:ℝ)) (𝓝 0):=by
  have hΩcopy:=hΩ
  obtain ⟨A,hA⟩:=hΩ
  let L:=Real.sqrt ((∫⁻x,ENNReal.ofReal (‖f x‖^2)).toReal+1)
  have hL:0<L:=Real.sqrt_pos.mpr (by positivity)
  have hI:(∫⁻x,ENNReal.ofReal (‖f x‖^2))≤ENNReal.ofReal (L^2):=by
    unfold L
    rw [Real.sq_sqrt (by positivity),←ENNReal.ofReal_toReal hF.ne,ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  obtain ⟨P,hP,hPae,hPB,hStrong⟩:=actual_L2_principal_value_strong hmΩ hmf hZero hA.1 hL hA.2 hI
  have hTail:=actual_L2_infinite_tail_path hmΩ hmf hZero hA.1 hL hA.2 hI
  have hPV:∀ᵐx:Vec (n+2)∂volume,Tendsto (fun r=>actualAngularTail Ω f r x) (𝓝[>] (0:ℝ)) (𝓝 (P x)):=by
    filter_upwards [hPae,actual_signedTail_limits_ae hmΩ hmf hZero hA.1 hL hA.2 hI] with x hPx hx
    obtain ⟨hg,L0,Linf,h0,hInf⟩:=hx
    have hDouble:Tendsto (fun p:ℝ×ℝ=>angularTruncation Ω f p.1 p.2 x) principalRadiusFilter (𝓝 (L0-Linf)):=by
      apply ((h0.comp tendsto_fst).sub (hInf.comp tendsto_snd)).congr'
      filter_upwards [principalRadiusFilter_good] with p hp
      exact angularSignedTail_sub_good hg hp.1 hp.2
    have he:P x=L0-Linf:=tendsto_nhds_unique (hPx.comp principalRadiusSequence_tendsto) (hDouble.comp principalRadiusSequence_tendsto)
    rw [he]
    apply (h0.sub tendsto_const_nhds).congr'
    filter_upwards [self_mem_nhdsWithin (s:=Set.Ioi (0:ℝ)) (a:=0)] with r hr
    exact (actualAngularTail_limit_and_eq hg hInf hr).2.symm
  refine ⟨P,hP,hPV,(lintegral_mono_ae (hPae.mono fun x hx=>principalValue_norm_le_max hx)).trans
    (actual_L2_max_Luxemburg hmΩ hmf hZero hΩcopy hF),?_⟩
  apply ENNReal.tendsto_nhds_zero.mpr
  intro ε hε
  let η:ℝ≥0∞:=min ε 1/2
  have hMin:0 < min ε (1:ℝ≥0∞):=lt_min hε (by norm_num)
  have hε2:0<η:=ENNReal.div_pos hMin.ne' (by norm_num)
  have hε2le:η<ε:=(ENNReal.half_lt_self hMin.ne' (ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _))).trans_le (min_le_left _ _)
  have hSmall:∀ᶠp:ℝ×ℝ in principalRadiusFilter,(∫⁻x,ENNReal.ofReal (‖angularTruncation Ω f p.1 p.2 x-P x‖^2))≤η:=
    (ENNReal.tendsto_nhds_zero.mp hStrong) η hε2
  have hCur:=hSmall.curry
  filter_upwards [hCur,self_mem_nhdsWithin (s:=Set.Ioi (0:ℝ)) (a:=0)] with r hr hr0
  let g:ℕ→Vec (n+2)→ℝ≥0∞:=fun m x=>ENNReal.ofReal (‖angularTruncation Ω f r (m:ℝ) x-P x‖^2)
  have hg:∀m,Measurable (g m):=fun m=>((angularTruncation_any_measurable hmΩ hmf r m).sub hP).norm.pow_const 2 |>.ennreal_ofReal
  have hAE:∀ᵐx:Vec (n+2)∂volume,Tendsto (fun m=>g m x) atTop
      (𝓝 (ENNReal.ofReal (‖actualAngularTail Ω f r x-P x‖^2))):=by
    filter_upwards [hTail] with x hx
    have hT: Tendsto (fun m:ℕ=>angularTruncation Ω f r (m:ℝ) x) atTop (𝓝 (actualAngularTail Ω f r x)):=
      (hx.1 r hr0).comp tendsto_natCast_atTop_atTop
    have hC:Tendsto (fun _ :ℕ=>P x) atTop (𝓝 (P x)):=tendsto_const_nhds
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp ((hT.sub hC).norm.pow 2)
  have hFatou:(∫⁻x,ENNReal.ofReal (‖actualAngularTail Ω f r x-P x‖^2))≤liminf (fun m=>∫⁻x,g m x) atTop:=by
    rw [lintegral_congr_ae (hAE.mono fun x hx=>hx.liminf_eq.symm)]
    exact lintegral_liminf_le hg
  have hSmallSeq:∀ᶠm:ℕ in atTop,(∫⁻x,g m x)≤η:=tendsto_natCast_atTop_atTop.eventually hr
  exact (hFatou.trans ((liminf_le_liminf hSmallSeq).trans_eq (liminf_const _))).trans hε2le.le
end
end R324

end

/-! ## R324.ActualLocalizedTailDecayBounded -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Finset Real Complex
open scoped ENNReal NNReal Topology Classical BigOperators
local instance : SigmaFinite annulusParamMeasure:=by unfold annulusParamMeasure;infer_instance
noncomputable section
set_option maxHeartbeats 3500000
lemma localizedTailOperator_measurable_actual {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (S:Finset ℤ)(h l:ℤ){f:Plane→ℂ}(hmf:Measurable f):
    Measurable (localizedTailOperator K S h l f):=
  Finset.measurable_sum _ (fun j _=>actualAnnulusAt_measurable hmK hK _ (heatDifference_measurable_actual _ hmf))
lemma localizedTail_actual_ae_limit {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)(S:Finset ℤ)(h l:ℤ)
    (g:ℕ→Plane→ℂ)(f:Plane→ℂ)(hmg:∀n,Measurable (g n))(hmf:Measurable f){M:ℝ}(hM:∀n x,‖g n x‖≤M)
    (hLim:∀ᵐx:Plane ∂volume,Tendsto (fun n=>g n x) atTop (𝓝 (f x))):
    ∀ᵐx:Plane ∂volume,Tendsto (fun n=>localizedTailOperator K S h l (g n) x) atTop
      (𝓝 (localizedTailOperator K S h l f x)):=by
  have hEach:∀j:ℤ,∀ᵐx:Plane ∂volume,Tendsto (fun n=>localizedAnnulusOperator K j h (g n) x) atTop
     (𝓝 (localizedAnnulusOperator K j h f x)):=by
    intro j
    exact actual_shiftConvolution_ae_limit annulusParamMeasure (annulusWeight_measurable hmK) (annulusWeight_integrable hmK hK)
      (annulusShift_measurable _) (fun n=>heatDifference (j-h) (g n)) (heatDifference (j-h) f)
      (fun n=>heatDifference_measurable_actual _ (hmg n)) (heatDifference_measurable_actual _ hmf)
      (fun n=>heatDifference_bound_actual _ (hmg n) (hM n)) (actual_heatDifference_ae_limit _ g f hmg hmf hM hLim)
  filter_upwards [ae_all_iff.mpr hEach] with x hx
  unfold localizedTailOperator
  exact tendsto_finsetSum _ (fun j _=>hx j)
def originalLongDecayC (m:ℕ)(h:ℤ)(q:ℝ):ℝ≥0∞:=
  ENNReal.ofReal ((6000*variationScale q)^2)*(offsetFactor m h)^2
lemma originalLongDecayC_finite (m:ℕ)(h:ℤ)(q:ℝ):originalLongDecayC m h q≠⊤:=
  ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.pow_ne_top (offsetFactor_finite _ _))

theorem actual_originalLocalized_L2_bounded_budget {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (hZero:∫z,K z ∂circleProb=0)(m:ℕ)(hLA:annularL1 K≤1)(hAtom:annularL2 K≤(2:ℝ≥0∞)^m)
    (S:Finset ℤ)(h:ℤ){N:ℕ}(l:Time N→ℤ)(hl:StrictMono l){q lam:ℝ}(hq:2<q)(hlam:0<lam)
    {f:Plane→ℂ}(hmf:Measurable f){M J:ℝ}(hM:∀x,‖f x‖≤M)(hJ:0<J)
    (hBudget:(∫⁻x,ENNReal.ofReal (‖f x‖^2))≤ENNReal.ofReal (J^2)):
    (∫⁻x,finiteMaxSq (fun i=>localizedTailOperator K S h (l i) f x))≤originalLongDecayC m h q*ENNReal.ofReal (J^2) ∧
    (∫⁻x,(finiteVariationPower (fun i=>localizedTailOperator K S h (l i) f x) q)^(2/q))≤originalLongDecayC m h q*ENNReal.ofReal (J^2) ∧
    ENNReal.ofReal (lam^2)*(∫⁻x,(finiteJumpCount (fun i=>localizedTailOperator K S h (l i) f x) lam:ℝ≥0∞))≤originalLongDecayC m h q*ENNReal.ofReal (J^2):=by
  let g:=inputMollified f
  have hmg:∀n,Measurable (g n):=fun n=>(inputMollifiedSchwartz hmf hM n).continuous.measurable
  have hBg:∀n x,‖g n x‖≤M:=fun n=>inputMollified_bound hmf hM n
  have hBudgetG:∀n,(∫⁻x,ENNReal.ofReal (‖g n x‖^2))≤ENNReal.ofReal (J^2):=fun n=>(actual_inputMollified_L2_contraction hmf n).trans hBudget
  let a:=fun n x i=>localizedTailOperator K S h (l i) (g n) x
  let b:=fun x i=>localizedTailOperator K S h (l i) f x
  have hma:∀n i,Measurable (fun x=>a n x i):=fun n i=>localizedTailOperator_measurable_actual hmK hK S h (l i) (hmg n)
  have hAE:∀ᵐx:Plane ∂volume,∀i,Tendsto (fun n=>a n x i) atTop (𝓝 (b x i)):=
    ae_all_iff.mpr (fun i=>localizedTail_actual_ae_limit hmK hK S h (l i) g f hmg hmf hBg (actual_inputMollified_ae_tendsto hmf hM))
  have hA1:annularL1 K≤ENNReal.ofReal 1:=by simpa using hLA
  have hA2:annularL2 K≤(2:ℝ≥0∞)^m*ENNReal.ofReal 1:=by simpa using hAtom
  have hEq:ENNReal.ofReal ((variationScale q*6000*offsetCost m 1 h*J)^2)=originalLongDecayC m h q*ENNReal.ofReal (J^2):=by
    have hP:0≤offsetCost m 1 h:=(offsetCost_pos m (by norm_num:0<(1:ℝ)) h).le
    have hC:0≤variationScale q:= (variationScale_pos q).le
    unfold originalLongDecayC
    rw [show variationScale q*6000*offsetCost m 1 h*J=(6000*variationScale q)*(offsetCost m 1 h)*J by ring,
      mul_pow,mul_pow,ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (sq_nonneg _),ENNReal.ofReal_pow hP,offsetCost_ofReal m (by norm_num:0≤(1:ℝ)) h,
      ENNReal.ofReal_one,one_mul]
  have hSm:ENNReal.ofReal ((6000*offsetCost m 1 h*J)^2)≤originalLongDecayC m h q*ENNReal.ofReal (J^2):=by
    rw [←hEq]
    apply ENNReal.ofReal_le_ofReal
    have hC:1≤variationScale q:=by unfold variationScale;exact le_add_of_nonneg_right ENNReal.toReal_nonneg
    have hD:0≤6000*offsetCost m 1 h*J:=mul_nonneg (mul_nonneg (by norm_num) (offsetCost_pos m (by norm_num:0<(1:ℝ)) h).le) hJ.le
    exact pow_le_pow_left₀ hD (by calc
      _≤variationScale q*(6000*offsetCost m 1 h*J):=le_mul_of_one_le_left hD hC
      _=_:=by ring) 2
  refine ⟨actual_finite_max_L2_ae_limit volume a b hma hAE _ (fun n=>?_),?_,?_⟩
  · exact (actual_localized_tail_max_L2 hmK hK hZero m (by norm_num) hA1 hA2 S h l hl
      (fourierFunction_schwartz (inputMollifiedSchwartz hmf hM n)) hJ (hBudgetG n)).trans hSm
  · refine actual_finite_variation_L2_ae_limit volume a b hma (by linarith:0<q) hAE _ (fun n=>?_)
    exact (actual_localized_tail_variation_L2 hmK hK hZero m (by norm_num) hA1 hA2 S h l hl hq
      (fourierFunction_schwartz (inputMollifiedSchwartz hmf hM n)) hJ (hBudgetG n)).trans_eq hEq
  · apply actual_jump_L2_ae_limit volume a b hma hAE hlam
    intro n
    exact (actual_localized_tail_jump_L2 hmK hK hZero m (by norm_num) hA1 hA2 S h l hl
      (fourierFunction_schwartz (inputMollifiedSchwartz hmf hM n)) hJ hlam (hBudgetG n)).trans hSm

theorem actual_originalLocalized_L2_bounded {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (hZero:∫z,K z ∂circleProb=0)(m:ℕ)(hLA:annularL1 K≤1)(hAtom:annularL2 K≤(2:ℝ≥0∞)^m)
    (S:Finset ℤ)(h:ℤ){N:ℕ}(l:Time N→ℤ)(hl:StrictMono l){q lam:ℝ}(hq:2<q)(hlam:0<lam)
    {f:Plane→ℂ}(hf:BoundedData volume f):
    (∫⁻x,finiteMaxSq (fun i=>localizedTailOperator K S h (l i) f x))≤originalLongDecayC m h q*(∫⁻x,ENNReal.ofReal (‖f x‖^2)) ∧
    (∫⁻x,(finiteVariationPower (fun i=>localizedTailOperator K S h (l i) f x) q)^(2/q))≤originalLongDecayC m h q*(∫⁻x,ENNReal.ofReal (‖f x‖^2)) ∧
    ENNReal.ofReal (lam^2)*(∫⁻x,(finiteJumpCount (fun i=>localizedTailOperator K S h (l i) f x) lam:ℝ≥0∞))≤originalLongDecayC m h q*(∫⁻x,ENNReal.ofReal (‖f x‖^2)):=by
  have hF: (∫⁻x,ENNReal.ofReal (‖f x‖^2))≠⊤:=by
    simpa [Real.rpow_two] using boundedData_power_finite hf (p:=2) (by norm_num)
  have hC:=originalLongDecayC_finite m h q
  have h:=fun J hJ hBudget=>actual_originalLocalized_L2_bounded_budget hmK hK hZero m hLA hAtom S h l hl hq hlam hf.1 hf.2.2.choose_spec.2 (J:=J) hJ hBudget
  exact ⟨squared_bound_of_all_positive_budgets hF hC (fun J hJ hBJ=>(h J hJ hBJ).1),
    squared_bound_of_all_positive_budgets hF hC (fun J hJ hBJ=>(h J hJ hBJ).2.1),
    squared_bound_of_all_positive_budgets hF hC (fun J hJ hBJ=>(h J hJ hBJ).2.2)⟩
end
end R324

end

/-! ## R324.ActualDoubleLocalizedDecayL2 -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Finset Real Complex
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 3500000
lemma doubleLocalizedTail_original_eq {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (S:Finset ℤ)(h l:ℤ){f:Plane→ℂ}(hf:BoundedData volume f)(x:Plane):
    doubleLocalizedTail K S h l f x=4*localizedTailOperator K S h l f x-localizedTailOperator K S (h-1) l f x:=by
  unfold doubleLocalizedTail doubleLocalizedTotal localizedTailOperator
  have he:∀j:ℤ,doubleLocalizedAnnulus K j h f x=4*localizedAnnulusOperator K j h f x-localizedAnnulusOperator K j (h-1) f x:=by
    intro j
    unfold doubleLocalizedAnnulus heatDoubleFactor localizedAnnulusOperator dyadicAnnulusOperator
    change actualAnnulusAt K ((2:ℝ)^j) ((fun y=>(4:ℂ)*heatDifference (j-h) f y)-heatDifference (j-h+1) f) x=_
    rw [annulus_input_sub_actual hmK hK _ ((hf.heatDifference _).const_mul_plane _) (hf.heatDifference _),
      actual_annulus_input_const_mul,show j-(h-1)=j-h+1 by ring]
    rfl
  simp_rw [he]
  rw [Finset.sum_sub_distrib,Finset.mul_sum]
lemma finiteMaxSq_double_sub {N:ℕ}(a b:Time N→ℂ):
    finiteMaxSq (fun i=>4*a i-b i)≤32*(finiteMaxSq a+finiteMaxSq b):=by
  apply finiteMaxSq_le
  intro i
  have hh:‖4*a i-b i‖^2≤32*(‖a i‖^2+‖b i‖^2):=by
    have h:=norm_sub_le (4*a i) (b i)
    rw [norm_mul,show ‖(4:ℂ)‖=4 by norm_num] at h
    have h2:=pow_le_pow_left₀ (norm_nonneg _) h 2
    exact h2.trans (by nlinarith [sq_nonneg (4*‖a i‖-‖b i‖),sq_nonneg ‖b i‖])
  refine (ENNReal.ofReal_le_ofReal hh).trans ?_
  rw [ENNReal.ofReal_mul (by norm_num:0≤(32:ℝ)),ENNReal.ofReal_ofNat,ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
  exact mul_le_mul_right (add_le_add (finiteMaxSq_ge a i) (finiteMaxSq_ge b i)) _
lemma finiteVariationSq_double_sub {N:ℕ}(a b:Time N→ℂ){q:ℝ}(hq:2≤q):
    (finiteVariationPower (fun i=>4*a i-b i) q)^(2/q)≤
      64*((finiteVariationPower a q)^(2/q)+(finiteVariationPower b q)^(2/q)):=by
  let u:=fun i=>(4:ℝ)•a i
  let v:=fun i=>-b i
  have hq0:0<q:=by linarith
  have hSub:∀i j:Time N,‖4*a j-b j-(4*a i-b i)‖≤‖u j-u i‖+‖v j-v i‖:=by
    intro i j
    unfold u v
    rw [Complex.real_smul,Complex.real_smul]
    norm_num
    rw [show 4*a j-b j-(4*a i-b i)=(4*a j-4*a i)+(-b j- -b i) by ring]
    simpa only [sub_neg_eq_add] using norm_add_le (4*a j-4*a i) (-b j- -b i)
  have h1:=finiteVariationSquared_triangle_gate (fun i=>4*a i-b i) u v hq hSub
  have hU:finiteVariationPower u q=ENNReal.ofReal ((4:ℝ)^q)*finiteVariationPower a q:=finiteVariationPower_smul a (by norm_num) hq0.le
  have hV:finiteVariationPower v q≤finiteVariationPower b q:=finiteVariationPower_norm_le v b hq0.le
    (fun i j=>by unfold v;rw [show -b j- -b i=-(b j-b i) by ring,norm_neg])
  refine h1.trans ?_
  rw [hU,ENNReal.mul_rpow_of_nonneg _ _ (by positivity),ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (by norm_num) _) (by positivity),
    ←Real.rpow_mul (by norm_num:0≤(4:ℝ)),show q*(2/q)=2 by field_simp,Real.rpow_two]
  norm_num
  have hV':(finiteVariationPower v q)^(2/q)≤(finiteVariationPower b q)^(2/q):=ENNReal.rpow_le_rpow hV (by positivity)
  refine (mul_le_mul_right (add_le_add_right hV' _) _).trans ?_
  calc
    _=64*(finiteVariationPower a q)^(2/q)+4*(finiteVariationPower b q)^(2/q):=by ring
    _≤64*(finiteVariationPower a q)^(2/q)+64*(finiteVariationPower b q)^(2/q):=add_le_add_right (mul_le_mul_left (by norm_num) _) _
    _=_:=by ring
lemma finiteJumpCount_neg_actual {N:ℕ}(a:Time N→ℂ)(u:ℝ):finiteJumpCount (fun i=>-a i) u=finiteJumpCount a u:=by
  unfold finiteJumpCount
  congr 1
  apply Finset.filter_congr
  intro S hS
  unfold FiniteJumpFamily
  simp_rw [show ∀x y:ℂ,-x- -y=-(x-y) by intro x y;ring,norm_neg]
lemma finiteJumpCount_double_sub {N:ℕ}(a b:Time N→ℂ)(lam:ℝ):
    finiteJumpCount (fun i=>4*a i-b i) lam≤finiteJumpCount a (lam/8)+finiteJumpCount b (lam/2):=by
  have h:=finiteJumpCount_add (fun i=>(4:ℝ)•a i) (fun i=>-b i) (lam/2) (lam/2)
  rw [finiteJumpCount_smul _ (by norm_num:0<(4:ℝ)),finiteJumpCount_neg_actual,show lam/2+lam/2=lam by ring,show lam/2/4=lam/8 by ring] at h
  simpa only [Complex.real_smul,Complex.ofReal_ofNat,sub_eq_add_neg] using h

def doubleLongDecayFactor (m:ℕ)(h:ℤ):ℝ≥0∞:=(offsetFactor m h)^2+(offsetFactor m (h-1))^2
def doubleLongDecayC2 (q:ℝ):ℝ≥0∞:=64*ENNReal.ofReal ((6000*variationScale q)^2)
lemma doubleLongDecayFactor_finite (m:ℕ)(h:ℤ):doubleLongDecayFactor m h≠⊤:=
  ENNReal.add_ne_top.mpr ⟨ENNReal.pow_ne_top (offsetFactor_finite _ _),ENNReal.pow_ne_top (offsetFactor_finite _ _)⟩
lemma doubleLongDecayFactor_ne_zero (m:ℕ)(h:ℤ):doubleLongDecayFactor m h≠0:=by
  unfold doubleLongDecayFactor
  exact ne_of_gt ((pos_of_ne_zero (pow_ne_zero _ (ne_of_gt (offsetFactor_positive _ _)))).trans_le le_self_add)

theorem actual_doubleLocalized_decay_L2 {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (hZero:∫z,K z ∂circleProb=0)(m:ℕ)(hLA:annularL1 K≤1)(hAtom:annularL2 K≤(2:ℝ≥0∞)^m)
    (S:Finset ℤ)(h:ℤ){N:ℕ}(l:Time N→ℤ)(hl:StrictMono l){q lam:ℝ}(hq:2<q)(hlam:0<lam)
    {f:Plane→ℂ}(hf:BoundedData volume f):
    (∫⁻x,finiteMaxSq (fun i=>doubleLocalizedTail K S h (l i) f x))≤doubleLongDecayC2 q*doubleLongDecayFactor m h*(∫⁻x,ENNReal.ofReal (‖f x‖^2)) ∧
    (∫⁻x,(finiteVariationPower (fun i=>doubleLocalizedTail K S h (l i) f x) q)^(2/q))≤doubleLongDecayC2 q*doubleLongDecayFactor m h*(∫⁻x,ENNReal.ofReal (‖f x‖^2)) ∧
    (∫⁻x,ENNReal.ofReal (lam^2)*(finiteJumpCount (fun i=>doubleLocalizedTail K S h (l i) f x) lam:ℝ≥0∞))≤doubleLongDecayC2 q*doubleLongDecayFactor m h*(∫⁻x,ENNReal.ofReal (‖f x‖^2)):=by
  let a:=fun x i=>localizedTailOperator K S h (l i) f x
  let b:=fun x i=>localizedTailOperator K S (h-1) (l i) f x
  have hmA:∀i,Measurable (fun x=>a x i):=fun i=>localizedTailOperator_measurable_actual hmK hK S h (l i) hf.1
  have hmB:∀i,Measurable (fun x=>b x i):=fun i=>localizedTailOperator_measurable_actual hmK hK S (h-1) (l i) hf.1
  have he:∀x i,doubleLocalizedTail K S h (l i) f x=4*a x i-b x i:=fun x i=>doubleLocalizedTail_original_eq hmK hK S h (l i) hf x
  have hA:=actual_originalLocalized_L2_bounded hmK hK hZero m hLA hAtom S h l hl hq (by positivity:0<lam/8) hf
  have hB:=actual_originalLocalized_L2_bounded hmK hK hZero m hLA hAtom S (h-1) l hl hq (by positivity:0<lam/2) hf
  refine ⟨?_,?_,?_⟩
  · simp_rw [he]
    refine (lintegral_mono (fun x=>finiteMaxSq_double_sub (a x) (b x))).trans ?_
    rw [lintegral_const_mul _ ((finiteMaxSq_measurable _ hmA).fun_add (finiteMaxSq_measurable _ hmB)),
      lintegral_add_left (finiteMaxSq_measurable _ hmA)]
    refine (mul_le_mul_right (add_le_add hA.1 hB.1) _).trans ?_
    unfold originalLongDecayC doubleLongDecayC2 doubleLongDecayFactor
    calc
      _=32*ENNReal.ofReal ((6000*variationScale q)^2)*((offsetFactor m h)^2+(offsetFactor m (h-1))^2)*
           (∫⁻x,ENNReal.ofReal (‖f x‖^2)):=by ring
      _≤_:=mul_le_mul_left (mul_le_mul_left (mul_le_mul_left (by norm_num) _) _) _
  · simp_rw [he]
    refine (lintegral_mono (fun x=>finiteVariationSq_double_sub (a x) (b x) hq.le)).trans ?_
    have hm1:Measurable (fun x=>(finiteVariationPower (a x) q)^(2/q)):=(finiteVariationPower_measurable _ hmA _).pow_const _
    have hm2:Measurable (fun x=>(finiteVariationPower (b x) q)^(2/q)):=(finiteVariationPower_measurable _ hmB _).pow_const _
    rw [lintegral_const_mul _ (hm1.fun_add hm2),lintegral_add_left hm1]
    exact (mul_le_mul_right (add_le_add hA.2.1 hB.2.1) _).trans_eq (by unfold originalLongDecayC doubleLongDecayC2 doubleLongDecayFactor;ring)
  · have hPt:∀x,ENNReal.ofReal (lam^2)*(finiteJumpCount (fun i=>doubleLocalizedTail K S h (l i) f x) lam:ℝ≥0∞)≤
      64*(ENNReal.ofReal ((lam/8)^2)*(finiteJumpCount (a x) (lam/8):ℝ≥0∞))+
       4*(ENNReal.ofReal ((lam/2)^2)*(finiteJumpCount (b x) (lam/2):ℝ≥0∞)):=by
      intro x
      simp_rw [he]
      have hh:=finiteJumpCount_double_sub (a x) (b x) lam
      have hcast:(finiteJumpCount (fun i=>4*a x i-b x i) lam:ℝ≥0∞)≤
        (finiteJumpCount (a x) (lam/8):ℝ≥0∞)+(finiteJumpCount (b x) (lam/2):ℝ≥0∞):=by exact_mod_cast hh
      refine (mul_le_mul_right hcast _).trans_eq ?_
      have h1:ENNReal.ofReal (lam^2)=64*ENNReal.ofReal ((lam/8)^2):=by rw [←ENNReal.ofReal_ofNat (n:=64),←ENNReal.ofReal_mul (by norm_num)];congr 1;ring
      have h2:ENNReal.ofReal (lam^2)=4*ENNReal.ofReal ((lam/2)^2):=by rw [←ENNReal.ofReal_ofNat (n:=4),←ENNReal.ofReal_mul (by norm_num)];congr 1;ring
      rw [mul_add]
      congr 1
      · rw [h1];ring
      · rw [h2];ring
    have hm1:=jumpCount_ennreal_measurable _ hmA (lam/8)
    have hm2:=jumpCount_ennreal_measurable _ hmB (lam/2)
    refine (lintegral_mono hPt).trans ?_
    rw [lintegral_add_left (measurable_const.fun_mul (measurable_const.fun_mul hm1)),lintegral_const_mul _ (measurable_const.fun_mul hm1),
      lintegral_const_mul _ hm1,lintegral_const_mul _ (measurable_const.fun_mul hm2),lintegral_const_mul _ hm2]
    refine (add_le_add (mul_le_mul_right hA.2.2 _) (mul_le_mul_right hB.2.2 _)).trans ?_
    unfold originalLongDecayC doubleLongDecayC2 doubleLongDecayFactor
    calc
      _≤64*(ENNReal.ofReal ((6000*variationScale q)^2)*(offsetFactor m h)^2*(∫⁻x,ENNReal.ofReal (‖f x‖^2)))+
          64*(ENNReal.ofReal ((6000*variationScale q)^2)*(offsetFactor m (h-1))^2*(∫⁻x,ENNReal.ofReal (‖f x‖^2))):=
        add_le_add_right (mul_le_mul_left (by norm_num) _) _
      _=_:=by ring
end
end R324

end

/-! ## R324.ActualSplitInterpolation -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Real
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 3300000
variable {X:Type*}[MeasurableSpace X]{μ:Measure X}[SigmaFinite μ]
theorem actual_split_interpolation (T U:(X→ℂ)→X→ℝ)
    (hm:∀f,BoundedData μ f→Measurable (T f))(hpos:∀f,BoundedData μ f→∀x,0≤T f x)
    (hmU:∀f,BoundedData μ f→Measurable (U f))(hposU:∀f,BoundedData μ f→∀x,0≤U f x)
    (hSub:∀f g,BoundedData μ f→BoundedData μ g→∀x,T (f+g) x≤2*(U f x+U g x))
    {r p s a:ℝ}(hr:0<r)(hrp:r<p)(hps:p<s)(hp:1<p)(ha:0<a)
    (Cr Cs:ℝ≥0∞)
    (hR:∀f,BoundedData μ f→(∫⁻x,ENNReal.ofReal ((U f x)^r) ∂μ)≤Cr*(∫⁻x,ENNReal.ofReal (‖f x‖^r) ∂μ))
    (hS:∀f,BoundedData μ f→(∫⁻x,ENNReal.ofReal ((U f x)^s) ∂μ)≤Cs*(∫⁻x,ENNReal.ofReal (‖f x‖^s) ∂μ))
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
  have hh:{x|t<T f x}⊆{x|t/4<U L x}∪{x|t/4<U S x}:=by
    intro x hx
    by_contra hn
    have h1:¬t/4<U L x:=fun h=>hn (Or.inl h)
    have h2:¬t/4<U S x:=fun h=>hn (Or.inr h)
    have h3:=hSub L S hL hS' x
    rw [←he] at h3
    change t<T f x at hx
    linarith
  refine (measure_mono hh).trans ((measure_union_le _ _).trans ?_)
  have hhL:= (actual_power_markov (hmU _ hL) (hposU _ hL) (r:=r) ht hr).trans
    (mul_le_mul_right (hR _ hL) _)
  have hhS:= (actual_power_markov (hmU _ hS') (hposU _ hS') (r:=s) ht (by linarith)).trans
    (mul_le_mul_right (hS _ hS') _)
  unfold L at hhL
  unfold S at hhS
  rw [power_indicator_lintegral hf.1 hmE hr] at hhL
  rw [power_indicator_lintegral hf.1 hmE.compl (by linarith:0<s)] at hhS
  have hE':Eᶜ={x|‖f x‖≤a*t}:=by ext x; simp [E,not_lt]
  rw [hE'] at hhS
  unfold L S
  rw [hE']
  refine (add_le_add hhL hhS).trans_eq ?_
  unfold E
  ring
end
end R324

end

/-! ## R324.ActualBalancedSplit -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Real
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 3300000
theorem actual_balanced_split {X:Type*}[MeasurableSpace X]{μ:Measure X}[SigmaFinite μ]
    (T U:(X→ℂ)→X→ℝ)
    (hm:∀f,BoundedData μ f→Measurable (T f))(hpos:∀f,BoundedData μ f→∀x,0≤T f x)
    (hmU:∀f,BoundedData μ f→Measurable (U f))(hposU:∀f,BoundedData μ f→∀x,0≤U f x)
    (hSub:∀f g,BoundedData μ f→BoundedData μ g→∀x,T (f+g) x≤2*(U f x+U g x))
    {r p s:ℝ}(hr:0<r)(hrp:r<p)(hps:p<s)(hp:1<p)
    (Cr Cs d:ℝ≥0∞)(hd:d≠0)(hdt:d≠⊤)(lo:Bool)
    (hR:∀f,BoundedData μ f→(∫⁻x,ENNReal.ofReal ((U f x)^r) ∂μ)≤
      (Cr*(if lo then d else 1))*(∫⁻x,ENNReal.ofReal (‖f x‖^r) ∂μ))
    (hS:∀f,BoundedData μ f→(∫⁻x,ENNReal.ofReal ((U f x)^s) ∂μ)≤
      (Cs*(if lo then 1 else d))*(∫⁻x,ENNReal.ofReal (‖f x‖^s) ∂μ))
    {f:X→ℂ}(hf:BoundedData μ f):
    (∫⁻x,ENNReal.ofReal ((T f x)^p) ∂μ)≤
      (ENNReal.ofReal (4^r)*Cr*ENNReal.ofReal p*ENNReal.ofReal (p-r)⁻¹+
       ENNReal.ofReal (4^s)*Cs*ENNReal.ofReal p*ENNReal.ofReal (s-p)⁻¹)*
        d^(if lo then (s-p)/(s-r) else (p-r)/(s-r))*(∫⁻x,ENNReal.ofReal (‖f x‖^p) ∂μ):=by
  let u:ℝ:=if lo then 1/(s-r) else -1/(s-r)
  let a:=d.toReal^u
  have ha:0<a:=Real.rpow_pos_of_pos (ENNReal.toReal_pos hd hdt) _
  have h:=actual_split_interpolation T U hm hpos hmU hposU hSub hr hrp hps hp ha _ _ hR hS hf
  refine h.trans_eq ?_
  rw [show ENNReal.ofReal (a^(r-p)/(p-r))=d^(u*(r-p))*ENNReal.ofReal (p-r)⁻¹ from
    balanced_scale_power d hd hdt u (r-p) (p-r) (by linarith),
    show ENNReal.ofReal (a^(s-p)/(s-p))=d^(u*(s-p))*ENNReal.ofReal (s-p)⁻¹ from
    balanced_scale_power d hd hdt u (s-p) (s-p) (by linarith)]
  have hsr:s-r≠0:=by linarith
  cases lo
  · simp only [Bool.false_eq_true,if_false,mul_one]
    have hu:u= -1/(s-r):=rfl
    have e1:u*(r-p)=(p-r)/(s-r):=by rw [hu];ring
    have e2:1+u*(s-p)=(p-r)/(s-r):=by rw [hu];field_simp <;> ring
    rw [e1]
    have hD:d*d^(u*(s-p))=d^((p-r)/(s-r)):=by
      conv_lhs=> lhs; rw [←ENNReal.rpow_one d]
      rw [←ENNReal.rpow_add _ _ hd hdt,e2]
    congr 1
    calc
      _=((ENNReal.ofReal (4^r)*Cr*ENNReal.ofReal p*ENNReal.ofReal (p-r)⁻¹)*d^((p-r)/(s-r))+
          (ENNReal.ofReal (4^s)*Cs*ENNReal.ofReal p*ENNReal.ofReal (s-p)⁻¹)*(d*d^(u*(s-p)))):=by ring
      _=_:=by rw [hD];ring
  · simp only [if_pos rfl,if_true,mul_one]
    have hu:u=1/(s-r):=rfl
    have e1:1+u*(r-p)=(s-p)/(s-r):=by rw [hu];field_simp <;> ring
    have e2:u*(s-p)=(s-p)/(s-r):=by rw [hu];ring
    -- combine the one additional decay factor with the first endpoint
    rw [e2]
    have hD:d*d^(u*(r-p))=d^((s-p)/(s-r)):=by
      conv_lhs=> lhs; rw [←ENNReal.rpow_one d]
      rw [←ENNReal.rpow_add _ _ hd hdt,e1]
    congr 1
    calc
      _=((ENNReal.ofReal (4^r)*Cr*ENNReal.ofReal p*ENNReal.ofReal (p-r)⁻¹)*(d*d^(u*(r-p)))+
          (ENNReal.ofReal (4^s)*Cs*ENNReal.ofReal p*ENNReal.ofReal (s-p)⁻¹)*d^((s-p)/(s-r))):=by ring
      _=_:=by rw [hD];ring
end
end R324

end

/-! ## R324.ActualLongPathGauge -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Finset Real Complex
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 3600000
variable {N:ℕ}
def longGaugeSq (kind:Fin 3)(q lam:ℝ)(a:Time N→ℂ):ℝ≥0∞:=
  if kind=0 then finiteMaxSq a else
  if kind=1 then (finiteVariationPower a q)^(2/q) else
  ENNReal.ofReal (lam^2)*(finiteJumpCount a lam:ℝ≥0∞)
def longGauge (kind:Fin 3)(q lam:ℝ)(a:Time N→ℂ):ℝ:=Real.sqrt (longGaugeSq kind q lam a).toReal
lemma longGaugeSq_finite (kind:Fin 3)(q lam:ℝ)(a:Time N→ℂ)(hq:2<q):
    longGaugeSq kind q lam a≠⊤:=by
  unfold longGaugeSq
  split_ifs
  · exact ne_top_of_le_ne_top (ENNReal.sum_ne_top.mpr (fun _ _=>ENNReal.ofReal_ne_top)) (finiteMaxSq_le_square_sum a)
  · exact ENNReal.rpow_ne_top_of_nonneg (by positivity) (finiteVariationPower_ne_top a q)
  · exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.natCast_ne_top _)
lemma longGauge_measurable {X:Type*}[MeasurableSpace X](kind:Fin 3)(q lam:ℝ)
    (a:X→Time N→ℂ)(hm:∀i,Measurable (fun x=>a x i)):
    Measurable (fun x=>longGauge kind q lam (a x)):=by
  unfold longGauge longGaugeSq
  refine Measurable.sqrt (Measurable.ennreal_toReal ?_)
  split_ifs
  · exact finiteMaxSq_measurable _ hm
  · exact (finiteVariationPower_measurable _ hm _).pow_const _
  · exact measurable_const.mul (jumpCount_ennreal_measurable _ hm _)
lemma longGauge_nonneg (kind:Fin 3)(q lam:ℝ)(a:Time N→ℂ):0≤longGauge kind q lam a:=Real.sqrt_nonneg _
lemma longGauge_moment (kind:Fin 3)(q lam:ℝ)(a:Time N→ℂ)(hq:2<q){p:ℝ}(hp:0<p):
    ENNReal.ofReal ((longGauge kind q lam a)^p)=(longGaugeSq kind q lam a)^(p/2):=by
  unfold longGauge
  rw [Real.sqrt_eq_rpow,←Real.rpow_mul ENNReal.toReal_nonneg,show (1/2:ℝ)*p=p/2 by ring,
    ←ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by positivity),ENNReal.ofReal_toReal (longGaugeSq_finite kind q lam a hq)]
lemma longGaugeSq_split (kind:Fin 3)(q lam:ℝ)(a b:Time N→ℂ)(hq:2<q):
    longGaugeSq kind q lam (fun i=>a i+b i)≤4*(longGaugeSq kind q (lam/2) a+longGaugeSq kind q (lam/2) b):=by
  unfold longGaugeSq
  split_ifs with h0 h1
  · exact (finiteMaxSq_add a b).trans (mul_le_mul_left (by norm_num) _)
  · exact finiteVariationSquared_triangle_gate (fun i=>a i+b i) a b hq.le (fun i j=>by
      rw [show a j+b j-(a i+b i)=(a j-a i)+(b j-b i) by ring];exact norm_add_le _ _)
  · have h:=finiteJumpCount_add a b (lam/2) (lam/2)
    rw [show lam/2+lam/2=lam by ring] at h
    have hc:(finiteJumpCount (fun i=>a i+b i) lam:ℝ≥0∞)≤
      (finiteJumpCount a (lam/2):ℝ≥0∞)+(finiteJumpCount b (lam/2):ℝ≥0∞):=by exact_mod_cast h
    refine (mul_le_mul_right hc _).trans_eq ?_
    rw [show ENNReal.ofReal (lam^2)=4*ENNReal.ofReal ((lam/2)^2) by
      rw [←ENNReal.ofReal_ofNat (n:=4),←ENNReal.ofReal_mul (by norm_num)];congr 1;ring]
    ring
lemma longGauge_split (kind:Fin 3)(q lam:ℝ)(a b:Time N→ℂ)(hq:2<q):
    longGauge kind q lam (fun i=>a i+b i)≤2*(longGauge kind q (lam/2) a+longGauge kind q (lam/2) b):=by
  let A:=longGaugeSq kind q (lam/2) a
  let B:=longGaugeSq kind q (lam/2) b
  have hA:A≠⊤:=longGaugeSq_finite _ _ _ _ hq
  have hB:B≠⊤:=longGaugeSq_finite _ _ _ _ hq
  have hF:4*(A+B)≠⊤:=ENNReal.mul_ne_top (by norm_num) (ENNReal.add_ne_top.mpr ⟨hA,hB⟩)
  have hp:=ENNReal.toReal_mono hF (longGaugeSq_split kind q lam a b hq)
  rw [ENNReal.toReal_mul,ENNReal.toReal_add hA hB] at hp
  norm_num at hp
  unfold longGauge
  change Real.sqrt _≤2*(Real.sqrt A.toReal+Real.sqrt B.toReal)
  exact (Real.sqrt_le_iff).mpr ⟨by positivity,by
    nlinarith [Real.sq_sqrt (ENNReal.toReal_nonneg (a:=A)),Real.sq_sqrt (ENNReal.toReal_nonneg (a:=B)),
      mul_nonneg (Real.sqrt_nonneg A.toReal) (Real.sqrt_nonneg B.toReal)]⟩
lemma localizedTailOperator_add_bounded {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (S:Finset ℤ)(h l:ℤ){f g:Plane→ℂ}(hf:BoundedData volume f)(hg:BoundedData volume g)(x:Plane):
    localizedTailOperator K S h l (f+g) x=localizedTailOperator K S h l f x+localizedTailOperator K S h l g x:=by
  unfold localizedTailOperator localizedAnnulusOperator dyadicAnnulusOperator
  simp_rw [heatDifference_add_bounded _ hf hg,shiftConvolution_add_plane _ _ _ (annulusWeight_integrable hmK hK) (annulusShift_measurable _) (hf.heatDifference _) (hg.heatDifference _)]
  rw [Finset.sum_add_distrib]
lemma doubleLocalizedTail_add_bounded {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (S:Finset ℤ)(h l:ℤ){f g:Plane→ℂ}(hf:BoundedData volume f)(hg:BoundedData volume g)(x:Plane):
    doubleLocalizedTail K S h l (f+g) x=doubleLocalizedTail K S h l f x+doubleLocalizedTail K S h l g x:=by
  rw [doubleLocalizedTail_original_eq hmK hK S h l (hf.add_plane hg),
    doubleLocalizedTail_original_eq hmK hK S h l hf,doubleLocalizedTail_original_eq hmK hK S h l hg,
    localizedTailOperator_add_bounded hmK hK S h l hf hg,localizedTailOperator_add_bounded hmK hK S (h-1) l hf hg]
  ring
end
end R324

end
