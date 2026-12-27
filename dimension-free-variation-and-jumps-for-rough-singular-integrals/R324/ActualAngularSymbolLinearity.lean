module

public import R324.ActualJumpPerturbation
public import R324.FiniteDisjointPath
public import Mathlib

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
/-! ## R324.Orlicz -/

@[expose] public section

/-!
# R324: Orlicz Young Function and Luxemburg Norm

Formalizes the Orlicz Young function `Φ(u) = u * log(e + u)` and Luxemburg norm
properties used in Section 2 and Section 4 of R324 (*Dimension-Free Variation
and Jumps for Rough Singular Integrals*, Peng–Tang–Zheng).
-/

open MeasureTheory Set Filter Topology Real

namespace R324

/-- The Orlicz Young function `Φ(u) = u * log(e + u)` for `u : ℝ`. -/
noncomputable def Phi (u : ℝ) : ℝ := u * Real.log (Real.exp 1 + u)

@[simp]
lemma Phi_zero : Phi 0 = 0 := by
  simp [Phi]

lemma exp_one_add_pos {u : ℝ} (hu : 0 ≤ u) : 0 < Real.exp 1 + u := by
  have := Real.exp_pos 1
  linarith

lemma log_exp_one_add_ge_one {u : ℝ} (hu : 0 ≤ u) : 1 ≤ Real.log (Real.exp 1 + u) := by
  calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
    _ ≤ Real.log (Real.exp 1 + u) :=
      Real.log_le_log (Real.exp_pos 1) (by linarith)

lemma Phi_nonneg {u : ℝ} (hu : 0 ≤ u) : 0 ≤ Phi u := by
  unfold Phi
  exact mul_nonneg hu (le_trans zero_le_one (log_exp_one_add_ge_one hu))

/-- Lower bound `u ≤ Φ(u)` for `u ≥ 0`, giving `‖K‖₁ ≤ ‖K‖_Φ`. -/
lemma le_Phi {u : ℝ} (hu : 0 ≤ u) : u ≤ Phi u := by
  unfold Phi
  calc u = u * 1 := (mul_one u).symm
    _ ≤ u * Real.log (Real.exp 1 + u) :=
      mul_le_mul_of_nonneg_left (log_exp_one_add_ge_one hu) hu

lemma Phi_monoOn : MonotoneOn Phi (Ici 0) := by
  intro x hx y hy hxy
  unfold Phi
  apply mul_le_mul hxy
  · exact Real.log_le_log (exp_one_add_pos hx) (by linarith)
  · exact le_trans zero_le_one (log_exp_one_add_ge_one hx)
  · exact hy

lemma Phi_le_Phi {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) : Phi x ≤ Phi y :=
  Phi_monoOn hx (le_trans hx hxy) hxy

/-- First derivative of `Φ` on `[0, ∞)`. -/
lemma hasDerivAt_Phi {u : ℝ} (hu : 0 ≤ u) :
    HasDerivAt Phi (Real.log (Real.exp 1 + u) + u / (Real.exp 1 + u)) u := by
  unfold Phi
  have hpos : Real.exp 1 + u ≠ 0 := ne_of_gt (exp_one_add_pos hu)
  have h1 : HasDerivAt (fun x : ℝ => x) 1 u := hasDerivAt_id u
  have h2 : HasDerivAt (fun x : ℝ => Real.log (Real.exp 1 + x)) ((Real.exp 1 + u)⁻¹ * 1) u := by
    have hadd : HasDerivAt (fun x : ℝ => Real.exp 1 + x) 1 u :=
      (hasDerivAt_const u (Real.exp 1)).add (hasDerivAt_id u) |>.congr_deriv (by ring)
    exact hadd.log hpos |>.congr_deriv (by field_simp [hpos])
  convert h1.mul h2 using 1
  field_simp [hpos]

lemma continuousOn_Phi : ContinuousOn Phi (Ici 0) := by
  unfold Phi
  apply ContinuousOn.mul continuousOn_id
  apply ContinuousOn.log
  · exact continuousOn_const.add continuousOn_id
  · intro u hu; exact ne_of_gt (exp_one_add_pos hu)

/-- A globally continuous extension of `Φ` agreeing with `Φ` on `[0, ∞)`. -/
noncomputable def PhiAbs (u : ℝ) : ℝ := |u| * Real.log (Real.exp 1 + |u|)

lemma PhiAbs_eq_Phi {u : ℝ} (hu : 0 ≤ u) : PhiAbs u = Phi u := by
  simp [PhiAbs, Phi, abs_of_nonneg hu]

lemma continuous_PhiAbs : Continuous PhiAbs := by
  unfold PhiAbs
  apply Continuous.mul continuous_abs
  apply Continuous.log (continuous_const.add continuous_abs)
  intro u; exact ne_of_gt (exp_one_add_pos (abs_nonneg u))

/-- `Φ` is convex on `[0, ∞)`. -/
lemma convexOn_Phi : ConvexOn ℝ (Ici 0) Phi := by
  have hderiv_eq : EqOn (deriv Phi)
      (fun u => Real.log (Real.exp 1 + u) + u / (Real.exp 1 + u)) (interior (Ici 0)) := by
    intro u hu
    rw [interior_Ici] at hu
    exact (hasDerivAt_Phi (le_of_lt hu)).deriv
  have hderiv2 : ∀ u ∈ interior (Ici (0 : ℝ)),
      HasDerivAt (fun x => Real.log (Real.exp 1 + x) + x / (Real.exp 1 + x))
        ((2 * Real.exp 1 + u) / (Real.exp 1 + u) ^ 2) u := by
    intro u hu
    rw [interior_Ici] at hu
    have hu' : 0 ≤ u := le_of_lt hu
    have hpos : Real.exp 1 + u ≠ 0 := ne_of_gt (exp_one_add_pos hu')
    have hadd : HasDerivAt (fun x : ℝ => Real.exp 1 + x) 1 u :=
      ((hasDerivAt_const u (Real.exp 1)).add (hasDerivAt_id u)).congr_deriv (by ring)
    have h1 : HasDerivAt (fun x : ℝ => Real.log (Real.exp 1 + x)) (1 / (Real.exp 1 + u)) u :=
      (hadd.log hpos).congr_deriv (by field_simp [hpos])
    have h2 : HasDerivAt (fun x : ℝ => x / (Real.exp 1 + x))
        (Real.exp 1 / (Real.exp 1 + u) ^ 2) u :=
      ((hasDerivAt_id u).div hadd hpos).congr_deriv (by field_simp [hpos] <;> simp [id] <;> ring)
    exact (h1.add h2).congr_deriv (by field_simp [hpos] <;> ring)
  refine convexOn_of_deriv2_nonneg (convex_Ici 0) continuousOn_Phi ?_ ?_ ?_
  · intro u hu
    rw [interior_Ici] at hu
    exact (hasDerivAt_Phi (le_of_lt hu)).differentiableAt.differentiableWithinAt
  · intro u hu
    have heq : deriv Phi =ᶠ[𝓝 u]
        (fun x => Real.log (Real.exp 1 + x) + x / (Real.exp 1 + x)) := by
      filter_upwards [isOpen_interior.mem_nhds hu] with x hx
      exact hderiv_eq hx
    exact ((hderiv2 u hu).congr_of_eventuallyEq heq).differentiableAt.differentiableWithinAt
  · intro u hu
    have heq : deriv Phi =ᶠ[𝓝 u]
        (fun x => Real.log (Real.exp 1 + x) + x / (Real.exp 1 + x)) := by
      filter_upwards [isOpen_interior.mem_nhds hu] with x hx
      exact hderiv_eq hx
    have h2 := ((hderiv2 u hu).congr_of_eventuallyEq heq).deriv
    rw [Function.iterate_succ_apply', Function.iterate_one, h2]
    rw [interior_Ici] at hu
    have hu_pos : 0 < u := hu
    exact div_nonneg (by have := Real.exp_pos 1; linarith) (sq_nonneg _)

/-- Key scaling inequality from Section 4: `Φ(z / B) ≤ Φ(z) / B` for `z ≥ 0` and `B ≥ 1`. -/
lemma Phi_div_le_div_Phi {z B : ℝ} (hz : 0 ≤ z) (hB : 1 ≤ B) :
    Phi (z / B) ≤ Phi z / B := by
  have hBpos : 0 < B := lt_of_lt_of_le zero_lt_one hB
  have h1 : 0 ≤ B⁻¹ := inv_nonneg.mpr (le_of_lt hBpos)
  have h2 : 0 ≤ 1 - B⁻¹ := by
    have : B⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hB
    linarith
  have hsum : B⁻¹ + (1 - B⁻¹) = 1 := by ring
  have hconv := convexOn_Phi.2 hz (le_refl (0 : ℝ)) h1 h2 hsum
  simp only [smul_eq_mul, mul_zero, add_zero, Phi_zero] at hconv
  have : B⁻¹ * z = z / B := by field_simp [ne_of_gt hBpos]
  rw [this] at hconv
  calc Phi (z / B) ≤ B⁻¹ * Phi z := hconv
    _ = Phi z / B := by field_simp [ne_of_gt hBpos]

/-- Midpoint convexity inequality for `Φ`. -/
lemma Phi_add_div_two_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Phi ((x + y) / 2) ≤ (Phi x + Phi y) / 2 := by
  have hconv := convexOn_Phi.2 hx hy (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hconv
  convert hconv using 1 <;> ring

/-- Simple elementary bound used in equation (6): `max 1 B ≤ 1 + B` for `B ≥ 0`. -/
lemma max_one_le_one_add {B : ℝ} (hB : 0 ≤ B) : max 1 B ≤ 1 + B := by
  exact max_le (by linarith) (by linarith)

/-- The Luxemburg norm associated with `Φ(u) = u * log(e + u)` and measure `μ`. -/
noncomputable def luxemburgNorm {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (g : α → ℝ) : ℝ :=
  sInf {a : ℝ | 0 < a ∧ ∫ x, Phi (|g x| / a) ∂μ ≤ 1}

lemma luxemburgNorm_nonneg {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (g : α → ℝ) : 0 ≤ luxemburgNorm μ g := by
  apply Real.sInf_nonneg
  intro a ha
  exact le_of_lt ha.1

lemma luxemburgNorm_le_of_modular_le_one {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {g : α → ℝ} {a : ℝ}
    (ha : 0 < a) (hmod : ∫ x, Phi (|g x| / a) ∂μ ≤ 1) :
    luxemburgNorm μ g ≤ a := by
  apply csInf_le
  · refine ⟨0, fun b hb => le_of_lt hb.1⟩
  · exact ⟨ha, hmod⟩

/-- Per-frame Luxemburg norm bound from Section 4:
if `∫ Φ(|g| / (2a)) dμ ≤ B` with `a > 0` and `B ≥ 0`, then `‖g‖_{Φ,μ} ≤ 2a * max 1 B`. -/
lemma luxemburgNorm_le_two_mul_max {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {g : α → ℝ} {a B : ℝ}
    (ha : 0 < a) (_hB : 0 ≤ B)
    (hg : AEStronglyMeasurable g μ)
    (hint : Integrable (fun x => Phi (|g x| / (2 * a))) μ)
    (hmod : ∫ x, Phi (|g x| / (2 * a)) ∂μ ≤ B) :
    luxemburgNorm μ g ≤ 2 * a * max 1 B := by
  by_cases hle : B ≤ 1
  · rw [max_eq_left hle, mul_one]
    exact luxemburgNorm_le_of_modular_le_one (by positivity) (le_trans hmod hle)
  · push_neg at hle
    rw [max_eq_right (le_of_lt hle)]
    have hBpos : 0 < B := lt_trans zero_lt_one hle
    apply luxemburgNorm_le_of_modular_le_one (by positivity)
    have hpt : ∀ x, Phi (|g x| / (2 * a * B)) ≤ Phi (|g x| / (2 * a)) / B := by
      intro x
      have heq : |g x| / (2 * a * B) = (|g x| / (2 * a)) / B := by
        field_simp [ne_of_gt ha, ne_of_gt hBpos]
      rw [heq]
      exact Phi_div_le_div_Phi (div_nonneg (abs_nonneg _) (by positivity)) (le_of_lt hle)
    have hint_lhs : Integrable (fun x => Phi (|g x| / (2 * a * B))) μ := by
      have hm_arg : AEStronglyMeasurable (fun x => |g x| / (2 * a * B)) μ := by
        simpa [div_eq_mul_inv] using hg.norm.mul_const (2 * a * B)⁻¹
      have hm : AEStronglyMeasurable (fun x => Phi (|g x| / (2 * a * B))) μ := by
        have hcomp := continuous_PhiAbs.comp_aestronglyMeasurable hm_arg
        refine hcomp.congr (Eventually.of_forall fun x => ?_)
        exact PhiAbs_eq_Phi (div_nonneg (abs_nonneg _) (by positivity))
      exact (hint.div_const B).mono hm (Eventually.of_forall fun x => by
        rw [Real.norm_of_nonneg (Phi_nonneg (div_nonneg (abs_nonneg _) (by positivity)))]
        have hpos_rhs : 0 ≤ Phi (|g x| / (2 * a)) / B :=
          div_nonneg (Phi_nonneg (div_nonneg (abs_nonneg _) (by positivity))) (le_of_lt hBpos)
        rw [Real.norm_of_nonneg hpos_rhs]
        exact hpt x)
    calc ∫ x, Phi (|g x| / (2 * a * B)) ∂μ
        ≤ ∫ x, Phi (|g x| / (2 * a)) / B ∂μ :=
          integral_mono hint_lhs (hint.div_const B) hpt
      _ = (∫ x, Phi (|g x| / (2 * a)) ∂μ) / B := integral_div B _
      _ ≤ B / B := div_le_div_of_nonneg_right hmod (le_of_lt hBpos)
      _ = 1 := div_self (ne_of_gt hBpos)

/-- Jensen's inequality for `Φ` on a probability measure. -/
lemma Phi_integral_le_integral_Phi {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsProbabilityMeasure μ] {f : α → ℝ}
    (hf_nonneg : ∀ x, 0 ≤ f x)
    (hf_int : Integrable f μ)
    (hΦf_int : Integrable (fun x => Phi (f x)) μ) :
    Phi (∫ x, f x ∂μ) ≤ ∫ x, Phi (f x) ∂μ :=
  convexOn_Phi.map_integral_le (continuousOn_Phi) isClosed_Ici
    (Eventually.of_forall hf_nonneg) hf_int hΦf_int

end R324

end

/-! ## R324.ActualOrliczNorm -/

@[expose] public section
namespace R324
open MeasureTheory Set Metric Filter
open scoped ENNReal NNReal Topology Classical
noncomputable section

def orliczModular {X:Type*}[MeasurableSpace X](μ:Measure X)(g:X→ℂ)(a:ℝ):ℝ≥0∞:=
  ∫⁻x,ENNReal.ofReal (Phi (‖g x‖/a)) ∂μ

def actualLuxNorm {X:Type*}[MeasurableSpace X](μ:Measure X)(g:X→ℂ):ℝ:=
  sInf {a:ℝ|0<a∧orliczModular μ g a≤1}

lemma actualLuxNorm_nonneg {X:Type*}[MeasurableSpace X](μ:Measure X)(g:X→ℂ):0≤ actualLuxNorm μ g:=by
  apply Real.sInf_nonneg
  intro a ha
  exact ha.1.le

lemma actualLuxNorm_le {X:Type*}[MeasurableSpace X]{μ:Measure X}{g:X→ℂ}{a:ℝ}
    (ha:0<a)(h:orliczModular μ g a≤1):actualLuxNorm μ g≤ a:=
  csInf_le ⟨0,fun b hb=>hb.1.le⟩ ⟨ha,h⟩

lemma orliczModular_anti {X:Type*}[MeasurableSpace X]{μ:Measure X}{g:X→ℂ}{a b:ℝ}
    (ha:0<a)(hab:a≤ b):orliczModular μ g b≤ orliczModular μ g a:=by
  unfold orliczModular
  apply lintegral_mono
  intro x
  exact ENNReal.ofReal_le_ofReal (Phi_le_Phi (div_nonneg (norm_nonneg _) (ha.le.trans hab))
    (div_le_div_of_nonneg_left (norm_nonneg _) ha hab))

lemma orliczModular_integrable {X:Type*}[MeasurableSpace X]{μ:Measure X}{g:X→ℂ}
    (hm:Measurable g){a:ℝ}(ha:0<a)(h:orliczModular μ g a<⊤):
    Integrable (fun x=>Phi (‖g x‖/a)) μ:=by
  have hm':Measurable (fun x=>Phi (‖g x‖/a)):=by
    have H:=continuous_PhiAbs.measurable.comp (hm.norm.div_const a)
    have he:(fun x=>PhiAbs (‖g x‖/a))=fun x=>Phi (‖g x‖/a):=funext fun x=>PhiAbs_eq_Phi (div_nonneg (norm_nonneg _) ha.le)
    rw [←he]
    exact H
  refine ⟨hm'.aestronglyMeasurable,?_⟩
  unfold HasFiniteIntegral orliczModular at *
  simpa only [←ofReal_norm,Real.norm_eq_abs,abs_of_nonneg (Phi_nonneg (div_nonneg (norm_nonneg _) ha.le))] using h

lemma orlicz_g_integrable {X:Type*}[MeasurableSpace X]{μ:Measure X}{g:X→ℂ}
    (hm:Measurable g){a:ℝ}(ha:0<a)(h:orliczModular μ g a<⊤):Integrable g μ:=by
  have hΦ:=orliczModular_integrable hm ha h
  apply (hΦ.const_mul a).mono' hm.aestronglyMeasurable
  apply Eventually.of_forall
  intro x
  calc
    ‖g x‖=a*(‖g x‖/a):=by field_simp
    _≤ a*Phi (‖g x‖/a):=mul_le_mul_of_nonneg_left (le_Phi (div_nonneg (norm_nonneg _) ha.le)) ha.le

lemma orliczModular_eq_of_integrable {X:Type*}[MeasurableSpace X]{μ:Measure X}{g:X→ℂ}{a:ℝ}
    (ha:0<a)(hI:Integrable (fun x=>Phi (‖g x‖/a)) μ):
    orliczModular μ g a=ENNReal.ofReal (∫x,Phi (‖g x‖/a) ∂μ):=
  (ofReal_integral_eq_lintegral_ofReal hI (Eventually.of_forall fun x=>Phi_nonneg (div_nonneg (norm_nonneg _) ha.le))).symm

lemma actualLuxNorm_bound_of_real_modular {X:Type*}[MeasurableSpace X]{μ:Measure X}
    {g:X→ℂ}{a B:ℝ}(ha:0<a)(hB:0≤ B)(hI:Integrable (fun x=>Phi (‖g x‖/a)) μ)
    (hMod:(∫x,Phi (‖g x‖/a) ∂μ)≤ B):
    actualLuxNorm μ g≤ a*max 1 B:=by
  by_cases h:B≤1
  · rw [max_eq_left h,mul_one]
    apply actualLuxNorm_le ha
    rw [orliczModular_eq_of_integrable ha hI]
    exact ENNReal.ofReal_le_one.mpr (hMod.trans h)
  · have hB':1<B:=lt_of_not_ge h
    have hP:0<a*B:=mul_pos ha (zero_lt_one.trans hB')
    rw [max_eq_right hB'.le]
    apply actualLuxNorm_le hP
    unfold orliczModular
    have hM:(∫⁻x,ENNReal.ofReal (Phi (‖g x‖/(a*B))) ∂μ)≤
        ∫⁻x,ENNReal.ofReal (Phi (‖g x‖/a)/B) ∂μ:=by
      apply lintegral_mono
      intro x
      change ENNReal.ofReal (Phi (‖g x‖/(a*B)))≤ ENNReal.ofReal (Phi (‖g x‖/a)/B)
      rw [←div_div]
      exact ENNReal.ofReal_le_ofReal (Phi_div_le_div_Phi (div_nonneg (norm_nonneg _) ha.le) hB'.le)
    refine hM.trans ?_
    rw [←ofReal_integral_eq_lintegral_ofReal (hI.div_const B) (Eventually.of_forall fun x=>div_nonneg
      (Phi_nonneg (div_nonneg (norm_nonneg _) ha.le)) hB),integral_div]
    exact ENNReal.ofReal_le_one.mpr ((div_le_one (zero_lt_one.trans hB')).mpr hMod)
end
end R324

end

/-! ## R324.ActualAngularModularBudget -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Complex Real Finset
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 1500000

lemma angularDyadicBand_disjoint (K:Circle→ℂ){m n:ℕ}(hmn:m≠n):
    Disjoint (angularDyadicBand K m) (angularDyadicBand K n):=by
  apply Set.disjoint_left.mpr
  intro z h1 h2
  rcases lt_or_gt_of_ne hmn with h|h
  · have hp:(2:ℝ)^(m+1)≤(2:ℝ)^n:=pow_le_pow_right₀ (by norm_num) (by omega)
    exact not_lt_of_ge (hp.trans h2.1) h1.2
  · have hp:(2:ℝ)^(n+1)≤(2:ℝ)^m:=pow_le_pow_right₀ (by norm_num) (by omega)
    exact not_lt_of_ge (hp.trans h1.1) h2.2

lemma angularBand_point_log_budget {u:ℝ}(hu:0≤ u){m:ℕ}(hLower:(2:ℝ)^m≤ u):
    (m+1:ℝ)*u≤(1+(Real.log 2)⁻¹)*Phi u:=by
  have hLog:0<Real.log (2:ℝ):=Real.log_pos (by norm_num)
  have hA:1≤ Real.log (Real.exp 1+u):=by
    calc
      1=Real.log (Real.exp 1):=(Real.log_exp 1).symm
      _≤_:=Real.log_le_log (Real.exp_pos _) (by linarith)
  have hB:(m:ℝ)*Real.log 2≤ Real.log (Real.exp 1+u):=by
    rw [←Real.log_pow]
    exact Real.log_le_log (by positivity) (by linarith [Real.exp_pos 1])
  have hC:(m:ℝ)≤(Real.log 2)⁻¹*Real.log (Real.exp 1+u):=by
    rw [inv_mul_eq_div]
    -- isolate the positive factor
    exact (le_div_iff₀ hLog).2 (by simpa [mul_comm] using hB)
  unfold Phi
  nlinarith only [mul_le_mul_of_nonneg_right (add_le_add hC hA) hu]

lemma angularDyadicCost_eq {K:Circle→ℂ}(hK:Integrable K circleProb)(hmK:Measurable K)(m:ℕ):
    angularDyadicCost K m=∫⁻z,(angularDyadicBand K m).indicator (fun z=>ENNReal.ofReal ‖K z‖) z ∂circleProb:=by
  unfold angularDyadicCost angularAtomMass
  rw [ofReal_integral_eq_lintegral_ofReal (hK.indicator (angularDyadicBand_measurable hmK m)).norm (Eventually.of_forall fun _=>norm_nonneg _)]
  apply lintegral_congr
  intro z
  by_cases hz:z∈angularDyadicBand K m
  · rw [Set.indicator_of_mem hz,Set.indicator_of_mem hz]
  · rw [Set.indicator_of_notMem hz,Set.indicator_of_notMem hz,norm_zero,ENNReal.ofReal_zero]

/-- Every finite set of true dyadic amplitudes charges the single
Luxemburg modular. No regularity/density assumptions on the bands. -/
theorem angularDyadic_modular_sum {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)(S:Finset ℕ):
    ∑m∈S,((m+1:ℕ):ℝ≥0∞)*angularDyadicCost K m≤
      ENNReal.ofReal (1+(Real.log 2)⁻¹)*orliczModular circleProb K 1:=by
  let F:ℕ→Circle→ℝ≥0∞:=fun m z=>((m+1:ℕ):ℝ≥0∞)*(angularDyadicBand K m).indicator (fun z=>ENNReal.ofReal ‖K z‖) z
  have hMeas:∀m,Measurable (F m):=fun m=>measurable_const.mul (hmK.norm.ennreal_ofReal.indicator (angularDyadicBand_measurable hmK m))
  have hEq:∀m,((m+1:ℕ):ℝ≥0∞)*angularDyadicCost K m=∫⁻z,F m z ∂circleProb:=by
    intro m
    rw [angularDyadicCost_eq hK hmK]
    exact (lintegral_const_mul _ (hmK.norm.ennreal_ofReal.indicator (angularDyadicBand_measurable hmK m))).symm
  simp_rw [hEq]
  rw [←lintegral_finsetSum S (fun m _=>hMeas m)]
  unfold orliczModular
  simp only [div_one]
  have hG:Measurable (fun z:Circle=>ENNReal.ofReal (Phi ‖K z‖)):=by
    have he:(fun z:Circle=>ENNReal.ofReal (PhiAbs ‖K z‖))=(fun z=>ENNReal.ofReal (Phi ‖K z‖)):=funext fun z=>congrArg ENNReal.ofReal (PhiAbs_eq_Phi (norm_nonneg _))
    rw [←he]
    exact (continuous_PhiAbs.measurable.comp hmK.norm).ennreal_ofReal
  rw [←lintegral_const_mul _ hG]
  apply lintegral_mono
  intro z
  change (∑m∈S,F m z)≤ ENNReal.ofReal (1+(Real.log 2)⁻¹)*ENNReal.ofReal (Phi ‖K z‖)
  by_cases h:∃m∈S,z∈angularDyadicBand K m
  · obtain ⟨m,hm,hz⟩:=h
    have hOnly:∀n∈S,n≠m→F n z=0:=by
      intro n hn hnm
      have hNot:z∉angularDyadicBand K n:=fun hz'=>(Set.disjoint_left.mp (angularDyadicBand_disjoint K hnm)) hz' hz
      simp [F,Set.indicator_of_notMem hNot]
    rw [Finset.sum_eq_single_of_mem m hm hOnly]
    change ((m+1:ℕ):ℝ≥0∞)*(angularDyadicBand K m).indicator (fun z=>ENNReal.ofReal ‖K z‖) z≤_
    rw [Set.indicator_of_mem hz,←ENNReal.ofReal_natCast,←ENNReal.ofReal_mul (by positivity),←ENNReal.ofReal_mul (by positivity)]
    push_cast
    exact ENNReal.ofReal_le_ofReal (angularBand_point_log_budget (norm_nonneg _) hz.1)
  · push_neg at h
    have hOnly:∀m∈S,F m z=0:=fun m hm=>by simp [F,Set.indicator_of_notMem (h m hm)]
    simp [Finset.sum_eq_zero hOnly]
end
end R324

end

/-! ## R324.ActualAngularPartialSum -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Complex Real Finset
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 1800000

def angularLowBand (K:Circle→ℂ):Set Circle:={z|‖K z‖<1}
def angularCutoff (K:Circle→ℂ)(N:ℕ):Set Circle:={z|‖K z‖<(2:ℝ)^N}
lemma angularLowBand_measurable {K:Circle→ℂ}(hmK:Measurable K):MeasurableSet (angularLowBand K):=
  measurableSet_lt hmK.norm measurable_const
lemma angularCutoff_measurable {K:Circle→ℂ}(hmK:Measurable K)(N:ℕ):MeasurableSet (angularCutoff K N):=
  measurableSet_lt hmK.norm measurable_const

lemma angularCutoff_split (K:Circle→ℂ)(N:ℕ):
    angularCutoff K (N+1)=angularCutoff K N∪angularDyadicBand K N:=by
  ext z
  change ‖K z‖<(2:ℝ)^(N+1) ↔ ‖K z‖<(2:ℝ)^N∨((2:ℝ)^N≤‖K z‖∧‖K z‖<(2:ℝ)^(N+1))
  have hP:(2:ℝ)^N≤(2:ℝ)^(N+1):=pow_le_pow_right₀ (by norm_num) (by omega)
  constructor
  · intro hz
    by_cases h:‖K z‖<(2:ℝ)^N
    · exact Or.inl h
    · exact Or.inr ⟨le_of_not_gt h,hz⟩
  · rintro (h|h)
    · exact h.trans_le hP
    · exact h.2
lemma angularCutoff_disjoint_next (K:Circle→ℂ)(N:ℕ):
    Disjoint (angularCutoff K N) (angularDyadicBand K N):=by
  apply Set.disjoint_left.mpr
  intro z h1 h2
  exact not_lt_of_ge h2.1 h1

lemma angularAtom_union {K:Circle→ℂ}{E F:Set Circle}(hK:Integrable K circleProb)(hmE:MeasurableSet E)(hmF:MeasurableSet F)
    (hd:Disjoint E F):
    angularAtom K (E∪F)=fun z=>angularAtom K E z+angularAtom K F z:=by
  have he:((E∪F).indicator K)=fun z=>E.indicator K z+F.indicator K z:=Set.indicator_union_of_disjoint hd K
  unfold angularAtom
  rw [he,integral_add (hK.indicator hmE) (hK.indicator hmF)]
  funext z
  change E.indicator K z+F.indicator K z-_=(E.indicator K z-_) +(F.indicator K z-_)
  ring

/-- The actual truncation into low and complete dyadic bands, with mean
subtraction exactly restored, not a formal decomposition assumption. -/
theorem angularAtom_cutoff_eq {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)(N:ℕ)(z:Circle):
    angularAtom K (angularCutoff K N) z=
      angularAtom K (angularLowBand K) z+∑m∈Finset.range N,angularAtom K (angularDyadicBand K m) z:=by
  induction N with
  | zero =>
    have he:angularCutoff K 0=angularLowBand K:=by ext z;simp [angularCutoff,angularLowBand]
    rw [he]
    simp
  | succ N ih =>
    rw [angularCutoff_split,angularAtom_union hK (angularCutoff_measurable hmK N)
      (angularDyadicBand_measurable hmK N) (angularCutoff_disjoint_next K N),Finset.sum_range_succ]
    change angularAtom K (angularCutoff K N) z+angularAtom K (angularDyadicBand K N) z=_
    rw [ih]
    ring

lemma angularCutoff_tail_norm_tendsto {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb):
    Tendsto (fun N:ℕ=>∫z,‖(angularCutoff K N)ᶜ.indicator K z‖ ∂circleProb) atTop (𝓝 0):=by
  have hDom:∀N,∀ᵐz∂circleProb,‖(angularCutoff K N)ᶜ.indicator K z‖≤‖K z‖:=fun N=>
    Eventually.of_forall fun z=>by by_cases hz:z∈(angularCutoff K N)ᶜ <;> simp [hz]
  have hM:∀N,AEStronglyMeasurable (fun z=>‖(angularCutoff K N)ᶜ.indicator K z‖) circleProb:=fun N=>
    ((hmK.indicator (angularCutoff_measurable hmK N).compl).norm).aestronglyMeasurable
  have hPt:∀ᵐz∂circleProb,Tendsto (fun N:ℕ=>‖(angularCutoff K N)ᶜ.indicator K z‖) atTop (𝓝 (0:ℝ)):=by
    apply Eventually.of_forall
    intro z
    apply tendsto_const_nhds.congr'
    have hE:∀ᶠN:ℕ in atTop,‖K z‖<(2:ℝ)^N:=
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num:1<(2:ℝ))).eventually (eventually_gt_atTop ‖K z‖)
    filter_upwards [hE] with N hN
    have hz:z∈angularCutoff K N:=hN
    simp [Set.indicator_of_notMem (show z∉(angularCutoff K N)ᶜ by simpa using hz)]
  have ht:Tendsto (fun N:ℕ=>∫z,‖(angularCutoff K N)ᶜ.indicator K z‖ ∂circleProb) atTop (𝓝 (∫z:Circle,(0:ℝ) ∂circleProb)):=by
    apply tendsto_integral_filter_of_dominated_convergence _ _ _ hK.norm
    · exact hPt
    · exact Eventually.of_forall hM
    · exact Eventually.of_forall (fun N=>(hDom N).mono fun z hz=>by simpa using hz)
  simpa using ht
end
end R324

end

/-! ## R324.ActualAngularSymbolLinearity -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Complex Real Finset
open scoped ENNReal NNReal Topology Classical ComplexConjugate FourierTransform BigOperators
noncomputable section
set_option maxHeartbeats 2000000

lemma angularAnnulusMultiplier_add {K L:Circle→ℂ}(hK:Integrable K circleProb)(hL:Integrable L circleProb)(s:ℝ)(w:ℂ):
    angularAnnulusMultiplier (fun z=>K z+L z) s w=angularAnnulusMultiplier K s w+angularAnnulusMultiplier L s w:=by
  unfold angularAnnulusMultiplier
  simp_rw [add_mul]
  exact integral_add (angularAnnulusMultiplier_integrable hK s w) (angularAnnulusMultiplier_integrable hL s w)
lemma angularAnnulusMultiplier_sub {K L:Circle→ℂ}(hK:Integrable K circleProb)(hL:Integrable L circleProb)(s:ℝ)(w:ℂ):
    angularAnnulusMultiplier (fun z=>K z-L z) s w=angularAnnulusMultiplier K s w-angularAnnulusMultiplier L s w:=by
  unfold angularAnnulusMultiplier
  simp_rw [sub_mul]
  exact integral_sub (angularAnnulusMultiplier_integrable hK s w) (angularAnnulusMultiplier_integrable hL s w)
lemma angularAnnulusMultiplier_bound (K:Circle→ℂ)(hK:Integrable K circleProb)(s:ℝ)(w:ℂ):
    ‖angularAnnulusMultiplier K s w‖≤∫z,‖K z‖ ∂circleProb:=by
  unfold angularAnnulusMultiplier
  refine (norm_integral_le_integral_norm _).trans (integral_mono (angularAnnulusMultiplier_integrable hK s w).norm hK.norm ?_)
  intro z
  change ‖K z*radialOscillation (s*((z:ℂ)*w).re)‖≤‖K z‖
  rw [norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (radialOscillation_uniform _)

lemma angularAnnulusMultiplier_sum_cutoff {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (N:ℕ)(s:ℝ)(w:ℂ):
    angularAnnulusMultiplier (angularAtom K (angularCutoff K N)) s w=
      angularAnnulusMultiplier (angularAtom K (angularLowBand K)) s w+
        ∑m∈Finset.range N,angularAnnulusMultiplier (angularAtom K (angularDyadicBand K m)) s w:=by
  induction N with
  | zero =>
    have he:angularCutoff K 0=angularLowBand K:=by ext z;simp [angularCutoff,angularLowBand]
    rw [he]
    simp
  | succ N ih =>
    rw [angularCutoff_split,angularAtom_union hK (angularCutoff_measurable hmK N)
      (angularDyadicBand_measurable hmK N) (angularCutoff_disjoint_next K N)]
    rw [angularAnnulusMultiplier_add (angularAtom_integrable hK (angularCutoff_measurable hmK N))
      (angularAtom_integrable hK (angularDyadicBand_measurable hmK N)),ih,Finset.sum_range_succ]
    ring
lemma actualAnnularSymbol_sum_cutoff {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (N:ℕ)(R:ℝ)(ξ:Plane):
    actualAnnularSymbol (angularAtom K (angularCutoff K N)) R ξ=
      actualAnnularSymbol (angularAtom K (angularLowBand K)) R ξ+
        ∑m∈Finset.range N,actualAnnularSymbol (angularAtom K (angularDyadicBand K m)) R ξ:=by
  by_cases hξ:ξ=0
  · subst ξ
    rw [annularSymbol_at_zero (angularAtom_measurable hmK (angularCutoff_measurable hmK N))
      (angularAtom_integrable hK (angularCutoff_measurable hmK N)) (angularAtom_zero hK (angularCutoff_measurable hmK N)),
      annularSymbol_at_zero (angularAtom_measurable hmK (angularLowBand_measurable hmK))
      (angularAtom_integrable hK (angularLowBand_measurable hmK)) (angularAtom_zero hK (angularLowBand_measurable hmK))]
    have hB:∀m:ℕ,actualAnnularSymbol (angularAtom K (angularDyadicBand K m)) R 0=0:=fun m=>
      annularSymbol_at_zero (angularAtom_measurable hmK (angularDyadicBand_measurable hmK m))
      (angularAtom_integrable hK (angularDyadicBand_measurable hmK m)) (angularAtom_zero hK (angularDyadicBand_measurable hmK m)) R
    simp [hB]
  · have hξp:0<‖ξ‖:=norm_pos_iff.mpr hξ
    rw [annularSymbol_angular_eq (angularAtom_measurable hmK (angularCutoff_measurable hmK N))
      (angularAtom_integrable hK (angularCutoff_measurable hmK N)) R ξ hξp,
      annularSymbol_angular_eq (angularAtom_measurable hmK (angularLowBand_measurable hmK))
      (angularAtom_integrable hK (angularLowBand_measurable hmK)) R ξ hξp]
    have hB:∀m:ℕ,actualAnnularSymbol (angularAtom K (angularDyadicBand K m)) R ξ=
      angularAnnulusMultiplier (angularAtom K (angularDyadicBand K m)) (2*π*R*‖ξ‖) (-conj (planeComplex ξ)/(‖ξ‖:ℂ)):=fun m=>
      annularSymbol_angular_eq (angularAtom_measurable hmK (angularDyadicBand_measurable hmK m))
      (angularAtom_integrable hK (angularDyadicBand_measurable hmK m)) R ξ hξp
    simp_rw [hB]
    exact angularAnnulusMultiplier_sum_cutoff hmK hK N _ _

lemma angularAtom_cutoff_error {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (hZero:∫z,K z ∂circleProb=0)(N:ℕ):
    (fun z=>K z-angularAtom K (angularCutoff K N) z)=angularAtom K (angularCutoff K N)ᶜ:=by
  let E:=angularCutoff K N
  have hE:MeasurableSet E:=angularCutoff_measurable hmK N
  have he:∀z,K z=E.indicator K z+Eᶜ.indicator K z:=by
    intro z
    by_cases hz:z∈E <;> simp [hz]
  have hM:(∫z,E.indicator K z ∂circleProb)+(∫z,Eᶜ.indicator K z ∂circleProb)=0:=by
    rw [←integral_add (hK.indicator hE) (hK.indicator hE.compl),←integral_congr_ae (Eventually.of_forall he)]
    exact hZero
  funext z
  change K z-(E.indicator K z-∫w,E.indicator K w ∂circleProb)=Eᶜ.indicator K z-∫w,Eᶜ.indicator K w ∂circleProb
  rw [he]
  linear_combination hM

theorem actualAnnularSymbol_cutoff_tendsto {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (hZero:∫z,K z ∂circleProb=0)(R:ℝ)(ξ:Plane):
    Tendsto (fun N:ℕ=>actualAnnularSymbol (angularAtom K (angularCutoff K N)) R ξ) atTop (𝓝 (actualAnnularSymbol K R ξ)):=by
  by_cases hξ:ξ=0
  · subst ξ
    rw [annularSymbol_at_zero hmK hK hZero]
    have hEq:∀N:ℕ,actualAnnularSymbol (angularAtom K (angularCutoff K N)) R 0=0:=fun N=>
      annularSymbol_at_zero (angularAtom_measurable hmK (angularCutoff_measurable hmK N))
      (angularAtom_integrable hK (angularCutoff_measurable hmK N)) (angularAtom_zero hK (angularCutoff_measurable hmK N)) R
    simp_rw [hEq]
    exact tendsto_const_nhds
  have hξp:0<‖ξ‖:=norm_pos_iff.mpr hξ
  let s:ℝ:=2*π*R*‖ξ‖
  let w:ℂ:=-conj (planeComplex ξ)/(‖ξ‖:ℂ)
  have hF:∀N:ℕ,‖actualAnnularSymbol (angularAtom K (angularCutoff K N)) R ξ-actualAnnularSymbol K R ξ‖≤
      2*(∫z,‖(angularCutoff K N)ᶜ.indicator K z‖ ∂circleProb):=by
    intro N
    have hE:=angularCutoff_measurable hmK N
    have hQ:=angularAtom_integrable hK hE
    rw [norm_sub_rev,annularSymbol_angular_eq hmK hK R ξ hξp,
      annularSymbol_angular_eq (angularAtom_measurable hmK hE) hQ R ξ hξp,
      ←angularAnnulusMultiplier_sub hK hQ,angularAtom_cutoff_error hmK hK hZero N]
    refine (angularAnnulusMultiplier_bound _ (angularAtom_integrable hK hE.compl) s w).trans ?_
    have hh:=angularAtom_L1 hK hE.compl
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hh
  have ht:Tendsto (fun N:ℕ=>2*(∫z,‖(angularCutoff K N)ᶜ.indicator K z‖ ∂circleProb)) atTop (𝓝 0):=by
    simpa using (tendsto_const_nhds (x:=2)).mul (angularCutoff_tail_norm_tendsto hmK hK)
  exact tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _=>norm_nonneg _) hF ht)
end
end R324

end

