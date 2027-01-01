module
public import R604.ActualHilbertWeak
public import Mathlib.MeasureTheory.Measure.Continuity

@[expose] public section
namespace R604
open MeasureTheory Set Metric Filter
open scoped ENNReal SchwartzMap Topology
noncomputable section

theorem line_L1_Schwartz_approx (f:ℝ→ℂ) (hf:Integrable f) {ε:ℝ} (he:0<ε):
    ∃g:LinePacket, (∫x,‖f x-g x‖)<ε:=by
  let hF:=memLp_one_iff_integrable.mpr hf
  let F:Lp ℂ 1 (volume:Measure ℝ):=hF.toLp f
  have hDense:DenseRange (SchwartzMap.toLpCLM ℝ ℂ 1 (volume:Measure ℝ)):=
    SchwartzMap.denseRange_toLpCLM (p:=1) (by norm_num)
  obtain ⟨g,hg⟩:=hDense.exists_dist_lt F he
  refine ⟨g,?_⟩
  have hD:(∫⁻x,ENNReal.ofReal ‖f x-g x‖)=
      ENNReal.ofReal ‖F-g.toLp 1 volume‖:=by
    rw [L1.ofReal_norm_sub_eq_lintegral]
    apply lintegral_congr_ae
    filter_upwards [hF.coeFn_toLp,g.coeFn_toLp (p:=1) (μ:=volume) (by norm_num)] with x h1 h2
    change F x=f x at h1
    rw [h1,h2,ofReal_norm]
  have hI:Integrable (fun x=>f x-g x):=hf.sub g.integrable
  rw [←ofReal_integral_eq_lintegral_ofReal hI.norm (Filter.Eventually.of_forall (fun _=>norm_nonneg _))] at hD
  have hE:‖F-g.toLp 1 volume‖<ε:=by simpa only [dist_eq_norm,SchwartzMap.toLpCLM_apply] using hg
  apply (ENNReal.ofReal_lt_ofReal_iff he).mp
  rw [hD]
  exact (ENNReal.ofReal_lt_ofReal_iff he).mpr hE

theorem sharpHilbertAt_L1_diff (f g:ℝ→ℂ) (hf:Integrable f) (hg:Integrable g)
    {a:ℝ} (ha:0<a) (x:ℝ):
    ‖realHilbertAt a f x-realHilbertAt a g x‖≤(1/a)*(∫y,‖f y-g y‖):=by
  unfold realHilbertAt
  rw [←integral_sub (sharpHilbert_integrand ha hf x) (sharpHilbert_integrand ha hg x)]
  simp_rw [←mul_sub]
  refine (norm_integral_le_integral_norm _).trans ?_
  rw [←integral_const_mul]
  apply integral_mono_of_nonneg (Filter.Eventually.of_forall (fun _=>norm_nonneg _))
    ((hf.sub hg).norm.const_mul _)
  exact Filter.Eventually.of_forall fun y=>by
    change ‖sharpHilbertKernel a (x-y)*(f y-g y)‖≤(1/a)*‖f y-g y‖
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (sharpKernel_bounded ha _) (norm_nonneg _)

theorem realHilbertMax_weak_all (f:ℝ→ℂ) (hf:Integrable f) {t:ℝ} (ht:0<t):
    ENNReal.ofReal t*volume {x:ℝ|ENNReal.ofReal (4*t)<realHilbertMax f x}≤
      100000*(∫⁻x,ENNReal.ofReal ‖f x‖) := by
  let m:=∫x,‖f x‖
  have hm:0≤m:=integral_nonneg (fun _=>norm_nonneg _)
  by_cases hz:m=0
  · have hf0:f =ᵐ[volume] 0:=by
      have H:∫x,‖f x‖=0:=hz
      have H':(fun x=>‖f x‖)=ᵐ[volume] (0:ℝ→ℝ):=(integral_eq_zero_iff_of_nonneg (fun _=>norm_nonneg _) hf.norm).mp H
      filter_upwards [H'] with x hx
      exact norm_eq_zero.mp hx
    rw [realHilbertMax_ae_congr hf0]
    have hZ:∀x,realHilbertMax 0 x=0:=by
      intro x
      simp [realHilbertMax,realHilbertAt]
    simp [hZ]
  · have hmpos:0<m:=lt_of_le_of_ne hm (Ne.symm hz)
    let S:=fun n:ℕ=>{x:ℝ|∃a:ℝ,1/((n:ℝ)+1)<a ∧ ENNReal.ofReal (4*t)<ENNReal.ofReal ‖realHilbertAt a f x‖}
    have hMono:Monotone S:=by
      intro n k hnk x hx
      obtain ⟨a,ha,h⟩:=hx
      have hnk':(n:ℝ)≤k:=by exact_mod_cast hnk
      have hn:0<(n:ℝ)+1:=by positivity
      have hk:0<(k:ℝ)+1:=by positivity
      refine ⟨a,lt_of_le_of_lt ?_ ha,h⟩
      exact one_div_le_one_div_of_le hn (by linarith)
    have hSet:{x:ℝ|ENNReal.ofReal (4*t)<realHilbertMax f x}=⋃n:ℕ,S n:=by
      ext x
      unfold realHilbertMax
      simp only [mem_setOf_eq,lt_iSup_iff,mem_iUnion,S]
      constructor
      · rintro ⟨a,ha,h⟩
        obtain ⟨n,hn⟩:=exists_nat_gt (1/a)
        refine ⟨n,a,?_,h⟩
        have hin:0<(n:ℝ)+1:=by positivity
        apply (div_lt_iff₀ hin).mpr
        have hA:1<a*n:=by
          have H:1<a*(n:ℝ):=by simpa [mul_comm] using (div_lt_iff₀ ha).mp hn
          exact H
        nlinarith
      · rintro ⟨n,a,ha,h⟩
        exact ⟨a,lt_trans (by positivity) ha,h⟩
    rw [hSet,hMono.measure_iUnion,ENNReal.mul_iSup]
    refine iSup_le fun n=>?_
    let r:=1/((n:ℝ)+1)
    have hr:0<r:=by positivity
    obtain ⟨g,hg⟩:=line_L1_Schwartz_approx f hf (ε:=min m (r*t)) (lt_min hmpos (by positivity))
    have hSmall:(∫y,‖f y-g y‖)<r*t:=hg.trans_le (min_le_right _ _)
    have hSmall':(∫y,‖f y-g y‖)<m:=hg.trans_le (min_le_left _ _)
    have hL1:(∫⁻y,ENNReal.ofReal ‖g y‖)≤2*(∫⁻y,ENNReal.ofReal ‖f y‖):=by
      rw [←ofReal_integral_eq_lintegral_ofReal g.integrable.norm (Filter.Eventually.of_forall (fun _=>norm_nonneg _)),
        ←ofReal_integral_eq_lintegral_ofReal hf.norm (Filter.Eventually.of_forall (fun _=>norm_nonneg _)),
        show (2:ℝ≥0∞)=ENNReal.ofReal 2 by norm_num,←ENNReal.ofReal_mul (by norm_num)]
      apply ENNReal.ofReal_le_ofReal
      have H:∫y,‖g y‖≤(∫y,‖f y‖)+(∫y,‖f y-g y‖):=by
        have hI:Integrable (fun y=>‖f y-g y‖):=(hf.sub g.integrable).norm
        rw [←integral_add hf.norm hI]
        apply integral_mono g.integrable.norm (hf.norm.add (hf.sub g.integrable).norm)
        intro y
        change ‖g y‖≤‖f y‖+‖f y-g y‖
        calc ‖g y‖=‖f y+(g y-f y)‖:=by congr 1;abel
             _≤‖f y‖+‖g y-f y‖:=norm_add_le _ _
             _=_:=by rw [norm_sub_rev]
      change _≤2*m
      linarith
    have hSub:S n⊆{x:ℝ|ENNReal.ofReal (3*t)<realHilbertMax (g:ℝ→ℂ) x}:=by
      intro x hx
      obtain ⟨a,ha,hT⟩:=hx
      have ha':0<a:=hr.trans ha
      have hErr:=sharpHilbertAt_L1_diff f g hf g.integrable ha' x
      have hI:0≤∫y,‖f y-g y‖:=integral_nonneg (fun _=>norm_nonneg _)
      have hErr':‖realHilbertAt a f x-realHilbertAt a g x‖<t:=by
        apply hErr.trans_lt
        have h:=mul_lt_mul_of_pos_left hSmall (by positivity:0<1/a)
        apply h.trans_le
        rw [show 1/a*(r*t)=r*t/a by ring]
        apply (div_le_iff₀ ha').mpr
        calc (r*t) ≤a*t:=mul_le_mul_of_nonneg_right ha.le ht.le
             _=_:=by ring
      have hNorm:‖realHilbertAt a f x‖≤‖realHilbertAt a g x‖+
          ‖realHilbertAt a f x-realHilbertAt a g x‖:=by
        calc _=‖realHilbertAt a g x+(realHilbertAt a f x-realHilbertAt a g x)‖:=by congr 1;abel
             _≤_:=norm_add_le _ _
      have hT':4*t<‖realHilbertAt a f x‖:=(ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity:0≤4*t)).mp hT
      have hT'' :ENNReal.ofReal (3*t)<ENNReal.ofReal ‖realHilbertAt a g x‖:=
        (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity:0≤3*t)).mpr (by linarith)
      unfold realHilbertMax
      exact hT''.trans_le (le_iSup_of_le a (le_iSup_of_le ha' le_rfl))
    apply (mul_le_mul' le_rfl (measure_mono hSub)).trans
    exact (realHilbertMax_weak_continuous g.continuous g.integrable ht).trans
      ((mul_le_mul' le_rfl hL1).trans_eq (by rw [←mul_assoc];norm_num))

end
end R604
