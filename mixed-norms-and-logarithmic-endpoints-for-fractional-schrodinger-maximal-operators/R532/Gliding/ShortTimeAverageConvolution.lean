module
public import R532.Gliding.ShortTimeAveragePhysical

@[expose] public section
namespace R532
open MeasureTheory Set Filter
open scoped Classical ENNReal Topology
noncomputable section
set_option maxHeartbeats 3000000

theorem shortAvgDiffKernel_time_average {α s b γ A:ℝ}(hα:0<α)(hα1:α<1)(hs:0<s)(hs1:s<1)
    (hb:1≤b)(hγ:1<b*γ)(hκ:actualKernelKappa α s=1/b)(hA:1≤A){x:ℝ}(hx:x≠0):
    shortAvgDiffKernel α s γ A x=
      ∫u,(shortTimeBump u:ℂ)*(shortUnitKernel α s γ (A^(-α)*u,x)-shortUnitKernel α s γ (0,x)):=by
  obtain ⟨E,hE,hPos,hB⟩:=shortTime_finite_common hα hα1 hs hs1 hb hγ hκ
  let T:=A^(-α)
  have hU:=shortUnitKernel_measurable hα hα1 hs γ
  let w:=fun u:ℝ=>(shortTimeBump u:ℂ)
  have hw:Integrable w:=Complex.ofRealCLM.integrable_comp shortTimeBump_integrable
  have hWM:Measurable w:=Complex.continuous_ofReal.measurable.comp shortTimeBump_smooth.continuous.measurable
  have H(u:ℝ):‖shortUnitKernel α s γ (T*u,x)‖≤E x:=by
    unfold shortUnitKernel
    split
    · next h=> exact (hB _ h.1 _ h.2).1
    · rw [norm_zero];exact hPos _
  have h1:Integrable (fun u=>w u*shortUnitKernel α s γ (T*u,x)):=hw.mul_bdd
    ((hU.comp (continuous_const.mul continuous_id |>.prodMk continuous_const).measurable).aestronglyMeasurable)
    (c:=E x) (ae_of_all _ H)
  have h0:Integrable (fun u=>w u*shortUnitKernel α s γ (0,x)):=hw.mul_const _
  have hZ:shortUnitKernel α s γ (0,x)=actualFractionalKernel α s γ 0 0 0 x:=by simp [shortUnitKernel,hx]
  unfold shortAvgDiffKernel
  rw [shortAvgKernel_time_average hα hα1 hs hs1 hb hγ hκ hA hx]
  simp_rw [mul_sub]
  rw [integral_sub h1 h0,integral_mul_const]
  have hw1:(∫u,w u)=1:=by unfold w;rw [integral_complex_ofReal,shortTimeBump_mass,Complex.ofReal_one]
  rw [hw1,one_mul,hZ]

theorem shortAvgDiffKernel_envelope {α s b γ A:ℝ}(hα:0<α)(hα1:α<1)(hs:0<s)(hs1:s<1)
    (hb:1≤b)(hγ:1<b*γ)(hκ:actualKernelKappa α s=1/b)(hA:1≤A)
    (E:ℝ→ℝ)(hPos:∀x,0≤E x)
    (hB:∀t:ℝ,|t| ≤A^(-α)→∀x:ℝ,x≠0→‖actualFractionalKernel α s γ 0 0 t x-actualFractionalKernel α s γ 0 0 0 x‖≤E x)
    {x:ℝ}(hx:x≠0):‖shortAvgDiffKernel α s γ A x‖≤E x:=by
  rw [shortAvgDiffKernel_time_average hα hα1 hs hs1 hb hγ hκ hA hx]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hT:0<A^(-α):=Real.rpow_pos_of_pos (zero_lt_one.trans_le hA) _
  have h1:A^(-α)≤1:=Real.rpow_le_one_of_one_le_of_nonpos hA (by linarith)
  let F:=fun u:ℝ=>(shortTimeBump u:ℂ)*(shortUnitKernel α s γ (A^(-α)*u,x)-shortUnitKernel α s γ (0,x))
  have hF:Measurable F:=by
    unfold F
    have hU:=shortUnitKernel_measurable hα hα1 hs γ
    exact (Complex.continuous_ofReal.measurable.comp shortTimeBump_smooth.continuous.measurable).mul
      ((hU.comp (continuous_const.mul continuous_id |>.prodMk continuous_const).measurable).sub measurable_const)
  have H(u:ℝ):‖F u‖≤E x*shortTimeBump u:=by
    by_cases h:u∈Icc (1/2:ℝ) 1
    · have ht:|A^(-α)*u| ≤A^(-α):=by
        rw [abs_mul,abs_of_pos hT,abs_of_nonneg (by linarith [h.1])]
        exact mul_le_of_le_one_right hT.le h.2
      unfold F shortUnitKernel
      simp only [if_pos (show |A^(-α)*u|≤1 ∧ x≠0 from ⟨ht.trans h1,hx⟩),if_pos (show |(0:ℝ)|≤1 ∧ x≠0 from ⟨by norm_num,hx⟩),norm_mul,Complex.norm_real,Real.norm_of_nonneg (shortTimeBump_nonneg u)]
      exact (mul_le_mul_of_nonneg_left (hB _ ht _ hx) (shortTimeBump_nonneg u)).trans_eq (mul_comm _ _)
    · unfold F
      rw [shortTimeBump_zero h,Complex.ofReal_zero,zero_mul,norm_zero,mul_zero]
  have hI:Integrable (fun u=>E x*shortTimeBump u):=shortTimeBump_integrable.const_mul _
  change (∫u,‖F u‖)≤_
  refine (integral_mono (hI.mono' hF.aestronglyMeasurable (ae_of_all _ H)).norm hI H).trans_eq ?_
  rw [integral_const_mul,shortTimeBump_mass,mul_one]

theorem shortAvgObserve_convolution {α s b γ A:ℝ}(hα:0<α)(hα1:α<1)(hs:0<s)(hs1:s<1)
    (hb:1≤b)(hγ:1<b*γ)(hκ:actualKernelKappa α s=1/b)(hA:1≤A)(f:GlideSchwartz)(x:ℝ):
    shortAvgObserve α A f x=∫y,shortAvgDiffKernel α s γ A (x-y)*shortWeightedInput s γ f y:=by
  obtain ⟨E,hE,hPos,hB⟩:=shortTime_finite_common hα hα1 hs hs1 hb hγ hκ
  let T:=A^(-α)
  have hT:0<T:=Real.rpow_pos_of_pos (zero_lt_one.trans_le hA) _
  have hT1:T≤1:=Real.rpow_le_one_of_one_le_of_nonpos hA (by linarith)
  let g:=shortWeightedInput s γ f
  let C:=SchwartzMap.seminorm ℝ 0 0 g
  let w:=fun u:ℝ=>(shortTimeBump u:ℂ)
  let F:ℝ×ℝ→ℂ:=fun p=>w p.1*((shortUnitKernel α s γ (T*p.1,x-p.2)-shortUnitKernel α s γ (0,x-p.2))*g p.2)
  have hm:Measurable F:=by
    unfold F
    have hU:=shortUnitKernel_measurable hα hα1 hs γ
    have h1:Measurable (fun p:ℝ×ℝ=>shortUnitKernel α s γ (T*p.1,x-p.2)):=hU.comp ((measurable_const.mul measurable_fst).prodMk (measurable_const.sub measurable_snd))
    have h0:Measurable (fun p:ℝ×ℝ=>shortUnitKernel α s γ (0,x-p.2)):=hU.comp (measurable_const.prodMk (measurable_const.sub measurable_snd))
    exact ((Complex.continuous_ofReal.measurable.comp shortTimeBump_smooth.continuous.measurable).comp measurable_fst).mul ((h1.sub h0).mul (g.continuous.measurable.comp measurable_snd))
  have hU(t z:ℝ):‖shortUnitKernel α s γ (t,z)‖≤E z:=by
    unfold shortUnitKernel
    split
    · next h=>exact (hB _ h.1 _ h.2).1
    · rw [norm_zero];exact hPos _
  have hBB:Integrable (fun p:ℝ×ℝ=>shortTimeBump p.1*(2*C*E (x-p.2))) (volume.prod volume):=
    shortTimeBump_integrable.mul_prod ((actualEndpoint_reflected_integrable hE x).const_mul (2*C))
  have hF:Integrable F (volume.prod volume):=hBB.mono' hm.aestronglyMeasurable (ae_of_all _ (fun p=>by
    unfold F w
    rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_of_nonneg (shortTimeBump_nonneg p.1)]
    have H:‖shortUnitKernel α s γ (T*p.1,x-p.2)-shortUnitKernel α s γ (0,x-p.2)‖≤2*E (x-p.2):=
      ((norm_sub_le _ _).trans (add_le_add (hU _ _) (hU _ _))).trans_eq (by ring)
    exact (mul_le_mul_of_nonneg_left (mul_le_mul H (SchwartzMap.norm_le_seminorm ℝ g p.2) (norm_nonneg _) (mul_nonneg (by norm_num) (hPos _))) (shortTimeBump_nonneg _)).trans_eq (by ring)))
  have H1(u:ℝ): (∫y,F (u,y))=w u*shortDifferenceObserve α (T*u) f x:=by
    by_cases h:u∈Icc (1/2:ℝ) 1
    · have ht:|T*u| ≤1:=by rw [abs_mul,abs_of_pos hT,abs_of_nonneg (by linarith [h.1])];exact (mul_le_of_le_one_right hT.le h.2).trans hT1
      rw [shortDifferenceObserve_convolution hα hα1 hs hs1 hb hγ hκ ht,←integral_const_mul]
      apply integral_congr_ae
      filter_upwards [(volume:Measure ℝ).ae_ne x] with y hy
      have H: x-y≠0:=sub_ne_zero.mpr hy.symm
      unfold F shortUnitKernel
      simp only [if_pos (show |T*u|≤1 ∧ x-y≠0 from ⟨ht,H⟩),if_pos (show |(0:ℝ)|≤1 ∧ x-y≠0 from ⟨by norm_num,H⟩),g]
    · have H:w u=0:=by unfold w;rw [shortTimeBump_zero h,Complex.ofReal_zero]
      simp only [F,H,zero_mul,integral_zero]
  have H2:∀ᵐ y∂volume,(∫u,F (u,y))=shortAvgDiffKernel α s γ A (x-y)*g y:=by
    filter_upwards [(volume:Measure ℝ).ae_ne x] with y hy
    rw [shortAvgDiffKernel_time_average hα hα1 hs hs1 hb hγ hκ hA (sub_ne_zero.mpr hy.symm),←integral_mul_const]
    apply integral_congr_ae
    exact ae_of_all _ (fun u=>by unfold F w;ring)
  unfold shortAvgObserve
  change (∫u,w u*shortDifferenceObserve α (T*u) f x)=_
  simp_rw [←H1]
  rw [integral_integral_swap hF]
  exact integral_congr_ae H2

end
end R532
