module
public import R532.ShortInteriorNorm
public import R532.ActualOscillationDecay

@[expose] public section
namespace R532
open MeasureTheory Set Filter FourierTransform
open scoped Classical ENNReal Topology FourierTransform SchwartzMap Interval ContDiff
noncomputable section
set_option maxHeartbeats 4000000

def shortInteriorKernel (m:ℝ→ℂ)(x:ℝ):ℂ:=∫η,Complex.exp ((2*Real.pi*η*x:ℝ)*Complex.I)*m η

theorem shortInteriorKernel_dilate (m:ℝ→ℂ){N:ℝ}(hN:0<N)(x:ℝ):
    shortInteriorKernel (fun η=>m (η/N)) x=(N:ℂ)*shortInteriorKernel m (N*x):=by
  unfold shortInteriorKernel
  let f:=fun η:ℝ=>Complex.exp ((2*Real.pi*η*(N*x):ℝ)*Complex.I)*m η
  have H:(fun η:ℝ=>Complex.exp ((2*Real.pi*η*x:ℝ)*Complex.I)*m (η/N))=fun η=>f (N⁻¹*η):=by
    funext η
    unfold f
    rw [show η/N=N⁻¹*η by ring]
    congr 2
    push_cast
    field_simp
  rw [H,Measure.integral_comp_inv_mul_left,abs_of_pos hN,Complex.real_smul]

theorem shortInteriorKernel_scalar (m:ℝ→ℂ)(a:ℂ)(x:ℝ):
    shortInteriorKernel (fun η=>a*m η) x=a*shortInteriorKernel m x:=by
  unfold shortInteriorKernel
  rw [←integral_const_mul]
  apply integral_congr_ae
  exact ae_of_all _ fun _=>by ring

theorem shortInteriorKernel_interval (m:ℝ→ℂ)
    (hs:Function.support m⊆Icc (-2:ℝ) 2)(x:ℝ):
    shortInteriorKernel m x=∫η in (-3:ℝ)..3,m η*actualPhaseExp (fun η:ℝ=>2*Real.pi*x*η) η:=by
  unfold shortInteriorKernel
  have hE:(fun η:ℝ=>Complex.exp ((2*Real.pi*η*x:ℝ)*Complex.I)*m η)=
      fun η=>m η*actualPhaseExp (fun η:ℝ=>2*Real.pi*x*η) η:=by
    funext η
    unfold actualPhaseExp
    have HH:((2*Real.pi*η*x:ℝ):ℂ)=((2*Real.pi*x*η:ℝ):ℂ):=by push_cast;ring
    rw [HH];ring
  rw [hE]
  symm
  apply intervalIntegral.integral_eq_integral_of_support_subset
  intro η hη
  have ht:η∈Icc (-2:ℝ) 2:=hs (fun hh=>hη (by simp [hh]))
  exact ⟨by linarith [ht.1],by linarith [ht.2]⟩

theorem shortInteriorKernel_compact_bound (m:ℝ→ℂ)(hm:ContDiff ℝ 2 m)
    (hs:Function.support m⊆Icc (-2:ℝ) 2){M:ℝ}(hM:0≤M)
    (hbound:∀η∈Icc (-3:ℝ) 3,‖m η‖≤M∧‖deriv m η‖≤M∧‖deriv (deriv m) η‖≤M)(x:ℝ):
    ‖shortInteriorKernel m x‖≤6*M*(if |x|≤1 then 1 else (|x|⁻¹)^2):=by
  rw [shortInteriorKernel_interval m hs x]
  have hBase:‖∫η in (-3:ℝ)..3,m η*actualPhaseExp (fun η:ℝ=>2*Real.pi*x*η) η‖≤6*M:=by
    have H:=intervalIntegral.norm_integral_le_of_norm_le_const (f:=fun η:ℝ=>m η*actualPhaseExp (fun η:ℝ=>2*Real.pi*x*η) η)
      (C:=M) (a:=(-3:ℝ)) (b:=3) (fun η hη=>by
        have hh:η∈Icc (-3:ℝ) 3:=Ioc_subset_Icc_self (by simpa only [uIoc_of_le (by norm_num:-(3:ℝ)≤3)] using hη)
        rw [norm_mul,actualPhaseExp_norm,mul_one]
        exact (hbound η hh).1)
    norm_num at H
    linarith
  by_cases hx:|x|≤1
  · rw [if_pos hx,mul_one]
    exact hBase
  · have hX:0 < |x| :=zero_lt_one.trans (lt_of_not_ge hx)
    have hInv:(|x|)⁻¹≤1:=(inv_le_one₀ hX).2 (le_of_lt (lt_of_not_ge hx))
    rw [if_neg hx]
    let p:=fun η:ℝ=>2*Real.pi*x*η
    let u:=fun _:ℝ=>2*Real.pi*x
    have hDeriv:ContDiff ℝ 1 (deriv m):=hm.deriv'
    have hzero:∀η:ℝ,η∉Icc (-2:ℝ) 2→m η=0:=fun η h=>by
      by_contra hη
      exact h (hs hη)
    have he0:m (-3)=0:=hzero _ (by norm_num)
    have he1:m 3=0:=hzero _ (by norm_num)
    have heD(y:ℝ)(hy:y∉Icc (-2:ℝ) 2):deriv m y=0:=by
      have hh:((Icc (-2:ℝ) 2)ᶜ)∈𝓝 y:=isClosed_Icc.isOpen_compl.mem_nhds hy
      have hE:m=ᶠ[𝓝 y] fun _:ℝ=>(0:ℂ):= Filter.Eventually.mono hh (fun η hη=>hzero η hη)
      rw [hE.deriv_eq,deriv_const]
    have H:=actualOscillation_nonstationary_decay (a := (-3:ℝ)) (b := 3) (delta := 2*Real.pi) (C := 0) (M := M) (H := |x| )
      (by norm_num) (by positivity) le_rfl hM hX p u (fun _=>0) (fun _=>0)
      (by unfold p;fun_prop) continuousOn_const continuousOn_const continuousOn_const
      (fun η _=> by unfold p u;simpa using (hasDerivAt_id η).const_mul (2*Real.pi*x))
      (fun η _=> hasDerivAt_const η (2*Real.pi*x))
      (fun η _=> hasDerivAt_const η (0:ℝ))
      (fun η _=>by unfold u;rw [abs_mul,abs_of_pos (by positivity:0<2*Real.pi)])
      (fun η _=>by simp)
      m (deriv m) (deriv (deriv m)) hm.continuous.continuousOn hDeriv.continuous.continuousOn
      (hDeriv.continuous_deriv (by norm_num)).continuousOn
      (fun η _=>(hm.differentiable (by norm_num) η).hasDerivAt)
      (fun η _=>(hDeriv.differentiable (by norm_num) η).hasDerivAt)
      he0 he1 (heD (-3) (by norm_num)) (heD 3 (by norm_num)) hbound
    refine H.trans ?_
    have hp:0<2*Real.pi:=by positivity
    have hP: (2*Real.pi)⁻¹≤1:=(inv_le_one₀ hp).2 (by linarith [Real.pi_gt_three])
    have hQ: (2*Real.pi)⁻¹^2≤1:=pow_le_one₀ (by positivity) hP
    rw [inv_pow]
    simp only [sub_neg_eq_add,zero_mul,mul_zero,zero_add,add_zero,zero_pow (by norm_num:2≠0)] 
    calc
      _≤(6*M*1)/|x|^2:=by
        gcongr
        · norm_num
        · simpa only [inv_pow] using hQ
      _=_:=by ring

end
end R532
