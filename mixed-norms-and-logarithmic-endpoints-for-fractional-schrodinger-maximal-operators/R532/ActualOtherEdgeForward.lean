module
public import R532.ActualOtherEdgeAdjointRank
@[expose] public section
namespace R532
open Set MeasureTheory Filter Function FourierTransform R532.CFJLZSelection
open scoped Classical ENNReal NNReal Topology BigOperators FourierTransform SchwartzMap ComplexConjugate
noncomputable section
set_option maxHeartbeats 3000000

def otherEdgeForward (α N:ℝ)(T:ℝ→ℝ)(f:LinePacket)(x:ℝ):ℂ:=
  ∫η,otherEdgeWide (2*Real.pi*η/N)*Complex.exp ((2*Real.pi*η*x+T x*|2*Real.pi*η|^α:ℝ)*Complex.I)*(𝓕 f) η

theorem otherEdgeForward_measurable (α N:ℝ)(T:ℝ→ℝ)(hT:Measurable T)(f:LinePacket):
    Measurable (otherEdgeForward α N T f):=by
  let H:=fun z:ℝ×ℝ=>otherEdgeWide (2*Real.pi*z.2/N)*Complex.exp ((2*Real.pi*z.2*z.1+T z.1*|2*Real.pi*z.2|^α:ℝ)*Complex.I)*(𝓕 f) z.2
  have hχ:Measurable (fun z:ℝ×ℝ=>otherEdgeWide (2*Real.pi*z.2/N)):=(otherEdgeWide_smooth.continuous.measurable.comp ((measurable_const.mul measurable_snd).div_const _))
  have hE:Measurable (fun z:ℝ×ℝ=>Complex.exp ((2*Real.pi*z.2*z.1+T z.1*|2*Real.pi*z.2|^α:ℝ)*Complex.I)):=by fun_prop
  have hH:Measurable H:=(hχ.mul hE).mul ((𝓕 f).continuous.measurable.comp measurable_snd)
  exact hH.stronglyMeasurable.integral_prod_right.measurable

theorem otherEdgeForward_convolution (α N:ℝ)(hN:0<N)(T:ℝ→ℝ)(f:LinePacket)(x:ℝ):
    otherEdgeForward α N T f x=∫y,otherEdgeKernel α N (T x) (x-y)*f y:=by
  let χ:=fun η:ℝ=>otherEdgeWide (2*Real.pi*η/N)
  let H:=fun η y:ℝ=>χ η*Complex.exp ((2*Real.pi*η*(x-y)+T x*|2*Real.pi*η|^α:ℝ)*Complex.I)*f y
  have hχ:Continuous χ:=otherEdgeWide_smooth.continuous.comp ((continuous_const.mul continuous_id).div_const _)
  have hχS:HasCompactSupport χ:=otherEdgeWide_scaled_compact hN
  have hχI:Integrable χ:=hχ.integrable_of_hasCompactSupport hχS
  have hH:Integrable (fun z:ℝ×ℝ=>H z.1 z.2) ((volume:Measure ℝ).prod volume):=by
    apply (hχI.mul_prod f.integrable).mono
    · have hE:Measurable (fun z:ℝ×ℝ=>Complex.exp ((2*Real.pi*z.1*(x-z.2)+T x*|2*Real.pi*z.1|^α:ℝ)*Complex.I)):=by fun_prop
      exact (((hχ.measurable.comp measurable_fst).mul hE).mul (f.continuous.measurable.comp measurable_snd)).aestronglyMeasurable
    · exact ae_of_all _ fun z=>by dsimp[H];rw[norm_mul,norm_mul,Complex.norm_exp_ofReal_mul_I,mul_one,norm_mul]
  calc
    _=∫η,∫y,H η y:=by
      unfold otherEdgeForward
      simp_rw[←SchwartzMap.fourier_coe,Real.fourier_real_eq_integral_exp_smul]
      apply integral_congr_ae
      exact ae_of_all _ fun η=>by
        dsimp only
        simp_rw[smul_eq_mul]
        rw[←integral_const_mul]
        apply integral_congr_ae
        exact ae_of_all _ fun y=>by
          dsimp[H,χ]
          rw[show ((2*Real.pi*η*(x-y)+T x*|2*Real.pi*η|^α:ℝ):ℂ)*Complex.I=
            ((2*Real.pi*η*x+T x*|2*Real.pi*η|^α:ℝ):ℂ)*Complex.I+((-2*Real.pi*y*η:ℝ):ℂ)*Complex.I by push_cast;ring,
            Complex.exp_add]
          ring
    _=∫y,∫η,H η y:=integral_integral_swap hH
    _=_:=by
      apply integral_congr_ae
      exact ae_of_all _ fun y=>by
        dsimp only
        rw[otherEdgeKernel_fourier _ _ _ _ hN,←integral_mul_const]

theorem otherEdgeKernel_conj (α N t x:ℝ)(hN:0<N):
    conj (otherEdgeKernel α N t x)=otherEdgeKernel α N (-t) (-x):=by
  rw[otherEdgeKernel_fourier _ _ _ _ hN,otherEdgeKernel_fourier _ _ _ _ hN,←integral_conj]
  apply integral_congr_ae
  exact ae_of_all _ fun η=>by
    dsimp only
    rw[map_mul,otherEdgeWide_real,←Complex.exp_conj,map_mul,Complex.conj_I,Complex.conj_ofReal]
    congr 2
    push_cast
    ring

theorem otherEdgeForward_pair (α N:ℝ)(hN:0<N)(T:ℝ→ℝ)(hT:Measurable T)(f:LinePacket)(g:ℝ→ℂ)(hg:Measurable g)(hI:Integrable g):
    (∫x,conj (g x)*otherEdgeForward α N T f x)=∫y,conj (otherEdgeAdj α N T g y)*f y:=by
  obtain ⟨B,hB,hBd⟩:=otherEdgeKernel_uniform α N hN
  let H:=fun x y=>conj (g x)*otherEdgeKernel α N (T x) (x-y)*f y
  have hH:Integrable (fun z:ℝ×ℝ=>H z.1 z.2) ((volume:Measure ℝ).prod volume):=by
    apply ((hI.norm.mul_prod f.integrable.norm).const_mul B).mono'
    · have hKm:Measurable (fun z:ℝ×ℝ=>otherEdgeKernel α N (T z.1) (z.1-z.2)):=
        (otherEdgeKernel_measurable α N).comp ((hT.comp measurable_fst).prodMk (measurable_fst.sub measurable_snd))
      exact (((Complex.continuous_conj.measurable.comp (hg.comp measurable_fst)).mul hKm).mul (f.continuous.measurable.comp measurable_snd)).aestronglyMeasurable
    · exact ae_of_all _ fun z=>by
        dsimp[H]
        rw[norm_mul,norm_mul,Complex.norm_conj]
        exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hBd _ _) (norm_nonneg _)) (norm_nonneg _)).trans_eq (by ring)
  calc
    _=∫x,∫y,H x y:=by
      apply integral_congr_ae
      exact ae_of_all _ fun x=>by
        dsimp only
        rw[otherEdgeForward_convolution α N hN T f x,←integral_const_mul]
        apply integral_congr_ae
        exact ae_of_all _ fun y=>by dsimp[H];ring
    _=∫y,∫x,H x y:=integral_integral_swap hH
    _=_:=by
      apply integral_congr_ae
      exact ae_of_all _ fun y=>by
        dsimp only
        unfold otherEdgeAdj
        rw[←integral_conj,←integral_mul_const]
        apply integral_congr_ae
        exact ae_of_all _ fun x=>by
          dsimp[H]
          rw[map_mul,otherEdgeKernel_conj _ _ _ _ hN,neg_neg,show -(y-x)=x-y by ring]
          ring
end
end R532
