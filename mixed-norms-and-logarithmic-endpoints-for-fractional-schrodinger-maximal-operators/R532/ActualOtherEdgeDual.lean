module
public import R532.ActualOtherEdgeForward
public import R532.ActualDiagonalFiniteStrong
@[expose] public section
namespace R532
open Set MeasureTheory Filter Function FourierTransform R532.CFJLZSelection
open scoped Classical ENNReal NNReal Topology BigOperators FourierTransform SchwartzMap ComplexConjugate
noncomputable section
set_option maxHeartbeats 3000000

def otherEdgeForwardSum (α v:ℝ)(J:Finset ℤ)(T:ℝ→ℝ)(f:ℤ→LinePacket)(x:ℝ):ℂ:=
  ∑j∈J,((2:ℝ)^(-(j:ℝ)*v):ℝ)•otherEdgeForward α (2^(j:ℝ)) T (f j) x

def otherEdgeInputMagnitude (J:Finset ℤ)(f:ℤ→LinePacket)(x:ℝ):ℝ:=
  Real.sqrt (∑j∈J,‖f j x‖^2)

theorem otherEdgeForwardSum_measurable (α v:ℝ)(J:Finset ℤ)(T:ℝ→ℝ)(hT:Measurable T)(f:ℤ→LinePacket):
    Measurable (otherEdgeForwardSum α v J T f):=by
  unfold otherEdgeForwardSum
  apply Finset.measurable_sum
  intro j hj
  exact (otherEdgeForward_measurable α _ T hT (f j)).const_smul ((2:ℝ)^(-(j:ℝ)*v))

theorem otherEdgeInputMagnitude_measurable (J:Finset ℤ)(f:ℤ→LinePacket):
    Measurable (otherEdgeInputMagnitude J f):=
  Real.continuous_sqrt.measurable.comp (Finset.measurable_sum _ fun j _=>(f j).continuous.norm.measurable.pow_const 2)

theorem otherEdgeForward_bound (α N:ℝ)(hN:0<N)(T:ℝ→ℝ)(f:LinePacket):
    ∃B≥0,∀x,‖otherEdgeForward α N T f x‖≤B:=by
  obtain ⟨B,hB,hBd⟩:=otherEdgeKernel_uniform α N hN
  refine ⟨B*(∫y,‖f y‖),mul_nonneg hB (integral_nonneg fun _=>norm_nonneg _),?_⟩
  intro x
  rw[otherEdgeForward_convolution α N hN T f x]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hI:Integrable (fun y=>otherEdgeKernel α N (T x) (x-y)*f y):=by
    apply f.integrable.bdd_mul (c:=B)
    · exact ((otherEdgeKernel_measurable α N).comp (measurable_const.prodMk (measurable_const.sub measurable_id))).aestronglyMeasurable
    · exact ae_of_all _ fun y=>hBd _ _
  calc
    _≤∫y,B*‖f y‖:=integral_mono_ae hI.norm (f.integrable.norm.const_mul B)
      (ae_of_all _ fun y=>by dsimp only;rw[norm_mul];exact mul_le_mul_of_nonneg_right (hBd _ _) (norm_nonneg _))
    _=_:=integral_const_mul _ _

theorem otherEdgeForwardSum_pair (α v:ℝ)(J:Finset ℤ)(T:ℝ→ℝ)(hT:Measurable T)(f:ℤ→LinePacket)(g:ℝ→ℂ)(hg:Measurable g)(hI:Integrable g):
    (∫x,conj (g x)*otherEdgeForwardSum α v J T f x)=
      ∫y,∑j∈J,((2:ℝ)^(-(j:ℝ)*v):ℝ)•(conj (otherEdgeAdj α (2^(j:ℝ)) T g y)*f j y):=by
  have hF(j:ℤ):Integrable (fun x=>conj (g x)*otherEdgeForward α ((2:ℝ)^(j:ℝ)) T (f j) x):=by
    obtain ⟨B,hB,hBd⟩:=otherEdgeForward_bound α ((2:ℝ)^(j:ℝ)) (by positivity) T (f j)
    apply ((hI.norm.const_mul B)).mono
    · exact ((Complex.continuous_conj.measurable.comp hg).mul (otherEdgeForward_measurable α _ T hT _)).aestronglyMeasurable
    · exact ae_of_all _ fun x=>by
        rw[norm_mul,Complex.norm_conj,Real.norm_of_nonneg (mul_nonneg hB (norm_nonneg _))]
        exact (mul_le_mul_of_nonneg_left (hBd x) (norm_nonneg _)).trans_eq (by ring)
  have hA(j:ℤ):Integrable (fun y=>conj (otherEdgeAdj α ((2:ℝ)^(j:ℝ)) T g y)*f j y):=by
    obtain ⟨B,hB,hBd⟩:=otherEdgeKernel_uniform α ((2:ℝ)^(j:ℝ)) (by positivity)
    have HB(y:ℝ):‖otherEdgeAdj α ((2:ℝ)^(j:ℝ)) T g y‖≤B*(∫x,‖g x‖):=by
      unfold otherEdgeAdj
      refine (norm_integral_le_integral_norm _).trans ?_
      calc
        _≤∫x,B*‖g x‖:=integral_mono_ae (otherEdgeAdj_integrand_integrable α _ (by positivity) T hT g hg hI y).norm
          (hI.norm.const_mul B) (ae_of_all _ fun x=>by dsimp only;rw[norm_mul];exact mul_le_mul_of_nonneg_right (hBd _ _) (norm_nonneg _))
        _=_:=integral_const_mul _ _
    apply (f j).integrable.bdd_mul (c:=B*(∫x,‖g x‖))
    · exact (Complex.continuous_conj.measurable.comp (otherEdgeAdj_measurable α _ (by positivity) T hT g hg hI)).aestronglyMeasurable
    · exact ae_of_all _ fun y=>by rw[Complex.norm_conj];exact HB y
  have hEq(x:ℝ):conj (g x)*otherEdgeForwardSum α v J T f x=
      ∑j∈J,((2:ℝ)^(-(j:ℝ)*v):ℝ)•(conj (g x)*otherEdgeForward α (2^(j:ℝ)) T (f j) x):=by
    unfold otherEdgeForwardSum
    rw[Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    simp_rw[Complex.real_smul]
    ring
  simp_rw[hEq]
  have hF'(j:ℤ):Integrable (fun x=>((2:ℝ)^(-(j:ℝ)*v):ℝ)•(conj (g x)*otherEdgeForward α (2^(j:ℝ)) T (f j) x)):=by simp_rw[Complex.real_smul];exact (hF j).const_mul _
  have hA'(j:ℤ):Integrable (fun y=>((2:ℝ)^(-(j:ℝ)*v):ℝ)•(conj (otherEdgeAdj α (2^(j:ℝ)) T g y)*f j y)):=by simp_rw[Complex.real_smul];exact (hA j).const_mul _
  rw[integral_finsetSum _ (fun j _=>hF' j),integral_finsetSum _ (fun j _=>hA' j)]
  apply Finset.sum_congr rfl
  intro j hj
  rw[integral_smul,integral_smul,otherEdgeForward_pair α _ (by positivity) T hT (f j) g hg hI]

theorem otherEdge_pair_square (α v:ℝ)(J:Finset ℤ)(T:ℝ→ℝ)(f:ℤ→LinePacket)(g:ℝ→ℂ)(y:ℝ):
    ‖∑j∈J,((2:ℝ)^(-(j:ℝ)*v):ℝ)•(conj (otherEdgeAdj α (2^(j:ℝ)) T g y)*f j y)‖≤
      otherEdgeAdjMagnitude α v J T g y*otherEdgeInputMagnitude J f y:=by
  refine (norm_sum_le _ _).trans ?_
  let a:=fun j:ℤ=>(2:ℝ)^(-(j:ℝ)*v)*‖otherEdgeAdj α (2^(j:ℝ)) T g y‖
  let b:=fun j:ℤ=>‖f j y‖
  have H:(∑j∈J,‖((2:ℝ)^(-(j:ℝ)*v):ℝ)•(conj (otherEdgeAdj α (2^(j:ℝ)) T g y)*f j y)‖)=∑j∈J,a j*b j:=by
    apply Finset.sum_congr rfl
    intro j hj
    rw[norm_smul,norm_mul,Complex.norm_conj,Real.norm_of_nonneg (by positivity)]
    unfold a b
    ring
  rw[H]
  unfold otherEdgeAdjMagnitude otherEdgeInputMagnitude
  apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  rw[mul_pow,Real.sq_sqrt (Finset.sum_nonneg fun _ _=>sq_nonneg _),Real.sq_sqrt (Finset.sum_nonneg fun _ _=>sq_nonneg _)]
  exact Finset.sum_mul_sq_le_sq_mul_sq J a b
end
end R532
