module
public import R532.OtherEdge.Hormander

@[expose] public section
namespace R532.OtherEdge
open MeasureTheory Set Filter CFJLZ36 Metric
open scoped Classical ENNReal Topology
noncomputable section
set_option maxHeartbeats 4000000

theorem lpKernel_hormander {s:ℝ}(hs:0<s):
    ∃D>0,∀(I:Finset ℕ){w:ℝ},0<w→∀u:ℝ,|u|≤w→
      (∫⁻x in {x:ℝ|2*w≤|x|},∑j∈I,‖lpKernel s j (x+u)-lpKernel s j x‖ₑ)≤ENNReal.ofReal D:=by
  obtain ⟨C,hC,hB⟩:=lpKernel_bounds hs
  let A:=1+∫x,lpDecay x
  have hA:0<A:=by dsimp [A];linarith [integral_nonneg (μ:=volume) (f:=lpDecay) lpDecay_nonneg]
  have hAI:(∫x,lpDecay x)≤A:=by dsimp [A];linarith
  refine ⟨42*C*A,by positivity,?_⟩
  intro I w hw u hu
  let N:=fun j:ℕ=>(2:ℝ)^j
  have hN:∀j,0<N j:=fun _=>by dsimp [N];positivity
  let E:={x:ℝ|2*w≤|x|}
  let J:=I.filter (fun j=>N j*w≤1)
  let K:=I.filter (fun j=>¬N j*w≤1)
  have hM:∀j,Measurable (fun x=>‖lpKernel s j (x+u)-lpKernel s j x‖ₑ):=fun j=>((lpKernel_continuous hs j).measurable.comp (measurable_id.add_const _)|>.sub (lpKernel_continuous hs j).measurable).eNorm
  have hE:MeasurableSet E:=measurableSet_le measurable_const continuous_abs.measurable
  let D:=fun j:ℕ=>∫⁻x in E,‖lpKernel s j (x+u)-lpKernel s j x‖ₑ
  have hSmall (j:ℕ)(hj:j∈J):D j≤ENNReal.ofReal (C*A*(N j*w)):=by
    have hj':N j*w≤1:=(Finset.mem_filter.mp hj).2
    have hu':N j*|u|≤1:=(mul_le_mul_of_nonneg_left hu (hN j).le).trans hj'
    calc
      _≤∫⁻x,ENNReal.ofReal (C*(N j)^2*w*lpDecay (N j*x)):=by
        refine (lintegral_mono ?_).trans (lintegral_mono' Measure.restrict_le_self le_rfl)
        intro x
        dsimp only
        rw [←ofReal_norm]
        apply ENNReal.ofReal_le_ofReal
        have hx:= (hB j x).2 u hu'
        rw [lpDecay,show |N j*x|=N j*|x| by rw [abs_mul,abs_of_pos (hN j)],←div_eq_mul_inv]
        exact hx.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hu (by positivity)) (sq_nonneg _))
      _=ENNReal.ofReal (C*(N j)^2*w)* (ENNReal.ofReal ((N j)⁻¹)*ENNReal.ofReal (∫x,lpDecay x)):=by
        simp_rw [ENNReal.ofReal_mul (show 0≤C*(N j)^2*w by positivity)]
        have hm:Measurable (fun x=>ENNReal.ofReal (lpDecay (N j*x))):=lpDecay_measurable.ennreal_ofReal.comp (measurable_const.mul measurable_id)
        rw [lintegral_const_mul _ hm,lpDecay_scale (hN j)]
      _≤_:=by
        rw [←mul_assoc,←ENNReal.ofReal_mul (by positivity),←ENNReal.ofReal_mul (by positivity)]
        apply ENNReal.ofReal_le_ofReal
        have hEq:C*(N j)^2*w*(N j)⁻¹*(∫x,lpDecay x)=C*(N j*w)*(∫x,lpDecay x):=by field_simp <;> ring
        rw [hEq]
        nlinarith [mul_le_mul_of_nonneg_left hAI (show 0≤C*(N j*w) by positivity)]
  have hLarge (j:ℕ)(hj:j∈K):D j≤ENNReal.ofReal (20*C*A*(N j*w)⁻¹):=by
    calc
      _≤∫⁻x,ENNReal.ofReal ((20*C/(N j*w^2))*lpDecay (x/w)):=by
        refine (lintegral_mono_ae ?_).trans (lintegral_mono' Measure.restrict_le_self le_rfl)
        filter_upwards [ae_restrict_mem (μ:=volume) hE] with x hx
        rw [←ofReal_norm]
        exact ENNReal.ofReal_le_ofReal (lpKernel_far_pair hC (fun j x=>(hB j x).1) hw hx hu j)
      _=ENNReal.ofReal (20*C/(N j*w^2))*(ENNReal.ofReal w*ENNReal.ofReal (∫x,lpDecay x)):=by
        simp_rw [ENNReal.ofReal_mul (show 0≤20*C/(N j*w^2) by positivity),div_eq_inv_mul]
        have hm:Measurable (fun x=>ENNReal.ofReal (lpDecay (w⁻¹*x))):=lpDecay_measurable.ennreal_ofReal.comp (measurable_const.mul measurable_id)
        rw [lintegral_const_mul _ hm,lpDecay_scale (inv_pos.mpr hw),inv_inv]
      _≤_:=by
        rw [←mul_assoc,←ENNReal.ofReal_mul (by positivity),←ENNReal.ofReal_mul (by positivity)]
        apply ENNReal.ofReal_le_ofReal
        have hEq:20*C/(N j*w^2)*w*(∫x,lpDecay x)=20*C*(N j*w)⁻¹*(∫x,lpDecay x):=by field_simp <;> ring
        rw [hEq]
        nlinarith [mul_le_mul_of_nonneg_left hAI (show 0≤20*C*(N j*w)⁻¹ by positivity)]
  have hJS:(∑j∈J,N j*w)≤2:=by
    have H:=increasing_geometric_tail (u:=fun j=>N j*w) (fun j=>by positivity) (r:=1/2) (D:=1)
      (by norm_num) (by norm_num) (by norm_num) (fun i j hij=>by
        have he:j=i+(j-i):=by omega
        change (2:ℝ)^i*w≤(1/2:ℝ)^(j-i)*((2:ℝ)^j*w)
        rw [show (2:ℝ)^j=(2:ℝ)^i*(2:ℝ)^(j-i) by rw [←pow_add];congr 1 <;> omega,div_pow,one_pow]
        have hN':(2:ℝ)^(j-i)≠0:=by positivity
        field_simp
        <;> ring_nf
        <;> linarith) J (fun j hj=>(Finset.mem_filter.mp hj).2)
    norm_num at H
    exact H
  have hKS:(∑j∈K,(N j*w)⁻¹)≤2:=by
    have H:=decreasing_geometric_tail (u:=fun j=>(N j*w)⁻¹) (fun j=>by positivity) (r:=1/2) (D:=1)
      (by norm_num) (by norm_num) (by norm_num) K
      (fun i j hi hj hij=>by
        change ((2:ℝ)^j*w)⁻¹≤(1/2:ℝ)^(j-i)*((2:ℝ)^i*w)⁻¹
        rw [show (2:ℝ)^j=(2:ℝ)^i*(2:ℝ)^(j-i) by rw [←pow_add];congr 1 <;> omega,mul_inv,div_pow,one_pow]
        have hN':(2:ℝ)^(j-i)≠0:=by positivity
        field_simp
        <;> ring_nf
        <;> linarith)
      (fun j hj=>inv_le_one_of_one_le₀ (le_of_lt (lt_of_not_ge (Finset.mem_filter.mp hj).2)))
    norm_num at H
    simpa only [mul_inv,mul_comm] using H
  change (∫⁻x in E,∑j∈I,‖lpKernel s j (x+u)-lpKernel s j x‖ₑ)≤_
  rw [lintegral_finsetSum I (fun j _=>hM j)]
  change (∑j∈I,D j)≤_
  rw [←Finset.sum_filter_add_sum_filter_not I (fun j=>N j*w≤1)]
  change (∑j∈J,D j)+(∑j∈K,D j)≤_
  refine (add_le_add (Finset.sum_le_sum hSmall) (Finset.sum_le_sum hLarge)).trans ?_
  rw [←ENNReal.ofReal_sum_of_nonneg (fun _ _=>by positivity),←ENNReal.ofReal_sum_of_nonneg (fun _ _=>by positivity),←ENNReal.ofReal_add (Finset.sum_nonneg (fun _ _=>by positivity)) (Finset.sum_nonneg (fun _ _=>by positivity)),←Finset.mul_sum,←Finset.mul_sum]
  exact ENNReal.ofReal_le_ofReal (by nlinarith [mul_le_mul_of_nonneg_left hJS (show 0≤C*A by positivity),mul_le_mul_of_nonneg_left hKS (show 0≤20*C*A by positivity)])

end
end R532.OtherEdge
