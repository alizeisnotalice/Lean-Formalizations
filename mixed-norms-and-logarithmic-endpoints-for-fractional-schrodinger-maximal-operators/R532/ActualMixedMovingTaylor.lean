module
public import R532.ActualMixedPacketPhaseLower

@[expose] public section
namespace R532
open MeasureTheory Set Filter Metric
open scoped Classical ENNReal NNReal Topology Interval ContDiff FourierTransform SchwartzMap Convolution
noncomputable section
set_option maxHeartbeats 3000000

theorem actualMixed_powerTaylor {α w:ℝ}(hα:0<α)(hα1:α<1)(hw:|w|≤1/2):
    |(1+w)^α-1-α*w|≤2*w^2:=by
  let f:=fun z:ℝ=>(1+z)^α
  have hf1:ContDiffOn ℝ 3 (fun z:ℝ=>1+z) (Ioi (-1:ℝ)):=contDiffOn_const.add contDiffOn_id
  have hf:ContDiffOn ℝ 3 f (Ioi (-1:ℝ)):=
    hf1.rpow_const_of_ne (fun z hz=>by change -1<z at hz; exact ne_of_gt (by linarith))
  have hD(z:ℝ)(hz:z∈Ioo (-1:ℝ) 1):deriv f z=α*(1+z)^(α-1):=by
    have hz0:0<1+z:=by linarith [hz.1]
    have H:=((Real.hasDerivAt_rpow_const (p:=α) (Or.inl hz0.ne')).comp z
      ((hasDerivAt_const z (1:ℝ)).add (hasDerivAt_id z))).deriv
    simpa [f,Function.comp_def] using H
  have h0:deriv f 0=α:=by
    rw [hD 0 (by norm_num)]
    simp
  have hDD(z:ℝ)(hz:z∈Ioo (-1:ℝ) 1):iteratedDeriv 2 f z=α*(α-1)*(1+z)^(α-2):=by
    have he:(deriv f)=ᶠ[𝓝 z] (fun q:ℝ=>α*(1+q)^(α-1)):=by
      filter_upwards [Ioo_mem_nhds hz.1 hz.2] with y hy
      exact hD y hy
    rw [iteratedDeriv_succ,iteratedDeriv_one,he.deriv_eq]
    have hz0:0<1+z:=by linarith [hz.1]
    have H:=(((Real.hasDerivAt_rpow_const (p:=α-1) (Or.inl hz0.ne')).comp z
      ((hasDerivAt_const z (1:ℝ)).add (hasDerivAt_id z))).const_mul α).deriv
    convert H using 1 <;> simp <;> ring
  by_cases h:w=0
  · subst w;norm_num
  have hwL:-1/2≤w:=by linarith [(abs_le.mp hw).1]
  have hwR:w≤1/2:=(abs_le.mp hw).2
  have hSub:uIcc (0:ℝ) w⊆Ioi (-1):=by intro z hz;change -1<z;exact lt_of_lt_of_le (lt_min (by norm_num) (by linarith)) hz.1
  obtain ⟨z,hz,he⟩:=taylor_mean_remainder_lagrange_iteratedDeriv (n:=1) (Ne.symm h)
    ((hf.of_le (by norm_num)).mono hSub)
  have hzI:z∈Icc (-1/2:ℝ) (1/2):=by
    have H:=uIoo_subset_uIcc_self hz
    exact ⟨(le_min (by norm_num) hwL).trans H.1,H.2.trans (max_le (by norm_num) hwR)⟩
  have hz0:0<1+z:=by linarith [hzI.1]
  have hZ:z∈Ioo (-1:ℝ) 1:=⟨by linarith [hzI.1],by linarith [hzI.2]⟩
  have hDer:|iteratedDeriv 2 f z|≤4:=by
    rw [hDD z hZ,abs_mul,abs_mul,abs_of_pos hα,abs_of_neg (sub_neg.mpr hα1),abs_of_nonneg (Real.rpow_nonneg hz0.le _),neg_sub]
    have hPow:(1+z)^(α-2)≤(1/2:ℝ)^(-2:ℝ):=
      (Real.rpow_le_rpow_of_nonpos (by norm_num) (by linarith [hzI.1]) (by linarith)).trans
        (Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by linarith))
    rw [Real.rpow_neg (by norm_num : (0:ℝ)≤1/2),Real.rpow_two] at hPow
    norm_num at hPow
    have H:α*(1-α)≤1:=by nlinarith [sq_nonneg α]
    exact (mul_le_mul H hPow (Real.rpow_nonneg hz0.le _) (by norm_num)).trans_eq (by norm_num)
  have hTaylor:taylorWithinEval f 1 (uIcc (0:ℝ) w) 0 w=1+α*w:=by
    have H:iteratedDerivWithin 1 f (uIcc (0:ℝ) w) 0=iteratedDeriv 1 f 0:=
      iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc (Ne.symm h))
        ((hf.contDiffAt (isOpen_Ioi.mem_nhds (show (-1:ℝ)<0 by norm_num))).of_le (by norm_num)) left_mem_uIcc
    rw [show (1:ℕ)=0+1 by rfl,taylorWithinEval_succ,taylor_within_zero_eval,H,iteratedDeriv_one,h0]
    norm_num [f,smul_eq_mul]
    ring
  rw [hTaylor,sub_zero] at he
  change |f w-1-α*w|≤2*w^2
  rw [show f w-1-α*w=f w-(1+α*w) by ring,he,abs_div,abs_mul,abs_pow]
  norm_num
  have H:=mul_le_mul_of_nonneg_right hDer (sq_nonneg |w|)
  rw [sq_abs] at H
  linarith

/-- The exact packet moving at the derivative of the fractional phase.
The chosen width is 4 N^(α/2-1), with genuine second order error. -/
def actualMixedMovingWidth (α N:ℝ):ℝ:=4*N^(α/2-1)

def actualMixedMovingSpeed (α N:ℝ):ℝ:=α*N^(α-1)

theorem actualMixed_moving_width {α N:ℝ}(hα:0<α)(hN:2≤N):
    0<actualMixedMovingWidth α N∧2≤actualMixedMovingWidth α N*N:=by
  have hN0:0<N:=by linarith
  have hPos:=Real.rpow_pos_of_pos hN0 (α/2-1)
  unfold actualMixedMovingWidth
  refine ⟨by positivity,?_⟩
  have H:N^(α/2-1)*N=N^(α/2):=by rw [Real.rpow_sub hN0,Real.rpow_one,div_mul_cancel₀ _ hN0.ne']
  rw [mul_assoc,H]
  have H':1≤N^(α/2):=Real.one_le_rpow (by linarith) (by positivity)
  linarith

theorem actualMixed_moving_phase {α N t z:ℝ}(hα:0<α)(hα1:α<1)(hN:2≤N)(ht:t∈Icc (0:ℝ) 1)
    (hz:|z|≤1):
    let h:=actualMixedMovingWidth α N
    let x:= -t*actualMixedMovingSpeed α N
    |x*(N+z/h)+t*|N+z/h|^α-(x*N+t*N^α)|≤1:=by
  let h:=actualMixedMovingWidth α N
  let x:= -t*actualMixedMovingSpeed α N
  have hN0:0<N:=by linarith
  obtain ⟨hh,hWidth⟩:=actualMixed_moving_width hα hN
  change 0<h at hh
  change 2≤h*N at hWidth
  have hZ:z∈Icc (-1:ℝ) 1:=abs_le.mp hz
  have hξ:=actualMixedPacket_annular hN hh hWidth z hZ
  have hξ0:0<N+z/h:=(by positivity :0<N/2).trans_le hξ.1
  let w:=z/(h*N)
  have hw:|w|≤1/2:=by
    unfold w
    rw [abs_div,abs_of_pos (mul_pos hh hN0)]
    exact (div_le_iff₀ (mul_pos hh hN0)).2 (by nlinarith [hz,hWidth])
  have H:=actualMixed_powerTaylor hα hα1 hw
  have hEq:N+z/h=N*(1+w):=by dsimp[w];field_simp [hh.ne',hN0.ne'] <;> ring
  have hw0:0<1+w:=by linarith [(abs_le.mp hw).1]
  have hPow:N^(α-1)*N=N^α:=by rw [Real.rpow_sub hN0,Real.rpow_one,div_mul_cancel₀ _ hN0.ne']
  have he:x*(N+z/h)+t*|N+z/h|^α-(x*N+t*N^α)=
      t*N^α*((1+w)^α-1-α*w):=by
    rw [abs_of_pos hξ0,hEq,Real.mul_rpow hN0.le hw0.le]
    unfold x actualMixedMovingSpeed
    calc
      _ = -t*α*(N^(α-1)*N)*(1+w)+t*(N^α*(1+w)^α)-(-t*α*(N^(α-1)*N)+t*N^α):=by ring
      _ = _:=by rw [hPow];ring
  change |x*(N+z/h)+t*|N+z/h|^α-(x*N+t*N^α)|≤1
  rw [he,abs_mul,abs_of_nonneg (mul_nonneg ht.1 (Real.rpow_nonneg hN0.le _))]
  have hScale:h*N=4*N^(α/2):=by unfold h actualMixedMovingWidth;rw [mul_assoc,Real.rpow_sub hN0,Real.rpow_one,div_mul_cancel₀ _ hN0.ne']
  have hPow2:(h*N)^2=16*N^α:=by
    rw [hScale,mul_pow]
    have H:(N^(α/2))^2=N^α:=by
      rw [←Real.rpow_two,←Real.rpow_mul hN0.le]
      congr 1 <;> ring
    rw [H]
    norm_num
  have hW:w^2≤1/(h*N)^2:=by
    unfold w
    rw [div_pow]
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    rw [←sq_abs]
    exact (pow_le_pow_left₀ (abs_nonneg _) hz 2).trans_eq (by norm_num)
  calc
    _≤t*N^α*(2*w^2):=mul_le_mul_of_nonneg_left H (mul_nonneg ht.1 (Real.rpow_nonneg hN0.le _))
    _≤t*N^α*(2*(1/(h*N)^2)):=mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hW (by norm_num))
      (mul_nonneg ht.1 (Real.rpow_nonneg hN0.le _))
    _=t/8:=by rw [hPow2];field_simp [(Real.rpow_pos_of_pos hN0 α).ne'] <;> ring
    _≤1:=by linarith [ht.2]

end
end R532
