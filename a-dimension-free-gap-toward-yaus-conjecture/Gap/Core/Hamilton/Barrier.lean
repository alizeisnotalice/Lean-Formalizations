module
public import Gap.Core.Hamilton.Minimum

/-! # Hamilton's sharp coefficient via a time-shifted scalar barrier -/

@[expose] public noncomputable section
open Set Filter
open scoped Topology
namespace YauGap.Heat.Hamilton
variable {n : ℕ} {t v r : ℝ}

theorem shifted_bound (hn : 0 < n) (hv : 0 < v) (ht : v ≤ t)
    (hr : r ∈ Icc (0:ℝ) 1) : -(n:ℝ)/2 ≤ (t-v)*H n t r := by
  let S := Icc v t ×ˢ Icc (0:ℝ) 1
  let F (z : ℝ × ℝ) := (z.1-v)*H n z.1 z.2
  have hc : ContinuousOn F S := by
    intro z hz
    exact ((continuousAt_fst.sub continuousAt_const).mul
      (cont_H hn (hv.trans_le hz.1.1) hz.2.1)).continuousWithinAt
  have htr : (t,r) ∈ S := ⟨right_mem_Icc.mpr ht,hr⟩
  obtain ⟨⟨u,x⟩,⟨hu,hx⟩,hm⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMinOn
    ⟨(t,r),htr⟩ hc
  refine le_trans ?_ (hm htr)
  change -(n:ℝ)/2 ≤ (u-v)*H n u x
  by_contra! hfail
  have hnr : 0 < (n:ℝ) := by exact_mod_cast hn
  have hneg : (u-v)*H n u x < 0 := by linarith
  have huv : v < u := hu.1.lt_of_ne fun he => by rw [he,sub_self,zero_mul] at hneg; exact hneg.false
  have hu' := hv.trans huv
  have hxneg : H n u x < 0 :=
    lt_of_not_ge fun h => hneg.not_ge (mul_nonneg (sub_nonneg.mpr hu.1) h)
  have hmin : IsMinOn (H n u) (Icc 0 1) x := by
    intro y hy
    exact le_of_mul_le_mul_left (hm (show (u,y) ∈ S from ⟨hu,hy⟩)) (sub_pos.mpr huv)
  have hd := minimum_evolution hn hu' hx hmin hxneg.le
  have hpos : 0 < H n u x + (u-v)*Ht n u x := by
    have hmul := mul_pos_of_neg_of_neg (by linarith : (n:ℝ)+2*(u-v)*H n u x < 0) hxneg
    apply pos_of_mul_pos_right _ hnr.le
    linarith [mul_le_mul_of_nonneg_left hd (sub_nonneg.mpr huv.le)]
  have hdF : HasDerivAt (fun w => (w-v)*H n w x) (H n u x + (u-v)*Ht n u x) u := by
    convert ((hasDerivAt_id' u).sub_const v).mul (dt_H hn hu' hx.1) using 1
    simp
  obtain ⟨w,hw,hw'⟩ := decrease_left huv hdF hpos
  exact hw'.not_ge (hm (show (w,x) ∈ S from ⟨⟨hw.1.le,hw.2.le.trans hu.2⟩,hx⟩))

theorem H_lower (hn : 0 < n) (ht : 0 < t) (hr : r ∈ Icc (0:ℝ) 1) :
    -(n:ℝ)/(2*t) ≤ H n t r := by
  have h : Tendsto (fun v : ℝ => (t-v)*H n t r) (𝓝[>] 0) (𝓝 ((t-0)*H n t r)) :=
    ((tendsto_const_nhds.sub (tendsto_id.mono_left nhdsWithin_le_nhds)).mul tendsto_const_nhds)
  have hf : -(n:ℝ)/2 ≤ (t-0)*H n t r := by
    apply ge_of_tendsto h
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ht)] with v hv hv'
    exact shifted_bound hn hv (mem_Iio.mp hv').le hr
  rw [← div_div, div_le_iff₀ ht,mul_comm]
  simpa using hf

theorem eigenvalue_bounds (hn : 0 < n) (ht : 0 < t) (hr : r ∈ Icc (0:ℝ) 1) :
    -(n:ℝ)/(2*t) ≤ H n t r ∧ -(n:ℝ)/(2*t) ≤ W n t r := by
  exact ⟨H_lower hn ht hr,W_lower hn ht
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (by positivity))
    (fun _ hz => H_lower hn ht hz) hr⟩

end YauGap.Heat.Hamilton
