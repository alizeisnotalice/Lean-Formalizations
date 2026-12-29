module
public import R532.ActualFocusingRankSum

@[expose] public section
namespace R532
open Set MeasureTheory Filter Function Metric FourierTransform R532.CFJLZSelection
open scoped Classical ENNReal NNReal Topology FourierTransform InnerProductSpace ComplexConjugate ContDiff SchwartzMap BigOperators
noncomputable section
set_option maxHeartbeats 3000000

theorem actualRankPower_of_bounded (f:ℝ→ℂ)(hf:Measurable f){B:ℝ}(hB:0≤B)(hfb:∀x,‖f x‖≤B)
    {q:ℝ}(hq:0<q):
    (∫⁻x,‖f x‖ₑ^q)≤∑'j:ℤ,actualDyadicWeight (j+1)*ENNReal.ofReal ((actualRankValue volume f j)^q):=by
  let I:ℕ→Set ℝ:=fun n=>Icc (-(n:ℝ)) (n:ℝ)
  let F:ℕ→ℝ→ℂ:=fun n=>(I n).indicator f
  have hfV:=actualLorentz_vanishing_bounded volume f hB hfb
  have hFb(n:ℕ)(x:ℝ):‖F n x‖≤‖f x‖:=by
    unfold F;by_cases hx:x∈I n
    · rw [indicator_of_mem hx]
    · rw [indicator_of_notMem hx,norm_zero];exact norm_nonneg _
  have hFm(n:ℕ):Measurable (F n):=hf.indicator measurableSet_Icc
  have hMem(n:ℕ):MemLp (F n) (ENNReal.ofReal 2) volume:=by
    have hVol:volume (I n)<⊤:=by unfold I;rw [Real.volume_Icc];exact ENNReal.ofReal_lt_top
    letI:IsFiniteMeasure (volume.restrict (I n)):=⟨by rw [Measure.restrict_apply MeasurableSet.univ,univ_inter];exact hVol⟩
    exact (memLp_indicator_iff_restrict measurableSet_Icc.nullMeasurableSet).mpr
      (MemLp.of_bound hf.aestronglyMeasurable B (ae_of_all _ hfb))
  have hW(n:ℕ):(∫⁻x,‖F n x‖ₑ^q)≤∑'j:ℤ,actualDyadicWeight (j+1)*ENNReal.ofReal ((actualRankValue volume f j)^q):=by
    refine (actualRank_power (by norm_num:0<(2:ℝ)) hq (hMem n) (hFm n)).trans (ENNReal.tsum_le_tsum fun j=>?_ )
    have hV:=actualLorentz_vanishing_bounded volume (F n) hB (fun x=>(hFb n x).trans (hfb x))
    have H:=actualQuantile_mono_norm volume (F n) f (hFb n) hfV (show 0<(2:ℝ)^j by positivity)
    unfold actualRankValue
    exact mul_le_mul_right (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (actualQuantile_nonneg hV (by positivity)) H hq.le)) _
  have he(x:ℝ):atTop.liminf (fun n=>‖F n x‖ₑ^q)=‖f x‖ₑ^q:=by
    have hE:∀ᶠ n:ℕ in atTop,x∈I n:=by
      filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_ge_atTop |x|] with n hn
      exact ⟨(neg_le_neg hn).trans (neg_abs_le x),(le_abs_self x).trans hn⟩
    have HH: (fun n=>‖F n x‖ₑ^q)=ᶠ[atTop](fun _=>‖f x‖ₑ^q):=by
      filter_upwards [hE] with n hn;unfold F;rw [indicator_of_mem hn]
    exact (liminf_congr HH).trans (liminf_const _)
  have HH:=lintegral_liminf_le (μ:=volume) (u:=atTop) (fun n=>(hFm n).enorm.pow_const q)
  simp_rw [he] at HH
  exact HH.trans ((liminf_le_limsup (by isBoundedDefault) (by isBoundedDefault)).trans
    (limsup_le_of_le (by isBoundedDefault) (Eventually.of_forall hW)))

theorem actualFocusing_rank_strong {p q q₁:ℝ}(hp:1<p)(hpq:p≤q)(hq₁:1<q₁)(hqq:q₁<q):
    ∃K:ℝ≥0∞,K≠⊤∧∀(I:Finset ℕ)(F:ℕ→ℝ→ℂ), (∀j,Measurable (F j))→
      ∀b:ℕ→ℝ,(∀j,0≤b j)→
      (∀j x,‖F j x‖≤(2:ℝ)^((j:ℝ)/q)*b j)→
      (∀j(E:Set ℝ),MeasurableSet E→volume E≠⊤→(∫x in E,‖F j x‖)≤
        ((2:ℝ)^((j:ℝ)*(1/q-1/q₁))*b j)*(volume.real E)^(1-1/q₁))→
      (∫⁻x,‖∑j∈I,F j x‖ₑ^q)≤K*(∑j∈I,(ENNReal.ofReal (b j))^p)^(q/p):=by
  let w:=actualFocusingWeight q q₁
  let W:=∑'l:ℤ,w l
  have hW:W≠⊤:=actualFocusingWeight_finite (by linarith) hqq
  have hp0:0<p:=by linarith
  have hq0:0<q:=hp0.trans_le hpq
  refine ⟨2*W^q,ENNReal.mul_ne_top (by norm_num) (ENNReal.rpow_ne_top_of_nonneg hq0.le hW),?_⟩
  intro I F hf b hb hSup hMass
  let f:ℝ→ℂ:=fun x=>∑j∈I,F j x
  let B:=∑j∈I,(2:ℝ)^((j:ℝ)/q)*b j
  have hB:0≤B:=Finset.sum_nonneg fun j _=>mul_nonneg (by positivity) (hb j)
  have hfb(x:ℝ):‖f x‖≤B:=(norm_sum_le _ _).trans (Finset.sum_le_sum fun j _=>hSup j x)
  have hfm:Measurable f:=Finset.measurable_sum _ fun j _=>hf j
  have hv:=actualLorentz_vanishing_bounded volume f hB hfb
  let z:ℤ→ℝ≥0∞:=fun j=>if 0≤j∧j.toNat∈I then ENNReal.ofReal (b j.toNat) else 0
  let a:ℤ→ℝ≥0∞:=fun k=>ENNReal.ofReal ((2:ℝ)^(-(k:ℝ)/q)*actualQuantile volume f ((2:ℝ)^(-k)))
  have ha(k:ℤ):a k≤∑'j:ℤ,w (j-k)*z j:=actualFocusing_rank_atom hq₁ hqq I F hf b hb hSup hMass k
  have hZ:(∑'j,z j^p)=∑j∈I,(ENNReal.ofReal (b j))^p:=by
    let L:=I.image (fun j:ℕ=>(j:ℤ))
    have hzero:∀j∉L,z j^p=0:=by
      intro j hj
      unfold z
      rw [if_neg,ENNReal.zero_rpow_of_pos hp0]
      rintro ⟨h,hj'⟩
      apply hj
      exact Finset.mem_image.mpr ⟨j.toNat,hj',Int.toNat_of_nonneg h⟩
    rw [tsum_eq_sum hzero,show (∑j∈L,z j^p)=∑j∈I,(z (j:ℤ))^p by unfold L; rw [Finset.sum_image (fun x hx y hy he=>by exact_mod_cast he)]]
    apply Finset.sum_congr rfl
    intro j hj
    simp [z,hj]
  have hPow:(∑'k,a k^p)≤W^p*(∑j∈I,(ENNReal.ofReal (b j))^p):=by
    exact (ENNReal.tsum_le_tsum (fun k=>ENNReal.rpow_le_rpow (ha k) hp0.le)).trans
      ((actual_rankConvolution_power w z hp).trans_eq (by rw [hZ]))
  have hQ:(∑'k,a k^q)≤W^q*(∑j∈I,(ENNReal.ofReal (b j))^p)^(q/p):=by
    have hE:(∑'k,a k^q)≤(∑'k,a k^p)^(q/p):=by
      have H:=actual_rpow_tsum_le (fun k=>a k^q) (div_pos hp0 hq0) ((div_le_one hq0).2 hpq)
      have he(k:ℤ):(a k^q)^(p/q)=a k^p:=by rw [←ENNReal.rpow_mul,show q*(p/q)=p by field_simp [hq0.ne']]
      simp_rw [he] at H
      have H':=ENNReal.rpow_le_rpow H (div_nonneg hq0.le hp0.le)
      rw [←ENNReal.rpow_mul,show p/q*(q/p)=1 by field_simp [hp0.ne',hq0.ne'],ENNReal.rpow_one] at H'
      exact H'
    exact hE.trans ((ENNReal.rpow_le_rpow hPow (div_nonneg hq0.le hp0.le)).trans_eq (by
      rw [ENNReal.mul_rpow_of_nonneg _ _ (div_nonneg hq0.le hp0.le),←ENNReal.rpow_mul,show p*(q/p)=q by field_simp [hp0.ne']]))
  have hRel(j:ℤ):actualDyadicWeight (j+1)*ENNReal.ofReal ((actualRankValue volume f j)^q)=2*(a (-j))^q:=by
    unfold actualDyadicWeight actualRankValue a
    simp only [Int.cast_neg,neg_neg]
    rw [zpow_add₀ (by norm_num:(2:ℝ)≠0),zpow_one,ENNReal.ofReal_rpow_of_nonneg
      (mul_nonneg (by positivity) (actualQuantile_nonneg hv (by positivity))) hq0.le,
      Real.mul_rpow (by positivity) (actualQuantile_nonneg hv (by positivity)),
      ←Real.rpow_mul (by norm_num:0≤(2:ℝ)),show ((j:ℝ)/q)*q=j by field_simp [hq0.ne'],
      Real.rpow_intCast,ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (by positivity)]
    push_cast
    rw [show ENNReal.ofReal 2=(2:ℝ≥0∞) by norm_num]
    ac_rfl
  calc
    _≤∑'j:ℤ,actualDyadicWeight (j+1)*ENNReal.ofReal ((actualRankValue volume f j)^q):=actualRankPower_of_bounded f hfm hB hfb hq0
    _=2*(∑'j:ℤ,a j^q):=by
      simp_rw [hRel,ENNReal.tsum_mul_left]
      congr 1
      exact (Equiv.neg ℤ).tsum_eq (fun j=>a j^q)
    _≤_:= (mul_le_mul_right hQ 2).trans_eq (by rw [mul_assoc])

end
end R532
