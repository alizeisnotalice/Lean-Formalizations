module
public import R532.Gliding.CubicFocusGeometry

@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset
open scoped Classical ENNReal Topology BigOperators ComplexConjugate
noncomputable section

theorem cubicFocused_sum {α a γ κ B:ℝ}(hα:0<α)(hα₁:α<1)(ha:0<a)(hB:1≤B):
    ∀ᶠ N:ℝ in atTop,∀{ι:Type*}(I:Finset ι)(X σ:ι→ℝ),
      let lam:=cubicPacketLambda α a N
      let h:=cubicPacketH α a N
      let r:=cubicPacketR α a N
      let v:=cubicPacketV α N
      let Y:=fun i=>X i+v*σ i
      let F:=fun i=>cubicRawPositiveObserve α (α/6) γ κ N lam h (cubicChosenBump α) (X i) (σ i)
      (∀j∈I,a≤σ j∧σ j≤2*a)→(∀j∈I, |Y j| ≤B)→
      (∀j ∈ I, ∀k ∈ I, j ≠ k → r ≤ |Y j-Y k|)→
      (∀j ∈ I, ∀k ∈ I, j ≠ k → σ j = σ k ∨ 19*a*v ≤ |Y j-Y k|)→
      ∀i∈I,∀x:ℝ, |x| ≤B→ |x-X i| ≤r/2→
      ∃t, |t-σ i| ≤cubicDelayConstant α*a/lam∧3/4≤(∑j∈I,(F j t x+conj (F j (-t) x))).re:=by
  obtain ⟨hδ,hδ₁,_⟩:=cubicChosenBump_bounds hα
  obtain ⟨C₁,hC₁,hFirst⟩:=cubicRaw_first (γ:=γ) (κ:=κ) hα hα₁ ha hδ hδ₁
  obtain ⟨C₂,hC₂,hNeg⟩:=cubicRaw_negative_wide (γ:=γ) (κ:=κ) hα hα₁ ha hδ hδ₁
  have hSmall₁:Tendsto (fun N:ℝ=>18*C₁*(Real.log N/cubicPacketLambda α a N)) atTop (𝓝 0):=by
    simpa only [mul_zero] using (cubicLogLambda_linear_small hα ha).const_mul (18*C₁)
  have hSmall₂:Tendsto (fun N:ℝ=>6*C₂*(Real.log N/Real.sqrt (cubicPacketLambda α a N))) atTop (𝓝 0):=by
    simpa only [mul_zero] using (cubicLogLambda_small hα ha).const_mul (6*C₂)
  have hV:∀ᶠ N:ℝ in atTop,cubicPacketV α N≤1/(3*a):=(cubicPacketV_zero hα₁).eventually (eventually_le_nhds (by positivity))
  filter_upwards [hFirst,hNeg,cubicFocused_packet (γ:=γ) (κ:=κ) hα hα₁ ha,
    cubicFocus_geometry hα hα₁ ha,cubicSeparated_harmonic_scale hα ha hB,hV,
    (cubicPacketLambda_tends hα ha).eventually_ge_atTop (max 1 (2*cubicDelayConstant α)),
    eventually_gt_atTop (0:ℝ),hSmall₁.eventually (eventually_le_nhds (show (0:ℝ)<1/16 by norm_num)),
    hSmall₂.eventually (eventually_le_nhds (show (0:ℝ)<1/16 by norm_num))] with N hFirst hNeg hFocus hG hHar hV hlam hN hSmall₁ hSmall₂
  intro ι I X σ
  dsimp only
  let lam:=cubicPacketLambda α a N
  let h:=cubicPacketH α a N
  let r:=cubicPacketR α a N
  let v:=cubicPacketV α N
  let Y:=fun i=>X i+v*σ i
  let F:=fun i=>cubicRawPositiveObserve α (α/6) γ κ N lam h (cubicChosenBump α) (X i) (σ i)
  intro hσ hY hSep hCross i hi x hx hx'
  classical
  obtain ⟨t,hT,hb,hc,hMain⟩:=hFocus (X i) (σ i) x hx'
  have hl:0<lam:=cubicPacketLambda_pos ha hN
  obtain ⟨_,hh,hr,hv,_,_,_,_,_,_⟩:=cubicPacketScales hα ha hN
  have hDel:cubicDelayConstant α*a/lam≤a/2:=by
    apply (div_le_iff₀ hl).mpr
    nlinarith only [mul_le_mul_of_nonneg_right ((le_max_right _ _).trans hlam) ha.le]
  have ht:a/2≤t∧t≤3*a:=by
    have H:=abs_le.mp (hT.trans hDel)
    exact ⟨by linarith only [H.1,(hσ i hi).1],by linarith only [H.2,(hσ i hi).2,ha]⟩
  have hvT:|v*t| ≤1:=by
    rw [abs_mul,abs_of_pos hv,abs_of_nonneg (by linarith only [ht.1,ha])]
    calc
      _≤(1/(3*a))*(3*a):=mul_le_mul hV ht.2 (by linarith only [ht.1,ha]) (by positivity)
      _=_:=by field_simp
  have hPlus:|x+v*t| ≤B+1:=(abs_add_le _ _).trans (add_le_add hx hvT)
  have hMinus:|x-v*t| ≤B+1:=(abs_sub _ _).trans (add_le_add hx hvT)
  have hRest:∀j∈I.erase i,‖F j t x‖≤(3*C₁/lam)*(1+|x+v*t-Y j| /r)⁻¹:=by
    intro j hj
    have hjI:=mem_of_mem_erase hj
    have hji:=ne_of_mem_erase hj
    have H:=hG (X i) (σ i) t x (X j) (σ j) (hσ i hi).1 (hσ i hi).2 (hσ j hjI).1 (hσ j hjI).2 hT hb hc
      (hSep i hi j hjI hji.symm) (hCross i hi j hjI hji.symm)
    try dsimp only at H
    let b:=cubicLinear α N h (X j) (σ j) t x
    have H₁:=hFirst (X j) (σ j) t x H.2.2.2.2.1 H.2.2.2.2.2
    have hDist:r/2≤ |x+v*t-Y j|:=H.2.2.2.1
    have hRatio:|b|/lam=|x+v*t-Y j|/r:=cubicPacket_b_ratio hα ha hN
    have hD:0< |x+v*t-Y j|:=(half_pos hr).trans_le hDist
    have hEq:C₁/ |b|=(C₁/lam)*(r/ |x+v*t-Y j|):=by
      have H':|b| *r=|x+v*t-Y j| *lam:=(div_eq_div_iff hl.ne' hr.ne').mp hRatio
      have hb0:0< |b|:=H.2.2.2.2.1
      have hinv:1/ |b|=(r/ |x+v*t-Y j|)/lam:=by
        rw [div_div]
        exact (div_eq_div_iff hb0.ne' (mul_ne_zero hD.ne' hl.ne')).mpr (by nlinarith only [H'])
      calc
        _=C₁*(1/ |b|):=by ring
        _=_:=by rw [hinv];ring
    calc
      ‖F j t x‖≤C₁/ |b|:=H₁
      _=_:=hEq
      _≤(C₁/lam)*(3*(1+|x+v*t-Y j|/r)⁻¹):=mul_le_mul_of_nonneg_left (cubicSeparated_exclusion_bound hr hDist) (by positivity)
      _=_:=by ring
  have hPosSum:‖∑j∈I.erase i,F j t x‖≤1/16:=by
    have HS:=hHar (I.erase i) Y (x+v*t) hPlus (fun j hj=>hY j (mem_of_mem_erase hj))
      (fun j hj k hk hne=>hSep j (mem_of_mem_erase hj) k (mem_of_mem_erase hk) hne)
    calc
      _≤∑j∈I.erase i,‖F j t x‖:=norm_sum_le _ _
      _≤∑j∈I.erase i,(3*C₁/lam)*(1+|x+v*t-Y j|/r)⁻¹:=Finset.sum_le_sum hRest
      _=(3*C₁/lam)*(∑j∈I.erase i,(1+|x+v*t-Y j|/r)⁻¹):=by rw [Finset.mul_sum]
      _≤(3*C₁/lam)*(6*Real.log N):=mul_le_mul_of_nonneg_left HS (by positivity)
      _=18*C₁*(Real.log N/lam):=by ring
      _≤_:=hSmall₁
  have hNegSum:‖∑j∈I,conj (F j (-t) x)‖≤1/16:=by
    have HS:=hHar I Y (x-v*t) hMinus hY hSep
    calc
      _≤∑j∈I,‖conj (F j (-t) x)‖:=norm_sum_le _ _
      _≤∑j∈I,(C₂/Real.sqrt lam)*(1+|x-v*t-Y j|/r)⁻¹:=by
        apply Finset.sum_le_sum
        intro j hj
        rw [Complex.norm_conj]
        have H:=hNeg (X j) (σ j) (-t) x (hσ j hj).1 (hσ j hj).2 (by linarith only [ht.2]) (by linarith only [ht.1,ha])
        refine H.trans_eq ?_
        unfold cubicPacketDistance
        change C₂/(Real.sqrt lam*(1+|x+v*(-t)-Y j|/r))=_
        rw [show x+v*(-t)=x-v*t by ring]
        rw [div_eq_mul_inv,mul_inv_rev]
        ring
      _=(C₂/Real.sqrt lam)*(∑j∈I,(1+|x-v*t-Y j|/r)⁻¹):=by rw [Finset.mul_sum]
      _≤(C₂/Real.sqrt lam)*(6*Real.log N):=mul_le_mul_of_nonneg_left HS (by positivity)
      _=6*C₂*(Real.log N/Real.sqrt lam):=by ring
      _≤_:=hSmall₂
  refine ⟨t,hT,?_⟩
  change 3/4≤(∑j∈I,(F j t x+conj (F j (-t) x))).re
  rw [Finset.sum_add_distrib,← Finset.sum_erase_add I (fun j=>F j t x) hi,Complex.add_re,Complex.add_re]
  have hP:= (Complex.abs_re_le_norm (∑j∈I.erase i,F j t x)).trans hPosSum
  have hM:= (Complex.abs_re_le_norm (∑j∈I,conj (F j (-t) x))).trans hNegSum
  linarith only [(abs_le.mp hP).1,(abs_le.mp hM).1,hMain]

end
end R532
