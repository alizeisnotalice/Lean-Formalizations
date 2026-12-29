module
public import R532.ActualLorentzEndpoint

@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset
open scoped Classical ENNReal NNReal Topology BigOperators
noncomputable section
set_option maxHeartbeats 3000000

def ActualLorentzWeak {X Y:Type*}[MeasurableSpace X][MeasurableSpace Y]
    {μ:Measure X}{ν:Measure Y}
    (A:Lp ℂ 2 μ→ₗ[ℂ]Lp ℂ 2 ν)(a:ℝ)(C:ℝ≥0∞):Prop:=
  ∀(u:Lp ℂ 2 μ),MemLp (u:X→ℂ) (ENNReal.ofReal a) μ→∀k:ℤ,
    actualLorentzOutWeight a k*ENNReal.ofReal (actualQuantile ν (A u:Y→ℂ) (actualLorentzRank k))≤
      C*eLpNorm' (u:X→ℂ) a μ

def actualLorentzDiscrete {X:Type*}[MeasurableSpace X](μ:Measure X)(f:X→ℂ)(p:ℝ):ℝ≥0∞:=
  ∑'k:ℤ,(actualLorentzOutWeight p k*
    ENNReal.ofReal (actualQuantile μ f (2*actualLorentzRank k)))^p

theorem actualLorentz_input_atom {X Y:Type*}[MeasurableSpace X][MeasurableSpace Y]
    {μ:Measure X}{ν:Measure Y}(A:Lp ℂ 2 μ→ₗ[ℂ]Lp ℂ 2 ν)
    {a p b:ℝ}(ha:1<a)(hap:a<p)(hpb:p<b)
    {C₀ C₁:ℝ≥0∞}(hC₀:C₀≠⊤)(hC₁:C₁≠⊤)
    (h₀:ActualLorentzWeak A a C₀)(h₁:ActualLorentzWeak A b C₁)
    (u:Lp ℂ 2 μ)(hu:MemLp (u:X→ℂ) (ENNReal.ofReal p) μ)(k:ℤ):
    actualLorentzOutWeight p k*ENNReal.ofReal (actualQuantile ν (A u:Y→ℂ) (2*actualLorentzRank k))≤
      C₀*ENNReal.ofReal ((2:ℝ)^(1/a))*(∑'j:ℤ,actualLorentzHighWeight p a (j-k)*actualLorentzAtom μ (u:X→ℂ) p j)+
      C₁*ENNReal.ofReal ((2:ℝ)^(1/b))*(∑'j:ℤ,actualLorentzLowWeight p b (j-k)*actualLorentzAtom μ (u:X→ℂ) p j):=by
  have hp:1<p:=ha.trans hap
  have hb:1<b:=hp.trans hpb
  let f:X→ℂ:=u
  have hf:Measurable f:=(Lp.stronglyMeasurable u).measurable
  let H:Set X:={x|actualRankValue μ f k<‖f x‖}
  let L:Set X:={x|‖f x‖≤actualRankValue μ f k}
  have hH:MeasurableSet H:=measurableSet_lt measurable_const hf.norm
  have hL:MeasurableSet L:=measurableSet_le hf.norm measurable_const
  have hH₂:= (Lp.memLp u).indicator hH.nullMeasurableSet
  have hL₂:= (Lp.memLp u).indicator hL.nullMeasurableSet
  let u₀:Lp ℂ 2 μ:=hH₂.toLp (H.indicator f)
  let u₁:Lp ℂ 2 μ:=hL₂.toLp (L.indicator f)
  have hEq:u₀+u₁=u:=by
    apply Lp.ext
    filter_upwards [Lp.coeFn_add u₀ u₁,MemLp.coeFn_toLp hH₂,MemLp.coeFn_toLp hL₂] with x hx hX hY
    change (u₀+u₁) x=u x
    rw [hx,Pi.add_apply,hX,hY]
    by_cases h:x∈H
    · rw [indicator_of_mem h,indicator_of_notMem (show x∉L from fun H => (not_le_of_gt (show actualRankValue μ f k<‖f x‖ from h)) (show ‖f x‖≤actualRankValue μ f k from H)),add_zero]
    · have h':x∈L:=by change ‖f x‖≤actualRankValue μ f k; exact not_lt.mp h
      rw [indicator_of_notMem h,indicator_of_mem h',zero_add]
  have hAtom:=actualLorentz_atom_sum_finite (zero_lt_one.trans hp) hu hf
  let U₀:=∑'j:ℤ,actualLorentzHighWeight p a (j-k)*actualLorentzAtom μ f p j
  let U₁:=∑'j:ℤ,actualLorentzLowWeight p b (j-k)*actualLorentzAtom μ f p j
  have hU₀:U₀≠⊤:=actualLorentzConvolution_finite _ _ hp (actualLorentzHighWeight_finite (zero_lt_one.trans ha) hap) hAtom k
  have hU₁:U₁≠⊤:=actualLorentzConvolution_finite _ _ hp (actualLorentzLowWeight_finite (zero_lt_one.trans hp) hpb) hAtom k
  have hNorm₀:=actualLorentz_high_norm (zero_lt_one.trans hp) ha hu hf k
  have hNorm₁:=actualLorentz_low_norm (zero_lt_one.trans hp) hb hu hf k
  have hP₀:MemLp (H.indicator f) (ENNReal.ofReal a) μ:=
    actualLorentz_indicator_memLp μ f hf hH (zero_lt_one.trans ha)
      (actualLorentzScale_pos p a k) (actualLorentzScale_finite p a k)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hU₀) hNorm₀
  have hP₁:MemLp (L.indicator f) (ENNReal.ofReal b) μ:=
    actualLorentz_indicator_memLp μ f hf hL (zero_lt_one.trans hb)
      (actualLorentzScale_pos p b k) (actualLorentzScale_finite p b k)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hU₁) hNorm₁
  have H₀:=h₀ u₀ (hP₀.ae_eq (MemLp.coeFn_toLp hH₂).symm) k
  have H₁:=h₁ u₁ (hP₁.ae_eq (MemLp.coeFn_toLp hL₂).symm) k
  have hN₀:eLpNorm' (u₀:X→ℂ) a μ=(∫⁻x in H,‖f x‖ₑ^a∂μ)^(1/a):=
    (eLpNorm'_congr_ae (MemLp.coeFn_toLp hH₂)).trans (actualLorentz_indicator_norm μ f hH (zero_lt_one.trans ha))
  have hN₁:eLpNorm' (u₁:X→ℂ) b μ=(∫⁻x in L,‖f x‖ₑ^b∂μ)^(1/b):=
    (eLpNorm'_congr_ae (MemLp.coeFn_toLp hL₂)).trans (actualLorentz_indicator_norm μ f hL (zero_lt_one.trans hb))
  rw [hN₀] at H₀
  rw [hN₁] at H₁
  have hO₀:=mul_le_mul_right H₀ (actualLorentzScale p a k)
  have hO₁:=mul_le_mul_right H₁ (actualLorentzScale p b k)
  rw [←mul_assoc,actualLorentzScale_out] at hO₀ hO₁
  have hB₀:actualLorentzOutWeight p k*ENNReal.ofReal (actualQuantile ν (A u₀:Y→ℂ) (actualLorentzRank k))≤
      C₀*ENNReal.ofReal ((2:ℝ)^(1/a))*U₀:=by
    refine hO₀.trans ?_
    rw [mul_left_comm (actualLorentzScale p a k) C₀, mul_assoc]
    exact mul_le_mul_right hNorm₀ _
  have hB₁:actualLorentzOutWeight p k*ENNReal.ofReal (actualQuantile ν (A u₁:Y→ℂ) (actualLorentzRank k))≤
      C₁*ENNReal.ofReal ((2:ℝ)^(1/b))*U₁:=by
    refine hO₁.trans ?_
    rw [mul_left_comm (actualLorentzScale p b k) C₁, mul_assoc]
    exact mul_le_mul_right hNorm₁ _
  have hA:A u=A u₀+A u₁:=by rw [←map_add,hEq]
  have hAe:(A u:Y→ℂ)=ᵐ[ν]fun x=>A u₀ x+A u₁ x:=by
    rw [hA]
    exact Lp.coeFn_add _ _
  have hv₀:=actualTailVanishing_of_memLp ν (show 0<(2:ℝ) by norm_num)
    (show MemLp (A u₀:Y→ℂ) (ENNReal.ofReal 2) ν by simpa using Lp.memLp (A u₀))
  have hv₁:=actualTailVanishing_of_memLp ν (show 0<(2:ℝ) by norm_num)
    (show MemLp (A u₁:Y→ℂ) (ENNReal.ofReal 2) ν by simpa using Lp.memLp (A u₁))
  have hK:=actualQuantile_add (Lp.stronglyMeasurable (A u₀)).measurable
    (Lp.stronglyMeasurable (A u₁)).measurable hAe hv₀ hv₁ (actualLorentzRank_pos k) (actualLorentzRank_pos k)
  rw [←two_mul] at hK
  refine (mul_le_mul_right (ENNReal.ofReal_le_ofReal hK) _).trans ?_
  rw [ENNReal.ofReal_add (actualQuantile_nonneg hv₀ (actualLorentzRank_pos k))
    (actualQuantile_nonneg hv₁ (actualLorentzRank_pos k)),mul_add]
  exact add_le_add hB₀ hB₁

def actualLorentzConstant (a p b:ℝ)(C₀ C₁:ℝ≥0∞):ℝ≥0∞ :=
  ((∑'j:ℤ,C₀*ENNReal.ofReal ((2:ℝ)^(1/a))*actualLorentzHighWeight p a j)+
    (∑'j:ℤ,C₁*ENNReal.ofReal ((2:ℝ)^(1/b))*actualLorentzLowWeight p b j))^p*2

/-- True real-interpolation estimate, including the reversed ordering
of the output indices (q=2p'). The Lorentz quantity is the actual
sampled decreasing rearrangement of the true output. -/
theorem actualLorentz_interpolation_fixed {X Y:Type*}[MeasurableSpace X][MeasurableSpace Y]
    {μ:Measure X}{ν:Measure Y}(A:Lp ℂ 2 μ→ₗ[ℂ]Lp ℂ 2 ν)
    {a p b:ℝ}(ha:1<a)(hap:a<p)(hpb:p<b)
    {C₀ C₁:ℝ≥0∞}(hC₀:C₀≠⊤)(hC₁:C₁≠⊤)
    (h₀:ActualLorentzWeak A a C₀)(h₁:ActualLorentzWeak A b C₁):
    actualLorentzConstant a p b C₀ C₁≠⊤∧∀(u:Lp ℂ 2 μ),MemLp (u:X→ℂ) (ENNReal.ofReal p) μ→
      actualLorentzDiscrete ν (A u:Y→ℂ) p≤actualLorentzConstant a p b C₀ C₁*(∫⁻x,‖u x‖ₑ^p∂μ):=by
  let w₀:ℤ→ℝ≥0∞:=fun j=>C₀*ENNReal.ofReal ((2:ℝ)^(1/a))*actualLorentzHighWeight p a j
  let w₁:ℤ→ℝ≥0∞:=fun j=>C₁*ENNReal.ofReal ((2:ℝ)^(1/b))*actualLorentzLowWeight p b j
  let K:ℝ≥0∞:=((∑'j,w₀ j)+(∑'j,w₁ j))^p*2
  have hp:1<p:=ha.trans hap
  have hw₀:(∑'j,w₀ j)≠⊤:=by
    dsimp [w₀]
    rw [ENNReal.tsum_mul_left]
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top hC₀ ENNReal.ofReal_ne_top)
      (actualLorentzHighWeight_finite (zero_lt_one.trans ha) hap)
  have hw₁:(∑'j,w₁ j)≠⊤:=by
    dsimp [w₁]
    rw [ENNReal.tsum_mul_left]
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top hC₁ ENNReal.ofReal_ne_top)
      (actualLorentzLowWeight_finite (zero_lt_one.trans hp) hpb)
  change K≠⊤∧_
  refine ⟨ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (zero_lt_one.trans hp).le (ENNReal.add_ne_top.mpr ⟨hw₀,hw₁⟩)) (by norm_num),?_⟩
  intro u hu
  let z:=actualLorentzAtom μ (u:X→ℂ) p
  have hB(k:ℤ):actualLorentzOutWeight p k*ENNReal.ofReal (actualQuantile ν (A u:Y→ℂ) (2*actualLorentzRank k))≤
    (∑'j:ℤ,w₀ (j-k)*z j)+(∑'j:ℤ,w₁ (j-k)*z j):=by
    refine (actualLorentz_input_atom A ha hap hpb hC₀ hC₁ h₀ h₁ u hu k).trans_eq ?_
    simp only [w₀,w₁,z,mul_assoc,ENNReal.tsum_mul_left]
  unfold actualLorentzDiscrete
  calc
    _≤∑'k:ℤ,((∑'j:ℤ,w₀ (j-k)*z j)+(∑'j:ℤ,w₁ (j-k)*z j))^p:=by
      exact ENNReal.tsum_le_tsum fun k=>ENNReal.rpow_le_rpow (hB k) (zero_lt_one.trans hp).le
    _≤((∑'j,w₀ j)+(∑'j,w₁ j))^p*(∑'j:ℤ,z j^p):=actual_rankConvolution_sum_power w₀ w₁ z hp
    _≤K*(∫⁻x,‖u x‖ₑ^p∂μ):=by
      have H:=actualLorentzAtom_power (Lp.stronglyMeasurable u).measurable
        (actualTailVanishing_of_memLp μ (zero_lt_one.trans hp) hu) (zero_lt_one.trans hp)
      exact (mul_le_mul_right H _).trans_eq (by dsimp [K];rw [mul_assoc])


theorem actualLorentz_interpolation {X Y:Type*}[MeasurableSpace X][MeasurableSpace Y]
    {μ:Measure X}{ν:Measure Y}(A:Lp ℂ 2 μ→ₗ[ℂ]Lp ℂ 2 ν)
    {a p b:ℝ}(ha:1<a)(hap:a<p)(hpb:p<b)
    {C₀ C₁:ℝ≥0∞}(hC₀:C₀≠⊤)(hC₁:C₁≠⊤)
    (h₀:ActualLorentzWeak A a C₀)(h₁:ActualLorentzWeak A b C₁):
    ∃K:ℝ≥0∞,K≠⊤∧∀(u:Lp ℂ 2 μ),MemLp (u:X→ℂ) (ENNReal.ofReal p) μ→
      actualLorentzDiscrete ν (A u:Y→ℂ) p≤K*(∫⁻x,‖u x‖ₑ^p∂μ):=
  ⟨_,actualLorentz_interpolation_fixed A ha hap hpb hC₀ hC₁ h₀ h₁⟩

end
end R532
