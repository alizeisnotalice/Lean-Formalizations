module
public import R532.ActualLorentzInterpolation

@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset
open scoped Classical ENNReal NNReal Topology BigOperators
noncomputable section
set_option maxHeartbeats 3000000

def actualCrossingOutputInv(p:ℝ):ℝ:=(1-1/p)/2

/-- The genuine decreasing-rearrangement Lorentz power, i.e.
the integral of (t^(1/q) f*(t))^p dt/t with q=2p'. -/
def actualLorentzPower {X:Type*}[MeasurableSpace X](μ:Measure X)(f:X→ℂ)(p:ℝ):ℝ≥0∞:=
  ∫⁻t in Ioi (0:ℝ),ENNReal.ofReal (t^(actualCrossingOutputInv p)*actualQuantile μ f t)^p*(ENNReal.ofReal t)⁻¹

theorem actualLorentzRank_eq (k:ℤ):actualLorentzRank k=(1/4:ℝ)^k:=by
  unfold actualLorentzRank
  rw [zpow_mul,show (2:ℝ)^(-2:ℤ)=1/4 by norm_num]

theorem actualLorentzRank_interval (t:ℝ)(ht:0<t):
    ∃k:ℤ,t∈Icc (2*actualLorentzRank k) (16*actualLorentzRank k):=by
  obtain ⟨k,hk,hk'⟩:=exists_zpow_btwn_of_lt_mul (a:=t/16) (b:=t/2) (c:=1/4)
    (by linarith) (by positivity) (by norm_num) (by norm_num)
  refine ⟨k,?_⟩
  rw [actualLorentzRank_eq]
  exact ⟨by linarith,by linarith⟩

theorem actualLorentzContinuous_bound {X:Type*}[MeasurableSpace X]{μ:Measure X}
    {f:X→ℂ}(hv:ActualTailVanishing μ f){p:ℝ}(hp:1<p):
    actualLorentzPower μ f p≤
      (7:ℝ≥0∞)*ENNReal.ofReal ((16:ℝ)^(actualCrossingOutputInv p*p))*actualLorentzDiscrete μ f p:=by
  let v:=actualCrossingOutputInv p
  have hp0:0<p:=zero_lt_one.trans hp
  have hv0:0<v:=by unfold v actualCrossingOutputInv;have H:1/p<1:=(div_lt_one hp0).2 hp;linarith
  let I:ℤ→Set ℝ:=fun k=>Icc (2*actualLorentzRank k) (16*actualLorentzRank k)
  let G:ℝ→ℝ≥0∞:=fun t=>ENNReal.ofReal (t^v*actualQuantile μ f t)^p*(ENNReal.ofReal t)⁻¹
  let w:ℤ→ℝ≥0∞:=fun k=>(actualLorentzOutWeight p k*ENNReal.ofReal (actualQuantile μ f (2*actualLorentzRank k)))^p
  have hI:(⋃k,I k)=Set.Ioi 0:=by
    ext t
    simp only [mem_iUnion,Set.mem_Ioi]
    constructor
    · rintro ⟨k,hk⟩
      exact (show 0<2*actualLorentzRank k from mul_pos (by norm_num) (actualLorentzRank_pos k)).trans_le hk.1
    · exact actualLorentzRank_interval t
  have hB(k:ℤ):∫⁻t in I k,G t≤(7:ℝ≥0∞)*ENNReal.ofReal ((16:ℝ)^(v*p))*w k:=by
    let r:=actualLorentzRank k
    have hr:0<r:=actualLorentzRank_pos k
    let d:=actualQuantile μ f (2*r)
    have hd:0≤d:=actualQuantile_nonneg hv (by positivity)
    let B:ℝ≥0∞:=ENNReal.ofReal ((16*r)^v*d)^p*(ENNReal.ofReal (2*r))⁻¹
    have hG:∀t∈I k,G t≤B:=by
      intro t ht
      have ht0:0<t:=(show 0<2*r by positivity).trans_le ht.1
      have hD:actualQuantile μ f t≤d:=actualQuantile_antitone hv (by positivity:0<2*r) ht.1
      have hP:t^v≤(16*r)^v:=Real.rpow_le_rpow ht0.le ht.2 hv0.le
      have hM:t^v*actualQuantile μ f t≤(16*r)^v*d:=
        mul_le_mul hP hD (actualQuantile_nonneg hv ht0) (Real.rpow_nonneg (by positivity) _)
      exact mul_le_mul' (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hM) hp0.le)
        (ENNReal.inv_le_inv.mpr (ENNReal.ofReal_le_ofReal ht.1))
    have hBound:(∫⁻t in I k,G t)≤∫⁻_t in I k,B:=by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      exact hG t ht
    refine hBound.trans_eq ?_
    rw [setLIntegral_const]
    change B*volume (Icc (2*r) (16*r))=_
    rw [Real.volume_Icc,show 16*r-2*r=14*r by ring]
    unfold B w
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hp0.le,
      actualLorentzOutWeight_eq p k]
    change ENNReal.ofReal (((16*r)^v*d)^p)*(ENNReal.ofReal (2*r))⁻¹*
      ENNReal.ofReal (14*r)=(7:ℝ≥0∞)*ENNReal.ofReal ((16:ℝ)^(v*p))*
        (ENNReal.ofReal (r^v)*ENNReal.ofReal d)^p
    rw [←ENNReal.ofReal_inv_of_pos (by positivity:0<2*r),
      ←ENNReal.ofReal_mul (by positivity),←ENNReal.ofReal_mul (by positivity),
      ←ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_rpow_of_nonneg (by positivity) hp0.le,
      show (7:ℝ≥0∞)=ENNReal.ofReal 7 by norm_num,←ENNReal.ofReal_mul (by positivity),←ENNReal.ofReal_mul (by positivity)]
    congr 1
    have hr' : r≠0:=hr.ne'
    rw [Real.mul_rpow (by norm_num:0≤(16:ℝ)) hr.le, mul_assoc,Real.mul_rpow (by positivity) (by positivity),Real.mul_rpow (Real.rpow_nonneg (by norm_num:0≤(16:ℝ)) _) (Real.rpow_nonneg hr.le _),←Real.rpow_mul (by norm_num:0≤(16:ℝ)),Real.mul_rpow (Real.rpow_nonneg hr.le _) hd]
    field_simp [hr']
    ring
  unfold actualLorentzPower actualLorentzDiscrete
  change (∫⁻t in Ioi 0,G t)≤_
  rw [←hI]
  refine (lintegral_iUnion_le I G).trans ?_
  exact (ENNReal.tsum_le_tsum hB).trans_eq (by rw [ENNReal.tsum_mul_left])

def actualLorentzContinuousConstant (a p b:ℝ)(C₀ C₁:ℝ≥0∞):ℝ≥0∞:=
  (7:ℝ≥0∞)*ENNReal.ofReal ((16:ℝ)^(actualCrossingOutputInv p*p))*
    actualLorentzConstant a p b C₀ C₁

theorem actualLorentz_interpolation_continuous_fixed {X Y:Type*}[MeasurableSpace X][MeasurableSpace Y]
    {μ:Measure X}{ν:Measure Y}(A:Lp ℂ 2 μ→ₗ[ℂ]Lp ℂ 2 ν)
    {a p b:ℝ}(ha:1<a)(hap:a<p)(hpb:p<b)
    {C₀ C₁:ℝ≥0∞}(hC₀:C₀≠⊤)(hC₁:C₁≠⊤)
    (h₀:ActualLorentzWeak A a C₀)(h₁:ActualLorentzWeak A b C₁):
    actualLorentzContinuousConstant a p b C₀ C₁≠⊤∧∀(u:Lp ℂ 2 μ),MemLp (u:X→ℂ) (ENNReal.ofReal p) μ→
      actualLorentzPower ν (A u:Y→ℂ) p≤actualLorentzContinuousConstant a p b C₀ C₁*(∫⁻x,‖u x‖ₑ^p∂μ):=by
  let K:=actualLorentzConstant a p b C₀ C₁
  obtain ⟨hK,hB⟩:=actualLorentz_interpolation_fixed A ha hap hpb hC₀ hC₁ h₀ h₁
  let C:ℝ≥0∞:=(7:ℝ≥0∞)*ENNReal.ofReal ((16:ℝ)^(actualCrossingOutputInv p*p))
  change C*K≠⊤∧_
  refine ⟨ENNReal.mul_ne_top (ENNReal.mul_ne_top (by norm_num) ENNReal.ofReal_ne_top) hK,?_⟩
  intro u hu
  have hv:=actualTailVanishing_of_memLp ν (show 0<(2:ℝ) by norm_num)
      (show MemLp (A u:Y→ℂ) (ENNReal.ofReal 2) ν by simpa using Lp.memLp (A u))
  exact (actualLorentzContinuous_bound hv (ha.trans hap)).trans
    ((mul_le_mul_right (hB u hu) C).trans_eq (by dsimp [C,actualLorentzContinuousConstant];simp only [mul_assoc]))


theorem actualLorentz_interpolation_continuous {X Y:Type*}[MeasurableSpace X][MeasurableSpace Y]
    {μ:Measure X}{ν:Measure Y}(A:Lp ℂ 2 μ→ₗ[ℂ]Lp ℂ 2 ν)
    {a p b:ℝ}(ha:1<a)(hap:a<p)(hpb:p<b)
    {C₀ C₁:ℝ≥0∞}(hC₀:C₀≠⊤)(hC₁:C₁≠⊤)
    (h₀:ActualLorentzWeak A a C₀)(h₁:ActualLorentzWeak A b C₁):
    ∃K:ℝ≥0∞,K≠⊤∧∀(u:Lp ℂ 2 μ),MemLp (u:X→ℂ) (ENNReal.ofReal p) μ→
      actualLorentzPower ν (A u:Y→ℂ) p≤K*(∫⁻x,‖u x‖ₑ^p∂μ):=
  ⟨_,actualLorentz_interpolation_continuous_fixed A ha hap hpb hC₀ hC₁ h₀ h₁⟩

end
end R532
