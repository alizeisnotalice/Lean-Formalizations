module
public import Gap.Recovery.ActualPhaseP31CommonProfile
public import Gap.Geometry.CommonScalarM18Time
public import Gap.Moving.KernelSpatialTransport

@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Filter Set Geometry Endpoint Moving Selection Heat InnerProductSpace
open scoped ENNReal ContDiff Topology InnerProductSpace
variable {n : ℕ} {ρ : Amb n→ℝ} {A : Amb n→End n} {s c C T : ℝ} {hn:0<n}
  {p : RoundDensityBounds ρ} {pair : SmoothPair ρ A} {ι : Type*}
  {S : CommonPhysicalSources hn p pair s ι}

structure ActualP31CommonJet (B : Transport.Range S c C T) (f : ℝ→ℝ) where
  val : ℝ→Amb n→ℝ
  grad : ℝ→Amb n→Amb n
  measurable_val : Measurable (Function.uncurry val)
  measurable_grad : Measurable (Function.uncurry grad)
  bounded : ∀ t x,val t x∈Icc 0 2
  weak : ∀ t∈Ioc 0 T,VolumeHOne (val t) (grad t)
  support : ∀ t∈Ioc 0 T,∀ x,x∉centralBand c C s S.scale t→val t x=0 ∧ grad t x=0
  val_eq : ∀ t∈Ioc 0 T,val t=ᵐ[weighted ρ] fun x=>S.weight x*(commonScaleFactor S f t x)^2
  grad_eq : ∀ t∈Ioc 0 T,grad t=ᵐ[weighted ρ] fun x=>
    (commonScaleFactor S f t x)^2 • Transport.commonGradient S x+
      S.weight x • ((2*commonScaleFactor S f t x) • commonScaleFactorGrad S f t x)
  zero : ∀ t∈Ioc 0 T,∀ᵐ x∂round n,val t x=0→grad t x=0

set_option maxHeartbeats 1200000 in
theorem exists_actual_P31_common_jet (B : Transport.Range S c C T)
    {f : ℝ→ℝ} (hf : ContDiff ℝ ∞ f) (hfC : HasCompactSupport f)
    (hF : ∀ x,|f x|≤1) (hsupp : ∀ x∉Icc c C,f x=0)
    (hWB : ∀ᵐ x∂round n,S.weight x≤2) :
    Nonempty (ActualP31CommonJet B f) := by
  obtain ⟨g,d,hg,hd,hG,hSup,hEq,hDEq,hZero⟩ := actual_common_square_physical_jet B hf hfC hF hsupp
  let w t x := min 2 (max 0 (g t x))
  have hm : Measurable (Function.uncurry w) := measurable_const.min (measurable_const.max hg)
  have hB (t : ℝ) (x : Amb n) : w t x∈Icc 0 2 := ⟨le_min (by norm_num) (le_max_left _ _),min_le_left _ _⟩
  have hEW (t : ℝ) (ht : t∈Ioc 0 T) : g t=ᵐ[round n] w t := by
    filter_upwards [hWB,(Measure.absolutelyContinuous_of_le_smul p.le_weighted).ae_le (hEq t ht)] with x hW hG
    have hW0 := (S.weight_bounded B.hs.le).1 x
    have hα : (commonScaleFactor S f t x)^2≤1 := by
      simpa only [commonScaleFactor,sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg _) (hF (S.scale t x/s)) 2
    have h0 : 0≤g t x := by rw [hG];positivity
    have h2 : g t x≤2 := by rw [hG];exact (mul_le_of_le_one_right hW0 hα).trans hW
    dsimp [w]
    rw [max_eq_right h0,min_eq_right h2]
  have hEqW (t : ℝ) (ht : t∈Ioc 0 T) : w t=ᵐ[weighted ρ] fun x=>S.weight x*(commonScaleFactor S f t x)^2 :=
    by
      have h : g t=ᵐ[weighted ρ] w t := (Measure.absolutelyContinuous_of_le_smul p.weighted_le).ae_le (hEW t ht)
      exact h.symm.trans (hEq t ht)
  refine ⟨⟨w,d,hm,hd,hB,(fun t ht=>volumeHOne_congr_ae (hG t ht) (hEW t ht) EventuallyEq.rfl),?_,hEqW,hDEq,?_⟩⟩
  · intro t ht x hx
    obtain ⟨h,h'⟩:=hSup t ht x hx
    exact ⟨by simp [w,h],h'⟩
  · intro t ht
    let hAC := Measure.absolutelyContinuous_of_le_smul p.le_weighted
    filter_upwards [hAC.ae_le (hEqW t ht),hAC.ae_le (hDEq t ht),hAC.ae_le (hZero t ht)] with x hx hdx hz
    intro he
    have hMul : S.weight x*(commonScaleFactor S f t x)^2=0 := hx.symm.trans he
    rcases mul_eq_zero.mp hMul with h0|h0
    · exact (hz h0).2
    · have hα : commonScaleFactor S f t x=0 := (pow_eq_zero_iff (by decide : (2:ℕ)≠0)).mp h0
      rw [hdx,hα]
      simp

set_option maxHeartbeats 1300000 in
theorem actual_P31_common_jet_fisher (B : Transport.Range S c C T)
    {f : ℝ→ℝ} (hf : ContDiff ℝ ∞ f) (hfC : HasCompactSupport f)
    (hF : ∀ x,|f x|≤1) (hsupp : ∀ x∉Icc c C,f x=0)
    (W : ActualP31CommonJet B f) {t : ℝ} (ht : t∈Ioc 0 T) :
    let N x:=⟪A x (W.grad t x),W.grad t x⟫_ℝ/W.val t x
    Integrable N (weighted ρ) ∧
      Integrable (fun x=>ρ x*N x) (round n) ∧
      (∀ᵐ x∂weighted ρ, N x≤commonCutoffFisher S (commonScaleFactor S f t) (commonScaleFactorGrad S f t) x) := by
  intro N
  let τ:=weighted ρ
  let a:=commonScaleFactor S f t
  let d:=commonScaleFactorGrad S f t
  let U:=centralBand c C s S.scale t
  have hDom := common_cutoffFisher_pointwise B (ae_of_all _ fun _=>hF _)
    (ae_of_all _ fun _ hx=>common_scale_factor_zero B ht hsupp hx)
  obtain ⟨hBase,_⟩ := common_fisher_base_budget S B.hs
  let M:=∑ i∈S.indices,S.c i*(S.component i).M^4
  have hM : 0≤M := Finset.sum_nonneg fun i hi=>mul_nonneg (S.positive i hi).le
    (pow_nonneg (S.component i).M_nonneg _)
  have hWm := (S.weight_bounded B.hs.le).2.1
  have hWB : ∀ᵐ x∂τ,0≤S.weight x ∧ S.weight x≤M :=
    (S.weight_bounded B.hs.le).2.2.mono fun x hx=>⟨(S.weight_bounded B.hs.le).1 x,hx⟩
  have htU : t∈Ioc 0 S.U := ⟨ht.1,by linarith only [ht.1,(B.time ht).1]⟩
  have hD := actual_common_scale_factor_HOne S B.hs htU hf hfC
  have hRoot : Integrable (commonCutoffRootCost S d) τ := by
    change Integrable (fun x=>S.weight x*⟪A x (commonScaleFactorGrad S f t x),commonScaleFactorGrad S f t x⟫_ℝ) τ
    simpa only [Measure.restrict_univ] using (actual_central_cutoff_wedge_cost hn p pair hD hM hWm hWB
      (show Continuous (fun _ : Amb n=>(0:RankThree n)) from continuous_const) Set.univ).1
  have hBound := ((hBase.indicator (Transport.band_measurable S B.hs.le c C t)).const_mul (2:ℝ)).add (hRoot.const_mul (8:ℝ))
  have hN : ∀ᵐ x∂τ,0≤N x ∧ N x≤commonCutoffFisher S a d x := by
    filter_upwards [W.val_eq t ht,W.grad_eq t ht,pair.2.2.1.2.1] with x hx hx' hr
    have h0 := (S.weight_bounded B.hs.le).1 x
    change W.val t x = S.weight x*(a x)^2 at hx
    change W.grad t x=(a x)^2 • Transport.commonGradient S x+S.weight x • ((2*a x) • d x) at hx'
    have hN0 : 0≤N x:=div_nonneg ((pair.2.2.2 x hr).2.1.2.2.1 _) (W.bounded t x).1
    refine ⟨hN0,?_⟩
    unfold N commonCutoffFisher
    rw [hx,hx']
    exact le_add_of_nonneg_left (mul_nonneg h0 (sq_nonneg _))
  have hd : Measurable (W.grad t) := Measurable.of_uncurry_left W.measurable_grad
  have hw : Measurable (W.val t) := Measurable.of_uncurry_left W.measurable_val
  have hNm : Measurable N := (((continuous_fst.clm_apply continuous_snd).measurable.comp
    (pair.2.1.continuous.measurable.prodMk hd)).inner hd).div hw
  have hI : Integrable N τ := hBound.mono' hNm.aestronglyMeasurable (by
    filter_upwards [hN,hDom] with x hx he
    rw [Real.norm_of_nonneg hx.1]
    exact hx.2.trans he)
  exact ⟨hI,integrable_densityTimes pair hI,hN.mono fun _ hx=>hx.2⟩

end YauGap.Recovery
