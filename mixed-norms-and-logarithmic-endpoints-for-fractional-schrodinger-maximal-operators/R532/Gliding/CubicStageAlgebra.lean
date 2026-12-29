module
public import R532.Gliding.CubicFocusedSum

@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset FourierTransform
open scoped Classical ENNReal Topology BigOperators ComplexConjugate SchwartzMap FourierTransform ContDiff
noncomputable section

theorem cubicObserve_sum {ι:Type*}(I:Finset ι)(f:ι→GlideSchwartz)(α t x:ℝ):
    glideObserve α t (∑i∈I,f i) x=∑i∈I,glideObserve α t (f i) x:=by
  unfold glideObserve
  rw [Real.fourierInv_eq']
  simp only [Real.inner_apply,real_inner_comm,smul_eq_mul]
  have H:(fun y:ℝ=>Complex.exp ((2*Real.pi*(x*y):ℝ)*Complex.I) * glideWaveFourier α t (∑i∈I,f i) y)=
      fun y=>∑i∈I,Complex.exp ((2*Real.pi*(x*y):ℝ)*Complex.I) * glideWaveFourier α t (f i) y:=by
    funext y
    simp only [glideWaveFourier,fourier_sum,SchwartzMap.sum_apply,smul_eq_mul,Finset.mul_sum]
  rw [H,integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro i hi
    rw [Real.fourierInv_eq']
    simp only [Real.inner_apply,real_inner_comm,smul_eq_mul]
  · intro i hi
    apply Integrable.bdd_mul (c:=1) (glideWaveFourier_integrable α t (f i))
    · exact (by fun_prop : AEStronglyMeasurable (fun y:ℝ=>Complex.exp ((2*Real.pi*(x*y):ℝ)*Complex.I)) volume)
    · exact ae_of_all _ (fun y=>by rw [Complex.norm_exp];simp)

def cubicRawFamily {ι:Type*}(I:Finset ι)(X σ:ι→ℝ)(α a γ κ N c:ℝ)
    (hα:0<α)(ha:0<a)(hN:0<N)(hlam:1≤cubicPacketLambda α a N):GlideSchwartz:=
  (c:ℂ) • ∑i∈I,cubicRawPacket α (α/6) γ κ N (cubicPacketLambda α a N) (cubicPacketH α a N)
    (cubicChosenBump α) (X i) (σ i) hN hlam (cubicPacketScales hα ha hN).2.1 (cubicChosenBump_bounds hα).1

def cubicWeightedFamily {ι:Type*}(I:Finset ι)(X σ:ι→ℝ)(α a γ κ N c:ℝ)
    (hα:0<α)(ha:0<a)(hN:0<N)(hlam:1≤cubicPacketLambda α a N):GlideSchwartz:=
  (c:ℂ) • ∑i∈I,cubicWeightedPacket α (α/6) γ κ N (cubicPacketLambda α a N) (cubicPacketH α a N)
    (cubicChosenBump α) (X i) (σ i) hN hlam (cubicPacketScales hα ha hN).2.1 (cubicChosenBump_bounds hα).1

theorem cubicFamily_weight {ι:Type*}(I:Finset ι)(X σ:ι→ℝ)(α a γ κ N c:ℝ)
    (hα:0<α)(ha:0<a)(hN:0<N)(hlam:1≤cubicPacketLambda α a N):
    SchwartzMap.fourierMultiplierCLM ℂ (glidePaperSymbol (α/6) 0 γ κ)
      (cubicRawFamily I X σ α a γ κ N c hα ha hN hlam)=
      cubicWeightedFamily I X σ α a γ κ N c hα ha hN hlam:=by
  unfold cubicRawFamily cubicWeightedFamily
  rw [map_smul,map_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  exact cubicRawPacket_weighted _ _ _ _ _ _ _ _ _ _ _ _ _ _

theorem cubicFamily_real {ι:Type*}(I:Finset ι)(X σ:ι→ℝ)(α a γ κ N c:ℝ)
    (hα:0<α)(ha:0<a)(hN:0<N)(hlam:1≤cubicPacketLambda α a N):
    glideReal (cubicRawFamily I X σ α a γ κ N c hα ha hN hlam):=by
  intro x
  unfold cubicRawFamily
  simp only [SchwartzMap.smul_apply,SchwartzMap.sum_apply,smul_eq_mul,Complex.mul_im,Complex.ofReal_re,
    Complex.ofReal_im,mul_zero,zero_mul,add_zero]
  rw [Complex.im_sum]
  change c*(∑i∈I,(cubicRawPacket α (α/6) γ κ N (cubicPacketLambda α a N) (cubicPacketH α a N)
    (cubicChosenBump α) (X i) (σ i) hN hlam (cubicPacketScales hα ha hN).2.1 (cubicChosenBump_bounds hα).1 x).im)=0
  have H:∀i∈I,(cubicRawPacket α (α/6) γ κ N (cubicPacketLambda α a N) (cubicPacketH α a N)
    (cubicChosenBump α) (X i) (σ i) hN hlam (cubicPacketScales hα ha hN).2.1 (cubicChosenBump_bounds hα).1 x).im=0:=
    fun i _=>cubicRawPacket_real _ _ _ _ _ _ _ _ _ _ _ _ _ _ x
  rw [Finset.sum_eq_zero H,mul_zero]

theorem cubicFamily_support {ι:Type*}(I:Finset ι)(X σ:ι→ℝ)(α a γ κ N c:ℝ)
    (hα:0<α)(ha:0<a)(hN:0<N)(hlam:1≤cubicPacketLambda α a N)(η:ℝ)
    (hη: |2*Real.pi*η|≤N/2∨2*N≤ |2*Real.pi*η|):
    (𝓕 (cubicWeightedFamily I X σ α a γ κ N c hα ha hN hlam)) η=0:=by
  unfold cubicWeightedFamily
  simp only [fourier_smul,fourier_sum,SchwartzMap.smul_apply,SchwartzMap.sum_apply,smul_eq_mul,cubicWeightedPacket_fourier]
  have H:∀i∈I,cubicSymSpectrumFn α (α/6) γ κ N (cubicPacketLambda α a N) (cubicPacketH α a N)
    (cubicChosenBump α) (X i) (σ i) η=0:=fun i _=>cubicSymSpectrumFn_support hN hlam (cubicPacketScales hα ha hN).2.1
    (cubicChosenBump_bounds hα).1 (cubicChosenBump_bounds hα).2.1 (cubicPacketScales hα ha hN).2.2.2.2.1 hη
  simp only [cubicSymSpectrum_apply]
  rw [Finset.sum_eq_zero H,mul_zero]

theorem cubicFamily_observe {ι:Type*}(I:Finset ι)(X σ:ι→ℝ)(α a γ κ N c:ℝ)
    (hα:0<α)(ha:0<a)(hN:0<N)(hlam:1≤cubicPacketLambda α a N)(t x:ℝ):
    let F:=fun i=>cubicRawPositiveObserve α (α/6) γ κ N (cubicPacketLambda α a N) (cubicPacketH α a N)
      (cubicChosenBump α) (X i) (σ i)
    glideObserve α t (cubicRawFamily I X σ α a γ κ N c hα ha hN hlam) x=
      (c:ℂ)*(∑i∈I,(F i t x+conj (F i (-t) x))):=by
  dsimp only
  unfold cubicRawFamily
  rw [glideObserve_smul,cubicObserve_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  exact cubicRawPacket_observe hN hlam (cubicPacketScales hα ha hN).2.1
    (cubicChosenBump_bounds hα).1 (cubicChosenBump_bounds hα).2.1 (cubicPacketScales hα ha hN).2.2.2.2.1

end
end R532
