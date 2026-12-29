module
public import R532.ActualCFJLZBandReproduction

@[expose] public section
namespace R532.Decoupling
open MeasureTheory Set Finset FourierTransform Filter
open scoped Classical BigOperators ENNReal NNReal FourierTransform SchwartzMap ContDiff Topology
noncomputable section
set_option maxHeartbeats 2200000

def kernelGrowthConstant (ψ:Packet):ℝ:=(SchwartzMap.seminorm ℝ 0 0) ψ+(SchwartzMap.seminorm ℝ 3 0) ψ

theorem kernelGrowthConstant_nonneg (ψ:Packet):0≤kernelGrowthConstant ψ:=by unfold kernelGrowthConstant; positivity

def kernelBallShell (ψ:Packet)(y:Plane)(n:ℕ)(x:Plane):ℝ≥0∞:=
    (Metric.closedBall y ((2:ℝ)^(n+1))).indicator
      (fun _=>ENNReal.ofReal (kernelGrowthConstant ψ/((2:ℝ)^n)^3)) x

theorem kernelAt_shell_bound (ψ:Packet)(x y:Plane):
    kernelAt ψ x y≤∑'n:ℕ,kernelBallShell ψ y n x:=by
  have hex:∃n:ℕ,dist x y≤(2:ℝ)^(n+1):=by
    obtain ⟨n,hn⟩:=pow_unbounded_of_one_lt (dist x y) (show 1<(2:ℝ) by norm_num)
    refine ⟨n,hn.le.trans (pow_le_pow_right₀ (by norm_num) (Nat.le_succ _))⟩
  let n:=Nat.find hex
  have hn:dist x y≤(2:ℝ)^(n+1):=Nat.find_spec hex
  have hmem:x∈Metric.closedBall y ((2:ℝ)^(n+1)):=hn
  apply le_trans ?_ (ENNReal.le_tsum n)
  unfold kernelAt kernelBallShell
  rw [Set.indicator_of_mem hmem]
  apply ENNReal.ofReal_le_ofReal
  by_cases h0:n=0
  · rw [h0,pow_zero,one_pow,div_one]
    exact (SchwartzMap.norm_le_seminorm ℝ ψ _).trans (le_add_of_nonneg_right (by positivity))
  · have hn':2^n≤dist x y:=by
      have hlt:n-1<n:=by omega
      have h:=Nat.find_min hex hlt
      rw [show n-1+1=n by omega] at h
      exact le_of_lt (lt_of_not_ge h)
    rw [dist_eq_norm] at hn'
    have hs:=SchwartzMap.le_seminorm ℝ 3 0 ψ (x-y)
    simp only [norm_iteratedFDeriv_zero] at hs
    apply (le_div_iff₀ (by positivity)).2
    calc
      _ ≤ ‖x-y‖^3*‖ψ (x-y)‖:=by
        rw [mul_comm]; exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hn' _) (norm_nonneg _)
      _ ≤ _:=hs.trans (le_add_of_nonneg_left (by positivity))

def kernelGeomConstant:ℝ≥0∞:=2*(∑'n:ℕ,(1/4:ℝ≥0∞)^n)

theorem kernelGeomConstant_lt_top:kernelGeomConstant<⊤:=by
  unfold kernelGeomConstant
  rw [ENNReal.tsum_geometric]
  apply ENNReal.mul_lt_top (by norm_num)
  exact ENNReal.inv_lt_top.mpr (tsub_pos_of_lt (by norm_num : (1/4:ℝ≥0∞)<1))

/-- True annular growth estimate for all centers, including measures
with no density relative to volume. -/
theorem kernelAt_integral_growth (ψ:Packet)(μ:Measure Plane){C:ℝ≥0∞}(hC:C<⊤)
    (hμ:∀y:Plane,∀r:ℝ,1≤r→μ (Metric.closedBall y r)≤C*ENNReal.ofReal r)(y:Plane):
    (∫⁻x,kernelAt ψ x y ∂μ)≤ENNReal.ofReal (kernelGrowthConstant ψ)*C* kernelGeomConstant:=by
  have hm:∀n,Measurable (kernelBallShell ψ y n):=fun n=>measurable_const.indicator Metric.isClosed_closedBall.measurableSet
  calc
    _ ≤ ∫⁻x,∑'n:ℕ,kernelBallShell ψ y n x ∂μ:=lintegral_mono fun x=>kernelAt_shell_bound ψ x y
    _ = ∑'n:ℕ,∫⁻x,kernelBallShell ψ y n x ∂μ:=lintegral_tsum (fun n=>(hm n).aemeasurable)
    _ ≤ ∑'n:ℕ,ENNReal.ofReal (kernelGrowthConstant ψ)*C*2*(1/4:ℝ≥0∞)^n:=by
      apply ENNReal.tsum_le_tsum
      intro n
      unfold kernelBallShell
      rw [lintegral_indicator Metric.isClosed_closedBall.measurableSet,lintegral_const,Measure.restrict_apply_univ]
      apply (mul_le_mul_right (hμ y ((2:ℝ)^(n+1)) (one_le_pow₀ (by norm_num))) _).trans
      have hG:=kernelGrowthConstant_nonneg ψ
      have hpow:0<(2:ℝ)^n:=by positivity
      calc
        _ = C*ENNReal.ofReal ((kernelGrowthConstant ψ/((2:ℝ)^n)^3)*(2:ℝ)^(n+1)):=by
          rw [ENNReal.ofReal_mul (by positivity)]; ac_rfl
        _ = C*ENNReal.ofReal (kernelGrowthConstant ψ*2*(1/4:ℝ)^n):=by
          congr 2
          rw [pow_succ,div_pow,one_pow,show (4:ℝ)^n=((2:ℝ)^n)^2 by rw [←pow_mul,Nat.mul_comm,pow_mul]; norm_num]
          field_simp [hpow.ne'] <;> ring
        _ = ENNReal.ofReal (kernelGrowthConstant ψ)*C*2*(1/4:ℝ≥0∞)^n:=by
          rw [ENNReal.ofReal_mul (show 0≤kernelGrowthConstant ψ*2 by positivity),ENNReal.ofReal_mul hG,ENNReal.ofReal_pow (by norm_num : (0:ℝ)≤1/4)]
          have he:(ENNReal.ofReal (1/4:ℝ))=1/4:=by rw [ENNReal.ofReal_div_of_pos (by norm_num : (0:ℝ)<4)]; norm_num
          rw [he,show ENNReal.ofReal (2:ℝ)=2 by norm_num]
          ac_rfl
        _ ≤ _:=le_rfl
    _ = _:=by unfold kernelGeomConstant; rw [ENNReal.tsum_mul_left]; ac_rfl

theorem band_measure_sixth {R:ℝ}(hR:0<R)(μ:Measure Plane)[IsFiniteMeasure μ]{C:ℝ≥0∞}(hC:C<⊤)
    (hμ:∀y:Plane,∀r:ℝ,1≤r→μ (Metric.closedBall y r)≤C*ENNReal.ofReal r)
    (f:Packet)(hf:ForwardSupport f (freqBox R)):
    (∫⁻x,sixthDensity f x ∂μ)≤
      ((packetAbsMass (bandKernel R hR))^5*ENNReal.ofReal (kernelGrowthConstant (bandKernel R hR))*C*kernelGeomConstant)*
        (∫⁻x,sixthDensity f x):=by
  let ψ:=bandKernel R hR
  have hm:Measurable (fun p:Plane×Plane=>kernelAt ψ p.1 p.2*sixthDensity f p.2):=by
    unfold kernelAt sixthDensity; fun_prop
  calc
    _ ≤ ∫⁻x,(packetAbsMass ψ)^5*(∫⁻y,kernelAt ψ x y*sixthDensity f y) ∂μ:=lintegral_mono (band_pointwise_sixth R hR f hf)
    _ = (packetAbsMass ψ)^5*∫⁻y,∫⁻x,kernelAt ψ x y*sixthDensity f y ∂μ:=by
      rw [lintegral_const_mul _ (Measurable.lintegral_prod_right hm),lintegral_lintegral_swap hm.aemeasurable]
    _ ≤ (packetAbsMass ψ)^5*∫⁻y,(ENNReal.ofReal (kernelGrowthConstant ψ)*C*kernelGeomConstant)*sixthDensity f y:=by
      apply mul_le_mul_right
      apply lintegral_mono
      intro y
      dsimp only
      rw [lintegral_mul_const _ (by unfold kernelAt; fun_prop)]
      exact mul_le_mul_left (kernelAt_integral_growth ψ μ hC hμ y) _
    _ = _:=by rw [lintegral_const_mul _ (sixthDensity_measurable f.continuous.measurable)]; ac_rfl

end
end R532.Decoupling
