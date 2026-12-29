module
public import R532.Gliding.StationaryGeometry

@[expose] public section
namespace R532
open MeasureTheory Set Filter FourierTransform Finset
open scoped Classical ENNReal Topology BigOperators FourierTransform SchwartzMap ContDiff Interval
noncomputable section

def glidePhysicalKernel (α t s γ κ R S:ℝ)(hR:0<R)(hS:0<S)(x:ℝ):ℂ:=
  ∫η, Complex.exp ((2*Real.pi*η*x:ℝ)*Complex.I)*
    (glidePhase α t η*glidePaperSymbol (-s) 0 (-γ) (-κ) η*glideBandpass R S hR hS η)

theorem glidePhysicalKernel_integrable (α t s γ κ R S:ℝ)(hR:0<R)(hS:0<S)(x:ℝ):
    Integrable (fun η=>Complex.exp ((2*Real.pi*η*x:ℝ)*Complex.I)*
      (glidePhase α t η*glidePaperSymbol (-s) 0 (-γ) (-κ) η*glideBandpass R S hR hS η)):=by
  let F:=SchwartzMap.smulLeftCLM ℂ (glidePaperSymbol (-s) 0 (-γ) (-κ)) (glideBandpass R S hR hS)
  have hE:(fun η=>Complex.exp ((2*Real.pi*η*x:ℝ)*Complex.I)*
    (glidePhase α t η*glidePaperSymbol (-s) 0 (-γ) (-κ) η*glideBandpass R S hR hS η))=
      fun η=>F η*(glidePhase α t η*Complex.exp ((2*Real.pi*η*x:ℝ)*Complex.I)):=by
    funext η;unfold F;rw [SchwartzMap.smulLeftCLM_apply_apply (glidePaperSymbol_temperate _ _ _ _),smul_eq_mul];ring
  rw [hE]
  apply F.integrable.mul_bdd (c:=1)
  · exact ((glidePhase_measurable α t).mul (by fun_prop)).aestronglyMeasurable
  · exact ae_of_all _ (fun η=>by rw [norm_mul,glidePhase_norm,Complex.norm_exp];simp)

theorem glideObserve_bandpass (α t s γ κ h R S:ℝ)(hR:0<R)(hS:0<S)
    (I:Finset ℤ)(X:ℤ→ℝ)(x:ℝ):
    glideObserve α t (glideBandpassInput I X h R S hR hS s 0 γ κ) x=
      (h:ℂ)*(∑i∈I,glidePhysicalKernel α t s γ κ R S hR hS (x-X i)):=by
  unfold glideObserve glideWaveFourier
  rw [Real.fourierInv_eq']
  simp only [Real.inner_apply,real_inner_comm,smul_eq_mul,glideBandpassInput_fourier,neg_zero,glideBandpassSumSpectrum_apply]
  have hEq:(fun η=>Complex.exp ((↑(2*Real.pi*(x*η)):ℂ)*Complex.I)*
      (glidePhase α t η*(glidePaperSymbol (-s) 0 (-γ) (-κ) η*((h:ℂ)*(∑i∈I,glideTranslateSymbol (X i) η)*glideBandpass R S hR hS η))))=
      fun η=>(h:ℂ)*∑i∈I,Complex.exp ((2*Real.pi*η*(x-X i):ℝ)*Complex.I)*
        (glidePhase α t η*glidePaperSymbol (-s) 0 (-γ) (-κ) η*glideBandpass R S hR hS η):=by
    funext η
    rw [Finset.mul_sum,Finset.sum_mul,Finset.mul_sum,Finset.mul_sum,Finset.mul_sum]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    unfold glideTranslateSymbol
    rw [← show Complex.exp ((↑(2*Real.pi*(x*η)):ℂ)*Complex.I)*(Complex.exp ((-2*Real.pi*X i*η:ℝ)*Complex.I))=
      Complex.exp ((2*Real.pi*η*(x-X i):ℝ)*Complex.I) by rw [← Complex.exp_add];congr 1;push_cast;ring]
    ring
  -- Explicit pointwise expansion avoids any appeal to stationary phase.
  rw [hEq,integral_const_mul,integral_finsetSum I (fun i _=>glidePhysicalKernel_integrable α t s γ κ R S hR hS (x-X i))]
  rfl

theorem glidePowerAmplitude_even (s γ κ x:ℝ):glidePowerAmplitude s γ κ (-x)=glidePowerAmplitude s γ κ x:=by
  simp only [glidePowerAmplitude,glideJapanese_even,glideLogLevel_even]

theorem glideAngularWeighted_even (s γ κ U V N x:ℝ):
    glideAngularWeighted s γ κ U V N (-x)=glideAngularWeighted s γ κ U V N x:=by
  simp only [glideAngularWeighted,glideAngularAmplitude,glidePowerAmplitude_even,glideAngularCutoff,neg_div,glideCutoff_even]

theorem glideAngularWeighted_zero_low {s γ κ U V N x:ℝ}(hU:0<U)(hV:0<V)(hUV:U≤V)(hx:|x|≤U):
    glideAngularWeighted s γ κ U V N x=0:=by
  unfold glideAngularWeighted glideAngularAmplitude glideAngularCutoff
  rw [glideCutoff_one (by rw [abs_div,abs_of_pos hV,div_le_one hV];exact hx.trans hUV),
      glideCutoff_one (by rwa [abs_div,abs_of_pos hU,div_le_one hU]),sub_self,mul_zero,mul_zero,Complex.ofReal_zero]

theorem glideAngularWeighted_zero_high {s γ κ U V N x:ℝ}(hU:0<U)(hV:0<V)(hUV:U≤V)(hx:2*V≤|x|):
    glideAngularWeighted s γ κ U V N x=0:=by
  unfold glideAngularWeighted glideAngularAmplitude glideAngularCutoff
  rw [glideCutoff_zero (by rwa [abs_div,abs_of_pos hV,le_div_iff₀ hV]),
      glideCutoff_zero (by rw [abs_div,abs_of_pos hU,le_div_iff₀ hU];linarith),sub_self,mul_zero,mul_zero,Complex.ofReal_zero]

theorem glideAngularIntegral_add (α t X s γ κ U V N:ℝ){a b c:ℝ}(ha:0<a)(hab:a≤b)(hbc:b≤c):
    glideAngularIntegral α t X s γ κ U V N a b+glideAngularIntegral α t X s γ κ U V N b c=
      glideAngularIntegral α t X s γ κ U V N a c:=by
  let f:=fun x=>glideAngularWeighted s γ κ U V N x*actualPhaseExp (glideAngularPhase α t X) x
  have hF:ContinuousOn f (Set.Icc a c):=
    (glideAngularWeighted_smooth s γ κ U V N).continuous.continuousOn.mul (actualPhaseExp_continuousOn (glideAngularPhase_continuousOn α t X ha))
  exact intervalIntegral.integral_add_adjacent_intervals ((hF.mono (Set.Icc_subset_Icc le_rfl hbc)).intervalIntegrable_of_Icc hab)
    ((hF.mono (Set.Icc_subset_Icc hab le_rfl)).intervalIntegrable_of_Icc hbc)

theorem glideAngularIntegral_zero_low {α t X s γ κ U V N a b:ℝ}(hU:0<U)(hV:0<V)(hUV:U≤V)(ha:0≤a)(hab:a≤b)(hb:b≤U):
    glideAngularIntegral α t X s γ κ U V N a b=0:=by
  unfold glideAngularIntegral
  rw [← intervalIntegral.integral_zero]
  apply intervalIntegral.integral_congr
  intro x hx
  rw [uIcc_of_le hab] at hx
  dsimp only
  rw [glideAngularWeighted_zero_low hU hV hUV (by rw [abs_of_nonneg (ha.trans hx.1)];exact hx.2.trans hb),zero_mul]

theorem glideAngularIntegral_zero_high {α t X s γ κ U V N a b:ℝ}(hU:0<U)(hV:0<V)(hUV:U≤V)(ha:2*V≤a)(hab:a≤b):
    glideAngularIntegral α t X s γ κ U V N a b=0:=by
  unfold glideAngularIntegral
  rw [← intervalIntegral.integral_zero]
  apply intervalIntegral.integral_congr
  intro x hx
  rw [uIcc_of_le hab] at hx
  dsimp only
  rw [glideAngularWeighted_zero_high hU hV hUV (by rw [abs_of_nonneg (by linarith [hx.1])];exact ha.trans hx.1),zero_mul]

theorem glideAngularIntegral_extend {α t X s γ κ U V N D E:ℝ}(hU:0<U)(hV:0<V)(hUV:U≤V)
    (hD:0<D)(hDU:D≤U)(hEV:2*V≤E):
    glideAngularIntegral α t X s γ κ U V N U (2*V)=glideAngularIntegral α t X s γ κ U V N D E:=by
  have H₁:=glideAngularIntegral_add α t X s γ κ U V N hD hDU (show U≤2*V by linarith)
  have H₂:=glideAngularIntegral_add α t X s γ κ U V N hD (show D≤2*V by linarith) hEV
  rw [glideAngularIntegral_zero_low hU hV hUV hD.le hDU le_rfl,zero_add] at H₁
  rw [glideAngularIntegral_zero_high hU hV hUV le_rfl hEV,add_zero] at H₂
  exact H₁.trans H₂

end
end R532
