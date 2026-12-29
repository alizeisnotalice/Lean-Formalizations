module
public import R532.MixedNecessitySignMeasure
public import R532.MixedNecessityEnvelope
public import R532.Gliding.CubicStageAlgebra

@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset FourierTransform
open scoped Classical ENNReal BigOperators Topology SchwartzMap FourierTransform
noncomputable section
set_option maxHeartbeats 4000000

def mixedNecessityInverse (s γ κ τ:ℝ)(g:GlideSchwartz):GlideSchwartz:=
  SchwartzMap.fourierMultiplierCLM ℂ (glidePaperSymbol (-s) (-γ) (-κ) (-τ)) g

theorem mixedNecessity_inverse_symbol (s γ κ τ η:ℝ):
    (actualMixedWeight s γ κ τ (2*Real.pi*η):ℂ)=glidePaperSymbol (-s) (-γ) (-κ) (-τ) η:=by
  unfold actualMixedWeight glidePaperSymbol actualLogWeight
  congr 1
  have h1:=actualLogLevel_pos 1 (2*Real.pi*η)
  have h2:=actualLogLevel_pos 2 (2*Real.pi*η)
  have h3:=actualLogLevel_pos 3 (2*Real.pi*η)
  rw [Real.rpow_neg h1.le,Real.rpow_neg h2.le,Real.rpow_neg h3.le]
  field_simp [(Real.rpow_pos_of_pos h1 γ).ne',(Real.rpow_pos_of_pos h2 κ).ne',(Real.rpow_pos_of_pos h3 τ).ne']

theorem mixedNecessity_physical_evolution (α s γ κ τ t x:ℝ)(g:GlideSchwartz):
    actualEndpointMultiplier α s γ κ τ t x g=
      glideObserve α t (mixedNecessityInverse s γ κ τ g) x:=by
  let F:=fun ξ:ℝ=>actualFractionalPhysicalRayIntegrand α 1 s γ κ τ t x ξ*actualEndpointFourier g ξ
  have hπ:0<2*Real.pi:=by positivity
  change (∫ξ,F ξ)/(2*(Real.pi:ℂ))=_
  calc
    _=∫η,F ((2*Real.pi)*η):=by
      rw [Measure.integral_comp_mul_left F,abs_of_pos (inv_pos.mpr hπ),Complex.real_smul]
      push_cast
      ring
    _=glideObserve α t (mixedNecessityInverse s γ κ τ g) x:=by
      unfold glideObserve glideWaveFourier
      rw [Real.fourierInv_eq']
      simp only [Real.inner_apply,smul_eq_mul]
      apply integral_congr_ae
      exact ae_of_all _ (fun η=>by
        unfold F actualFractionalPhysicalRayIntegrand actualEndpointFourier actualPhaseExp
        dsimp only
        rw [show (2*Real.pi*η)/(2*Real.pi)=η by field_simp]
        change ((actualMixedWeight s γ κ τ (2*Real.pi*η):ℂ)*_)*_ =_
        rw [mixedNecessity_inverse_symbol]
        unfold mixedNecessityInverse
        rw [SchwartzMap.fourierMultiplierCLM_apply,fourier_fourierInv_eq,SchwartzMap.smulLeftCLM_apply_apply (glidePaperSymbol_temperate _ _ _ _),smul_eq_mul]
        have HP:Complex.exp ((↑(1*x*(2*Real.pi*η)+t*|2*Real.pi*η|^α):ℂ)*Complex.I)
           =Complex.exp ((↑(2*Real.pi*(η*x)):ℂ)*Complex.I)*glidePhase α t η:=by
          unfold glidePhase
          rw [←Complex.exp_add]
          congr 1
          push_cast
          ring
        rw [HP]
        ring)

theorem mixedNecessity_physical_continuous (α s γ κ τ t:ℝ)(g:GlideSchwartz):
    Continuous (fun x=>actualEndpointMultiplier α s γ κ τ t x g):=by
  simp_rw [mixedNecessity_physical_evolution]
  exact glideObserve_continuous α t (mixedNecessityInverse s γ κ τ g)

def mixedNecessitySignedInput {ι:Type*}[Fintype ι](g:GlideSchwartz)(Y:ι→ℝ)(b:ι→Bool):GlideSchwartz:=
  ∑i,mixedNecessitySign (b i) • g.compSubConstCLM ℂ (Y i)

theorem mixedNecessity_signed_evolution {ι:Type*}[Fintype ι](g:GlideSchwartz)(Y:ι→ℝ)(b:ι→Bool)(α s γ κ τ t x:ℝ):
    actualEndpointMultiplier α s γ κ τ t x (mixedNecessitySignedInput g Y b)=
      mixedNecessityResponse (fun i=>actualEndpointMultiplier α s γ κ τ t (x-Y i) g) b:=by
  rw [mixedNecessity_physical_evolution]
  unfold mixedNecessitySignedInput mixedNecessityResponse mixedNecessityInverse
  rw [map_sum,cubicObserve_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [map_smul,glideObserve_smul]
  congr 1
  change glideObserve α t (mixedNecessityInverse s γ κ τ (g.compSubConstCLM ℂ (Y i))) x = _
  rw [←mixedNecessity_physical_evolution,actualMixedInput_translate_evolution]

theorem mixedNecessity_signed_envelope {ι:Type*}[Fintype ι](g:GlideSchwartz)(Y:ι→ℝ)(b:ι→Bool)
    {r M:ℝ}(hM:0≤M)(h:∀x,‖g x‖≤M*mixedNecessityCauchy r 0 x)(x:ℝ):
    ‖mixedNecessitySignedInput g Y b x‖≤M*mixedNecessityEnvelope Y r x:=by
  unfold mixedNecessitySignedInput mixedNecessityEnvelope
  rw [SchwartzMap.sum_apply,Finset.mul_sum]
  refine (norm_sum_le _ _).trans ?_
  apply Finset.sum_le_sum
  intro i hi
  rw [SchwartzMap.smul_apply,norm_smul,mixedNecessitySign_norm,one_mul,SchwartzMap.compSubConstCLM_apply]
  simpa [mixedNecessityCauchy] using h (x-Y i)

theorem mixedNecessity_signed_witness {ι:Type*}[Fintype ι][DecidableEq ι](g:GlideSchwartz)(Y:ι→ℝ)
    {r M:ℝ}(hr:0<r)(hM:0<M)(hSep : ∀ i j, i ≠ j → r ≤ |Y i - Y j|)
    (hEnv:∀x,‖g x‖≤M*mixedNecessityCauchy r 0 x)
    {p:ℝ≥0∞}(hp:1≤p)(α s γ κ τ:ℝ)(t:ℚ)(ht:|(t:ℝ)|≤1)
    {E:Set ℝ}(hE:MeasurableSet E)(hEfin:volume E<⊤)(L:ℝ)
    (hHit:∀x∈E,∃i,L≤‖actualEndpointMultiplier α s γ κ τ t (x-Y i) g‖):
    ∃f:GlideSchwartz,∃G:Set ℝ,MeasurableSet G ∧ G⊆E ∧
      volume.real E≤2*volume.real G ∧
      (eLpNorm f p volume).toReal≤8*M*((Fintype.card ι:ℝ)*r*(∫x:ℝ,(1+x^2)⁻¹))^((1/p).toReal) ∧
      ∀x∈G,ENNReal.ofReal L≤actualEndpointMaximal α s γ κ τ f x:=by
  let v:=fun i x=>actualEndpointMultiplier α s γ κ τ t (x-Y i) g
  have hv:∀i,Continuous (v i):=fun i=>(mixedNecessity_physical_continuous α s γ κ τ t g).comp (continuous_id.sub continuous_const)
  obtain ⟨b,G,hG,hSub,hmeasure,hResp⟩:=mixedNecessitySign_choose hE hEfin v hv L hHit
  let f:=mixedNecessitySignedInput g Y b
  refine ⟨f,G,hG,hSub,hmeasure,
    mixedNecessityEnvelope_norm Y hr hM hSep hp f (mixedNecessity_signed_envelope g Y b hM.le hEnv),?_⟩
  intro x hx
  refine (ENNReal.ofReal_le_ofReal (hResp x hx)).trans ?_
  change ENNReal.ofReal ‖mixedNecessityResponse (fun i=>actualEndpointMultiplier α s γ κ τ t (x-Y i) g) b‖≤_
  rw [←mixedNecessity_signed_evolution,←actualEndpointTime_eq ht]
  exact le_iSup (fun u:ℚ=>ENNReal.ofReal ‖actualEndpointMultiplier α s γ κ τ (actualEndpointTime ↑u) x f‖) t

end
end R532
