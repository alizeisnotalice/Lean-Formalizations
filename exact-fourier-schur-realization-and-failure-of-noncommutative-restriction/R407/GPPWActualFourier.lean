module

public import R407.GPPWResolventBounds
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.Complex.Hadamard
public import R407.ActualBlockCoefficient
public import Mathlib.Analysis.Normed.Module.Completion
public import Mathlib.Analysis.Normed.Group.HomCompletion
public import Mathlib.Data.Prod.Lex

/-! ## R407.GPPWResolventEnergy -/

@[expose] public section
namespace R407
open MeasureTheory intervalIntegral Set
noncomputable section

def gppwEnergy (p:ℝ) (z:ℂ) : ℝ :=
  ∫ θ in (0:ℝ)..Real.pi, ‖gppwResolvent z θ‖^p*gppwWeight θ
lemma gppwEnergy_integrand_cont {p:ℝ} (hp:0<p) {z:ℂ} (hz:‖z‖<1):
    Continuous (fun θ:ℝ=>‖gppwResolvent z θ‖^p*gppwWeight θ) := by
  have hR : Continuous (gppwResolvent z) := by
    unfold gppwResolvent
    apply continuous_const.div _ (gppwDen_ne hz)
    unfold gppwDen
    fun_prop
  exact ((Real.continuous_rpow_const hp.le).comp hR.norm).mul gppwWeight_cont
lemma gppwEnergy_nonneg {p:ℝ} {z:ℂ} : 0≤gppwEnergy p z := by
  apply intervalIntegral.integral_nonneg Real.pi_pos.le
  intro θ hθ
  exact mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (gppwWeight_nonneg _)
lemma gppw_real_z_norm {ε:ℝ} (he:0<ε) (he2:ε<1/2) : ‖((1-ε:ℝ):ℂ)‖<1 := by
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by linarith)]
  linarith
lemma gppw_imag_z_norm {ε:ℝ} (he:0<ε) (he2:ε<1/2) : ‖Complex.I*((1-ε:ℝ):ℂ)‖<1 := by
  rw [norm_mul,Complex.norm_I,one_mul]
  exact gppw_real_z_norm he he2

lemma gppw_tail_integral {a b s:ℝ} (ha:0<a) (hab:a≤b) (hs: s < -1):
    (∫ t in a..b,t^s) ≤ a^(s+1)/(-(s+1)) := by
  rw [integral_rpow (Or.inr ⟨by linarith,by rw [uIcc_of_le hab]; exact fun h=>not_le.mpr ha h.1⟩)]
  have hden : 0 < -(s+1) := by linarith
  rw [show (b^(s+1)-a^(s+1))/(s+1) = (a^(s+1)-b^(s+1))/(-(s+1)) by rw [div_neg,←neg_div,neg_sub]]
  exact div_le_div_of_nonneg_right (by linarith [Real.rpow_nonneg (ha.le.trans hab) (s+1)]) hden.le

lemma gppw_real_model_power {p x:ℝ}(hx:0<x):
    (16/x^2)^p*x^2=(16:ℝ)^p*x^(2-2*p):=by
  rw [Real.div_rpow (by norm_num) (sq_nonneg x)]
  have hh:(x^2)^p=x^(2*p):=by rw [←Real.rpow_two x,←Real.rpow_mul hx.le]
  rw [hh,div_eq_mul_inv,←Real.rpow_neg hx.le,mul_assoc,←Real.rpow_two x,←Real.rpow_add hx]
  congr 1
  ring

lemma gppw_real_lower_model {p ε:ℝ}(he:0<ε):
    (ε-ε/2)*((1/(3*ε^2))^p*(ε^2/64))=(3:ℝ)^(-p)/128*ε^(3-2*p):=by
  have hh:(ε^2)^p=ε^(2*p):=by rw [←Real.rpow_two ε,←Real.rpow_mul he.le]
  rw [Real.div_rpow (by norm_num) (by positivity),Real.one_rpow,Real.mul_rpow (by norm_num) (sq_nonneg ε),hh,
    one_div,mul_inv,←Real.rpow_neg (by norm_num:0≤(3:ℝ)),←Real.rpow_neg he.le]
  calc
    _=((3:ℝ)^(-p)/128)*(ε^3*ε^(-(2*p))):=by ring
    _=_:=by rw [←Real.rpow_natCast ε 3,←Real.rpow_add he];congr 1 <;> ring

lemma gppw_imag_lower_model {p ε:ℝ}(he:0<ε):
    ε*((1/(4*ε))^p*(1/16))=(4:ℝ)^(-p)/16*ε^(1-p):=by
  rw [Real.div_rpow (by norm_num) (by positivity),Real.one_rpow,Real.mul_rpow (by norm_num) he.le,
    one_div,mul_inv,←Real.rpow_neg (by norm_num:0≤(4:ℝ)),←Real.rpow_neg he.le]
  calc
    _=((4:ℝ)^(-p)/16)*(ε*ε^(-p)):=by ring
    _=((4:ℝ)^(-p)/16)*(ε^(1:ℝ)*ε^(-p)):=by rw [Real.rpow_one]
    _=_:=by rw [←Real.rpow_add he];congr 1 <;> ring

lemma gppw_real_energy_upper {p ε:ℝ} (hp:3/2<p) (he:0<ε) (he2:ε<1/2):
    gppwEnergy p ((1-ε:ℝ):ℂ) ≤ ((16:ℝ)^p/(2*p-3))*ε^(3-2*p) := by
  have hp0 : 0<p := by linarith
  have hI := (gppwEnergy_integrand_cont hp0 (gppw_real_z_norm he he2)).intervalIntegrable (μ:=volume) 0 Real.pi
  have hG : IntervalIntegrable (fun θ:ℝ=>(16:ℝ)^p*(ε+θ)^(2-2*p)) volume 0 Real.pi := by
    apply ContinuousOn.intervalIntegrable
    apply continuousOn_const.mul
    apply ((continuous_const.add continuous_id : Continuous (fun θ:ℝ=>ε+θ)).continuousOn).rpow_const
    · intro θ hθ
      rw [uIcc_of_le Real.pi_pos.le] at hθ
      left
      change ε+θ ≠ 0
      exact (add_pos_of_pos_of_nonneg he hθ.1).ne'
  calc
    _ ≤ ∫ θ in (0:ℝ)..Real.pi,(16:ℝ)^p*(ε+θ)^(2-2*p) := by
      apply intervalIntegral.integral_mono_on Real.pi_pos.le hI hG
      intro θ hθ
      have hnorm:=gppw_realResolvent_upper he he2 hθ
      have hx:0<ε+θ:=by linarith [hθ.1]
      have hw : gppwWeight θ ≤ (ε+θ)^2 := by
        exact (gppwWeight_le_sq θ).trans ((sq_le_sq₀ hθ.1 (by linarith [hθ.1])).mpr (by linarith))
      have hr := Real.rpow_le_rpow (norm_nonneg _) hnorm hp0.le
      calc
        _ ≤ (16/(ε+θ)^2)^p*(ε+θ)^2 := mul_le_mul hr hw (gppwWeight_nonneg _) (Real.rpow_nonneg (div_nonneg (by norm_num) (sq_nonneg (ε+θ))) _)
        _ = _ := gppw_real_model_power (by linarith [hθ.1])
    _ = (16:ℝ)^p * ∫ t in ε..(Real.pi+ε),t^(2-2*p) := by
      rw [intervalIntegral.integral_const_mul]
      congr 1
      simpa [add_comm] using intervalIntegral.integral_comp_add_right (f:=fun x:ℝ=>x^(2-2*p)) (a:=0) (b:=Real.pi) ε
    _ ≤ _ := by
      have h:=gppw_tail_integral he (show ε≤Real.pi+ε by linarith [Real.pi_pos]) (show 2-2*p < -1 by linarith)
      have hh:=mul_le_mul_of_nonneg_left h (Real.rpow_nonneg (by norm_num:0≤(16:ℝ)) p)
      rw [show 2-2*p+1=3-2*p by ring,show -(3-2*p)=2*p-3 by ring] at hh
      convert hh using 1 <;> ring

lemma gppw_real_energy_lower {p ε:ℝ} (hp:0<p) (he:0<ε) (he2:ε<1/2) :
    (3:ℝ)^(-p)/128*ε^(3-2*p) ≤ gppwEnergy p ((1-ε:ℝ):ℂ) := by
  have hI := (gppwEnergy_integrand_cont hp (gppw_real_z_norm he he2)).intervalIntegrable (μ:=volume) 0 Real.pi
  have hmono : (∫ θ in (ε/2)..ε,‖gppwResolvent ((1-ε:ℝ):ℂ) θ‖^p*gppwWeight θ) ≤
      gppwEnergy p ((1-ε:ℝ):ℂ) := by
    apply intervalIntegral.integral_mono_interval (by linarith) (by linarith) (by linarith [Real.pi_gt_three])
    · exact Filter.Eventually.of_forall (fun θ=>mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (gppwWeight_nonneg _))
    · exact hI
  apply le_trans _ hmono
  have hbound : ∀ θ∈Icc (ε/2) ε,
      (1/(3*ε^2))^p*(ε^2/64)≤‖gppwResolvent ((1-ε:ℝ):ℂ) θ‖^p*gppwWeight θ := by
    intro θ hθ
    have hnorm:=gppw_realResolvent_lower he he2 hθ
    have hw:=gppwWeight_lower_sq (show 0≤θ by linarith [hθ.1]) (show θ≤Real.pi/2 by linarith [hθ.2,Real.pi_gt_three])
    have hsq:= (sq_le_sq₀ (show 0≤ε/2 by positivity) (show 0≤θ by linarith [hθ.1])).mpr hθ.1
    exact mul_le_mul (Real.rpow_le_rpow (by positivity) hnorm hp.le)
      (by linarith : ε^2/64≤gppwWeight θ) (by positivity) (Real.rpow_nonneg (norm_nonneg _) _)
  have hM := intervalIntegral.integral_mono_on (show ε/2≤ε by linarith)
    (continuous_const.intervalIntegrable (μ:=volume) (ε/2) ε)
    ((gppwEnergy_integrand_cont hp (gppw_real_z_norm he he2)).intervalIntegrable (μ:=volume) _ _) hbound
  rw [intervalIntegral.integral_const] at hM
  apply le_trans _ hM
  rw [←gppw_real_lower_model (p:=p) he]
  simp only [smul_eq_mul]
  exact le_rfl

lemma gppw_imag_energy_upper {p ε:ℝ} (hp:1<p) (he:0<ε) (he2:ε<1/2):
    gppwEnergy p (Complex.I*((1-ε:ℝ):ℂ)) ≤ (2*(8:ℝ)^p/(p-1))*ε^(1-p) := by
  have hp0 : 0<p := by linarith
  have hI := (gppwEnergy_integrand_cont hp0 (gppw_imag_z_norm he he2)).intervalIntegrable (μ:=volume) 0 Real.pi
  have hGc : Continuous (fun θ:ℝ=>(8:ℝ)^p*(ε+|θ-Real.pi/2|)^(-p)) := by
    apply continuous_const.mul
    exact (continuous_const.add ((continuous_id.sub continuous_const).abs)).rpow_const
      (fun θ=>Or.inl (show ε+|θ-Real.pi/2|≠0 from (add_pos_of_pos_of_nonneg he (abs_nonneg _)).ne'))
  calc
    _ ≤ ∫ θ in (0:ℝ)..Real.pi,(8:ℝ)^p*(ε+|θ-Real.pi/2|)^(-p) := by
      apply intervalIntegral.integral_mono_on Real.pi_pos.le hI (hGc.intervalIntegrable (μ:=volume) _ _)
      intro θ hθ
      have hn:=gppw_imagResolvent_upper he he2 hθ
      calc
        _ ≤ (8/(ε+|θ-Real.pi/2|))^p*1 := mul_le_mul
          (Real.rpow_le_rpow (norm_nonneg _) hn hp0.le) (gppwWeight_le_one _)
          (gppwWeight_nonneg _) (Real.rpow_nonneg (by positivity) _)
        _ = _ := by
          rw [mul_one,Real.div_rpow (by norm_num) (by positivity),Real.rpow_neg (by positivity),div_eq_mul_inv]
    _ = (8:ℝ)^p*(2*∫ t in ε..(ε+Real.pi/2),t^(-p)) := by
      rw [intervalIntegral.integral_const_mul]
      congr 1
      have hcont : Continuous (fun θ:ℝ=>(ε+|θ-Real.pi/2|)^(-p)) :=
        (continuous_const.add ((continuous_id.sub continuous_const).abs)).rpow_const
          (fun θ=>Or.inl (show ε+|θ-Real.pi/2|≠0 from (add_pos_of_pos_of_nonneg he (abs_nonneg _)).ne'))
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (hcont.intervalIntegrable (μ:=volume) 0 (Real.pi/2)) (hcont.intervalIntegrable (μ:=volume) (Real.pi/2) Real.pi)]
      have hleft : (∫ θ in (0:ℝ)..(Real.pi/2),(ε+|θ-Real.pi/2|)^(-p)) =
          ∫ θ in (0:ℝ)..(Real.pi/2),((ε+Real.pi/2)-θ)^(-p) := by
        apply intervalIntegral.integral_congr
        intro θ hθ
        rw [uIcc_of_le (by linarith [Real.pi_pos])] at hθ
        change (ε+|θ-Real.pi/2|)^(-p)=((ε+Real.pi/2)-θ)^(-p)
        rw [abs_of_nonpos (by linarith [hθ.2])]
        congr 1
        ring
      have hright : (∫ θ in (Real.pi/2)..Real.pi,(ε+|θ-Real.pi/2|)^(-p)) =
          ∫ θ in (Real.pi/2)..Real.pi,(θ-(Real.pi/2-ε))^(-p) := by
        apply intervalIntegral.integral_congr
        intro θ hθ
        rw [uIcc_of_le (by linarith [Real.pi_pos])] at hθ
        change (ε+|θ-Real.pi/2|)^(-p)=(θ-(Real.pi/2-ε))^(-p)
        rw [abs_of_nonneg (by linarith [hθ.1])]
        congr 1
        ring
      have hL:(∫θ in (0:ℝ)..(Real.pi/2),(ε+Real.pi/2-θ)^(-p))=
          ∫t in (ε+Real.pi/2-Real.pi/2)..(ε+Real.pi/2-0),t^(-p):=
        intervalIntegral.integral_comp_sub_left (f:=fun t:ℝ=>t^(-p)) (a:=0) (b:=Real.pi/2) (ε+Real.pi/2)
      have hR:(∫θ in (Real.pi/2)..Real.pi,(θ-(Real.pi/2-ε))^(-p))=
          ∫t in (Real.pi/2-(Real.pi/2-ε))..(Real.pi-(Real.pi/2-ε)),t^(-p):=
        intervalIntegral.integral_comp_sub_right (f:=fun t:ℝ=>t^(-p)) (a:=Real.pi/2) (b:=Real.pi) (Real.pi/2-ε)
      rw [hleft,hright,hL,hR]
      rw [show ε+Real.pi/2-Real.pi/2=ε by ring,sub_zero,
        show Real.pi/2-(Real.pi/2-ε)=ε by ring,
        show Real.pi-(Real.pi/2-ε)=ε+Real.pi/2 by ring]
      ring
    _ ≤ _ := by
      have h:=gppw_tail_integral he (show ε≤ε+Real.pi/2 by linarith [Real.pi_pos]) (show -p < -1 by linarith)
      have hh := mul_le_mul_of_nonneg_left h (show 0≤2*(8:ℝ)^p by positivity)
      rw [show -p+1=1-p by ring,show -(1-p)=p-1 by ring] at hh
      convert hh using 1 <;> ring

lemma gppw_imag_energy_lower {p ε:ℝ} (hp:0<p) (he:0<ε) (he2:ε<1/2):
    (4:ℝ)^(-p)/16*ε^(1-p) ≤ gppwEnergy p (Complex.I*((1-ε:ℝ):ℂ)) := by
  have hI := (gppwEnergy_integrand_cont hp (gppw_imag_z_norm he he2)).intervalIntegrable (μ:=volume) 0 Real.pi
  have hmono : (∫ θ in (Real.pi/2)..(Real.pi/2+ε),‖gppwResolvent (Complex.I*((1-ε:ℝ):ℂ)) θ‖^p*gppwWeight θ) ≤
      gppwEnergy p (Complex.I*((1-ε:ℝ):ℂ)) := by
    apply intervalIntegral.integral_mono_interval (by linarith [Real.pi_pos]) (by linarith) (by linarith [Real.pi_gt_three])
    · exact Filter.Eventually.of_forall (fun θ=>mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (gppwWeight_nonneg _))
    · exact hI
  apply le_trans _ hmono
  have hbound : ∀ θ∈Icc (Real.pi/2) (Real.pi/2+ε),
      (1/(4*ε))^p*(1/16)≤‖gppwResolvent (Complex.I*((1-ε:ℝ):ℂ)) θ‖^p*gppwWeight θ := by
    intro θ hθ
    exact mul_le_mul (Real.rpow_le_rpow (by positivity) (gppw_imagResolvent_lower he he2 hθ) hp.le)
      (gppwWeight_center_lower he he2 hθ) (by norm_num) (Real.rpow_nonneg (norm_nonneg _) _)
  have hM:=intervalIntegral.integral_mono_on (show Real.pi/2≤Real.pi/2+ε by linarith)
    (continuous_const.intervalIntegrable (μ:=volume) (Real.pi/2) (Real.pi/2+ε))
    ((gppwEnergy_integrand_cont hp (gppw_imag_z_norm he he2)).intervalIntegrable (μ:=volume) _ _) hbound
  rw [intervalIntegral.integral_const] at hM
  apply le_trans _ hM
  rw [←gppw_imag_lower_model (p:=p) he]
  simp only [smul_eq_mul]
  rw [show Real.pi/2+ε-Real.pi/2=ε by ring]

end
end R407

end

/-! ## R407.GPPWSpectralMoments -/

@[expose] public section
namespace R407
open scoped BigOperators InnerProductSpace
open MeasureTheory Polynomial Filter Topology
noncomputable section

def gppwSpectrumInterval : Set ℝ := Set.Icc (-4) 4
instance : CompactSpace gppwSpectrumInterval := isCompact_iff_compactSpace.mp isCompact_Icc
lemma gppw_spectrum_subset : spectrum ℝ gppwAdjacency ⊆ gppwSpectrumInterval := by
  intro x hx
  have ho : ‖(1:GPPWOp)‖≤1 := ContinuousLinearMap.opNorm_le_bound _ (by norm_num) (by intro x; simp)
  have h := spectrum.norm_le_norm_mul_of_mem hx
  have h' : ‖x‖≤4 := h.trans (by nlinarith [mul_nonneg (norm_nonneg gppwAdjacency) (sub_nonneg.mpr ho),gppw_adj_norm_le])
  rw [Real.norm_eq_abs,abs_le] at h'
  exact h'

def gppwCFC : C(gppwSpectrumInterval,ℝ) →⋆ₐ[ℝ] GPPWOp :=
  cfcHomSuperset (show IsSelfAdjoint gppwAdjacency from gppw_adjacency_star) gppw_spectrum_subset

lemma gppwCFC_cont : Continuous gppwCFC := cfcHomSuperset_continuous _ _
lemma gppwCFC_polynomial (q:ℝ[X]) :
    gppwCFC (Polynomial.toContinuousMapOnAlgHom gppwSpectrumInterval q) =
      aeval gppwAdjacency q := by
  rw [← cfc_polynomial q gppwAdjacency (show IsSelfAdjoint gppwAdjacency from gppw_adjacency_star),cfc_apply _ _ (show IsSelfAdjoint gppwAdjacency from gppw_adjacency_star) q.continuous.continuousOn]
  rfl

def gppwTraceLinear : GPPWOp →ₗ[ℝ] ℝ where
  toFun A := (groupVectorTrace A).re
  map_add' A B := by
    unfold groupVectorTrace
    simp [inner_add_right]
  map_smul' c A := by
    unfold groupVectorTrace
    rw [_root_.smul_apply]
    change (⟪(deltaIdentity : GroupHilbert FreeRankTwo),(c:ℂ) • A deltaIdentity⟫_ℂ).re = c*(⟪(deltaIdentity : GroupHilbert FreeRankTwo), A deltaIdentity⟫_ℂ).re
    rw [inner_smul_right,Complex.mul_re]
    simp

lemma gppwTrace_cont : Continuous gppwTraceLinear := by
  change Continuous (fun A:GPPWOp => (groupVectorTrace A).re)
  unfold groupVectorTrace
  exact Complex.continuous_re.comp (continuous_const.inner
    ((ContinuousLinearMap.apply ℂ (GroupHilbert FreeRankTwo) deltaIdentity).continuous))

def gppwIntLinear (μ:Measure gppwSpectrumInterval) [IsFiniteMeasure μ] :
    C(gppwSpectrumInterval,ℝ) →ₗ[ℝ] ℝ where
  toFun f := ∫ x,f x ∂μ
  map_add' f g := by
    exact integral_add
      (f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  map_smul' c f := integral_smul c (fun x=>f x)

def gppwIntCLM (μ:Measure gppwSpectrumInterval) [IsFiniteMeasure μ] :
    C(gppwSpectrumInterval,ℝ) →L[ℝ] ℝ :=
  (gppwIntLinear μ).mkContinuous (μ.real Set.univ) (fun f=>by
    change ‖∫ x,f x ∂μ‖≤_
    rw [mul_comm]
    exact norm_integral_le_of_norm_le_const (Eventually.of_forall (ContinuousMap.norm_coe_le_norm f)))

/-- Moment identification for genuine CFC of the actual adjacency operator.
The scalar measure hypothesis will be discharged by the explicit Kesten density. -/
theorem gppw_trace_from_moments
    (μ:Measure gppwSpectrumInterval) [IsFiniteMeasure μ]
    (hm:∀ n:ℕ, (∫ x,(gppwQ n).eval (x:ℝ) ∂μ) = if n=0 then 1 else 0)
    (f:C(gppwSpectrumInterval,ℝ)) :
    (groupVectorTrace (gppwCFC f)).re = ∫ x,f x ∂μ := by
  let T : C(gppwSpectrumInterval,ℝ) →ₗ[ℝ] ℝ :=
    gppwTraceLinear.comp gppwCFC.toAlgHom.toLinearMap-gppwIntLinear μ
  let A := Polynomial.toContinuousMapOnAlgHom gppwSpectrumInterval
  let U := T.comp A.toLinearMap
  have hQ (n:ℕ):gppwQ n ∈ LinearMap.ker U := by
    change (groupVectorTrace (gppwCFC (A (gppwQ n)))).re - (∫ x,(gppwQ n).eval (x:ℝ) ∂μ)=0
    rw [gppwCFC_polynomial,gppwQ_aeval,gppwRadial_trace,hm]
    split_ifs <;> norm_num
  have hker : Submodule.span ℝ (Set.range gppwQ) ≤ LinearMap.ker U :=
    Submodule.span_le.mpr (by rintro _ ⟨n,rfl⟩; exact hQ n)
  rw [gppwQ_span] at hker
  have hc : IsClosed {f:C(gppwSpectrumInterval,ℝ)| T f=0} := by
    apply isClosed_eq _ continuous_const
    change Continuous (fun f:C(gppwSpectrumInterval,ℝ) =>
      gppwTraceLinear (gppwCFC f) - gppwIntCLM μ f)
    exact (gppwTrace_cont.comp gppwCFC_cont).sub (gppwIntCLM μ).continuous
  have hpoly : (polynomialFunctions gppwSpectrumInterval : Set C(gppwSpectrumInterval,ℝ)) ⊆
      {f:C(gppwSpectrumInterval,ℝ)| T f=0} := by
    rintro x ⟨q,hq,rfl⟩
    exact hker (show q ∈ (⊤:Submodule ℝ ℝ[X]) from trivial)
  have hd := closure_minimal hpoly hc
  have hf : f∈closure (polynomialFunctions gppwSpectrumInterval : Set C(gppwSpectrumInterval,ℝ)) := by
    change f ∈ (polynomialFunctions gppwSpectrumInterval).topologicalClosure
    rw [polynomialFunctions.topologicalClosure]
    trivial
  have hh:=hd hf
  exact sub_eq_zero.mp hh

-- Auxiliary axiom audit in scripts/auxiliary.json
end
end R407

end

/-! ## R407.GPPWKestenMeasure -/

@[expose] public section
namespace R407
open MeasureTheory Filter Topology Polynomial
open scoped ENNReal
noncomputable section

def gppwAngle (θ:ℝ) : gppwSpectrumInterval :=
  ⟨2*gppwSqrt*Real.cos θ,by
    change -4≤2*gppwSqrt*Real.cos θ ∧ 2*gppwSqrt*Real.cos θ≤4
    constructor
    · have h := mul_le_mul_of_nonneg_left (Real.neg_one_le_cos θ) (show 0≤2*gppwSqrt from mul_nonneg (by norm_num) gppwSqrt_pos.le)
      linarith [gppwSqrt_le_two]
    · have h := mul_le_mul_of_nonneg_left (Real.cos_le_one θ) (show 0≤2*gppwSqrt from mul_nonneg (by norm_num) gppwSqrt_pos.le)
      linarith [gppwSqrt_le_two]⟩
lemma gppwAngle_cont : Continuous gppwAngle := by
  apply Continuous.subtype_mk
  fun_prop

def gppwRawMeasure : Measure ℝ := (volume.restrict (Set.Ioc 0 Real.pi)).withDensity
  (fun θ=>ENNReal.ofReal (gppwWeight θ))
lemma gppwRawMeasure_le : gppwRawMeasure ≤ volume.restrict (Set.Ioc 0 Real.pi) := by
  unfold gppwRawMeasure
  calc
    _ ≤ (volume.restrict (Set.Ioc 0 Real.pi)).withDensity (fun _=>1) := ?_
    _ = _ := withDensity_one
  apply withDensity_mono
  exact Eventually.of_forall (fun θ=>by simpa using ENNReal.ofReal_le_ofReal (gppwWeight_le_one θ))
instance : IsFiniteMeasure gppwRawMeasure := by
  constructor
  exact lt_of_le_of_lt (gppwRawMeasure_le _) (measure_lt_top _ _)

def gppwKestenMeasure : Measure gppwSpectrumInterval :=
  ENNReal.ofReal (1/gppwWeightMass) • Measure.map gppwAngle gppwRawMeasure
instance : IsFiniteMeasure gppwKestenMeasure := by
  unfold gppwKestenMeasure
  constructor
  rw [Measure.smul_apply,smul_eq_mul,Measure.map_apply gppwAngle_cont.measurable MeasurableSet.univ]
  simp only [Set.preimage_univ]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)

lemma gppwKesten_integral (f:C(gppwSpectrumInterval,ℝ)) :
    (∫ x,f x ∂gppwKestenMeasure) =
      (∫ θ in (0:ℝ)..Real.pi,f (gppwAngle θ)*gppwWeight θ)/gppwWeightMass := by
  unfold gppwKestenMeasure
  rw [integral_smul_measure,ENNReal.toReal_ofReal (by have := gppwWeightMass_pos; positivity),
    integral_map gppwAngle_cont.measurable.aemeasurable f.continuous.aestronglyMeasurable]
  unfold gppwRawMeasure
  rw [integral_withDensity_eq_integral_toReal_smul
    (gppwWeight_cont.measurable.ennreal_ofReal) (Eventually.of_forall (fun θ => ENNReal.ofReal_lt_top)) ]
  simp only [ENNReal.toReal_ofReal (gppwWeight_nonneg _),smul_eq_mul]
  rw [intervalIntegral.integral_of_le Real.pi_pos.le,div_eq_mul_inv]
  have h : (∫ x in Set.Ioc 0 Real.pi,gppwWeight x*f (gppwAngle x)) =
    ∫ θ in Set.Ioc 0 Real.pi,f (gppwAngle θ)*gppwWeight θ := by
    apply integral_congr_ae
    exact Eventually.of_forall (fun _=>mul_comm _ _)
  rw [h]
  ring

lemma gppwKesten_moments (n:ℕ) :
    (∫ x,(gppwQ n).eval (x:ℝ) ∂gppwKestenMeasure) = if n=0 then 1 else 0 := by
  change (∫ x,(Polynomial.toContinuousMapOnAlgHom gppwSpectrumInterval (gppwQ n)) x ∂gppwKestenMeasure) = _
  rw [gppwKesten_integral]
  have h (θ:ℝ):
      (Polynomial.toContinuousMapOnAlgHom gppwSpectrumInterval (gppwQ n)) (gppwAngle θ)*gppwWeight θ =
      gppwSqrt^n*(gppwP n (Real.cos θ)*gppwWeight θ) := by
    change (gppwQ n).eval (2*gppwSqrt*Real.cos θ)*gppwWeight θ=_
    unfold gppwP
    field_simp [gppwSqrt_pos.ne']
  simp_rw [h]
  rw [intervalIntegral.integral_const_mul,gppwP_weight_moment]
  split_ifs with hn
  · subst n
    simp [gppwWeightMass_pos.ne']
  · simp

/-- Actual group trace of every real continuous spectral function,
identified against the explicitly constructed Kesten probability measure. -/
theorem gppw_actual_kesten (f:C(gppwSpectrumInterval,ℝ)) :
    (groupVectorTrace (gppwCFC f)).re =
      (∫ θ in (0:ℝ)..Real.pi,f (gppwAngle θ)*gppwWeight θ)/gppwWeightMass := by
  rw [gppw_trace_from_moments gppwKestenMeasure gppwKesten_moments,gppwKesten_integral]

-- Auxiliary axiom audit in scripts/auxiliary.json
end
end R407

end

/-! ## R407.GPPWRadialLp -/

@[expose] public section
namespace R407
open scoped BigOperators InnerProductSpace
open MeasureTheory Finset Polynomial
noncomputable section

def gppwSeriesCoeffs (N:ℕ) (z:ℂ) : FreeRankTwo→₀ℂ :=
  ∑ n∈Finset.range N, (z^n/(gppwSqrt:ℂ)^n) • gppwRadialCoeffs n
def gppwSeriesEval (N:ℕ) (z:ℂ) (x:ℝ) : ℂ :=
  ∑ n∈Finset.range N, (z^n/(gppwSqrt:ℂ)^n)*(((gppwQ n).eval x : ℝ) : ℂ)
def gppwSeriesRe (N:ℕ) (z:ℂ) : ℝ[X] :=
  ∑ n∈Finset.range N,C ((z^n/(gppwSqrt:ℂ)^n).re)*gppwQ n
def gppwSeriesIm (N:ℕ) (z:ℂ) : ℝ[X] :=
  ∑ n∈Finset.range N,C ((z^n/(gppwSqrt:ℂ)^n).im)*gppwQ n

lemma gppwSeriesEval_re (N:ℕ) (z:ℂ) (x:ℝ) :
    (gppwSeriesEval N z x).re=(gppwSeriesRe N z).eval x := by
  simp [gppwSeriesEval,gppwSeriesRe,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    ← Complex.reCLM_apply,map_sum,eval_finsetSum]
  simp [Complex.reCLM_apply,Complex.mul_re]
lemma gppwSeriesEval_im (N:ℕ) (z:ℂ) (x:ℝ) :
    (gppwSeriesEval N z x).im=(gppwSeriesIm N z).eval x := by
  simp [gppwSeriesEval,gppwSeriesIm,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
    ← Complex.imCLM_apply,map_sum,eval_finsetSum]
  simp [Complex.imCLM_apply,Complex.mul_im]

lemma gppwFourier_sum {I:Type*} (S:Finset I) (f:I→FreeRankTwo→₀ℂ) :
    fourierCoefficients (freePhaseSymbol Complex.I) (∑ i∈S,f i) =
    ∑ i∈S,fourierCoefficients (freePhaseSymbol Complex.I) (f i) := by
  ext t
  simp [fourierCoefficients_apply,Finsupp.finsetSum_apply,Finset.mul_sum]
lemma gppwFourier_smul (c:ℂ) (f:FreeRankTwo→₀ℂ) :
    fourierCoefficients (freePhaseSymbol Complex.I) (c•f) =
      c•fourierCoefficients (freePhaseSymbol Complex.I) f := by
  ext t
  simp [fourierCoefficients_apply,Finsupp.smul_apply]
  ring
lemma gppwSeries_phase (N:ℕ) (z:ℂ) :
    fourierCoefficients (freePhaseSymbol Complex.I) (gppwSeriesCoeffs N z) =
      gppwSeriesCoeffs N (Complex.I*z) := by
  unfold gppwSeriesCoeffs
  rw [gppwFourier_sum]
  simp_rw [gppwFourier_smul,gppwRadialCoeffs_phase,smul_smul]
  apply Finset.sum_congr rfl
  intro n hn
  rw [mul_pow]
  congr 1
  ring

lemma gppwSeriesOp (N:ℕ) (z:ℂ) :
    groupAlgebraOp (gppwSeriesCoeffs N z) =
      aeval gppwAdjacency (gppwSeriesRe N z)+
      Complex.I • (aeval gppwAdjacency (gppwSeriesIm N z)) := by
  unfold gppwSeriesCoeffs gppwSeriesRe gppwSeriesIm
  rw [gppwGroupOp_sum,map_sum,map_sum,Finset.smul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro n hn
  rw [gppwGroupOp_smul,gppwRadialCoeffs_op,map_mul,map_mul,aeval_C,aeval_C,
    gppwQ_aeval,Algebra.algebraMap_eq_smul_one,Algebra.algebraMap_eq_smul_one,
    smul_mul_assoc,smul_mul_assoc,one_mul]
  let c := z^n/(gppwSqrt:ℂ)^n
  change c • gppwRadialOp n =
    (c.re:ℂ) • gppwRadialOp n + Complex.I • ((c.im:ℂ) • gppwRadialOp n)
  rw [smul_smul,←add_smul,mul_comm Complex.I,Complex.re_add_im]

lemma gppwComplexCFC_square (f g:ℝ→ℝ) (hf:Continuous f) (hg:Continuous g) :
    star (cfc f gppwAdjacency+Complex.I•cfc g gppwAdjacency)*
      (cfc f gppwAdjacency+Complex.I•cfc g gppwAdjacency) =
    cfc (fun x=>f x^2+g x^2) gppwAdjacency := by
  have ha : IsSelfAdjoint gppwAdjacency := gppw_adjacency_star
  let U : GPPWOp := cfc f gppwAdjacency
  let V : GPPWOp := cfc g gppwAdjacency
  have hU : star U=U := (cfc_predicate (p:=IsSelfAdjoint) f gppwAdjacency : IsSelfAdjoint U)
  have hV : star V=V := (cfc_predicate (p:=IsSelfAdjoint) g gppwAdjacency : IsSelfAdjoint V)
  have hcomm : U*V=V*U := (cfc_commute_cfc f g gppwAdjacency).eq
  have hcalc : cfc (fun x=>f x^2+g x^2) gppwAdjacency = U*U+V*V := by
    rw [cfc_add (a:=gppwAdjacency) (fun x=>f x^2) (fun x=>g x^2)
      (hf.pow 2).continuousOn (hg.pow 2).continuousOn,
      cfc_pow f 2 _ hf.continuousOn ha,cfc_pow g 2 _ hg.continuousOn ha]
    simp [U,V,pow_two]
  rw [hcalc]
  change star (U+Complex.I•V)*(U+Complex.I•V)=_
  rw [star_add,star_smul,hU,hV,show star Complex.I= -Complex.I by simp]
  rw [add_mul,mul_add,mul_add,mul_smul_comm,smul_mul_assoc,
    smul_mul_assoc,mul_smul_comm,smul_smul]
  have hI: (-Complex.I)*Complex.I=1 := by simp [Complex.I_mul_I]
  rw [hcomm,hI,one_smul,neg_smul]
  abel

lemma gppwSeriesLp (N:ℕ) (z:ℂ) {p:ℝ} (hp:0<p) :
    groupCoreLp p (gppwSeriesCoeffs N z) =
      ((∫ θ in (0:ℝ)..Real.pi, ‖gppwSeriesEval N z (2*gppwSqrt*Real.cos θ)‖^p *
        gppwWeight θ)/gppwWeightMass)^(1/p) := by
  let f : ℝ→ℝ := fun x=>(gppwSeriesRe N z).eval x
  let g : ℝ→ℝ := fun x=>(gppwSeriesIm N z).eval x
  have hf : Continuous f := Polynomial.continuous _
  have hg : Continuous g := Polynomial.continuous _
  have ha : IsSelfAdjoint gppwAdjacency := gppw_adjacency_star
  have hA : groupAlgebraOp (gppwSeriesCoeffs N z) =
      cfc f gppwAdjacency+Complex.I•cfc g gppwAdjacency := by
    rw [gppwSeriesOp,cfc_polynomial _ _ ha,cfc_polynomial _ _ ha]
  unfold groupCoreLp
  dsimp only
  rw [hA,gppwComplexCFC_square f g hf hg]
  have hc : Continuous (fun x:ℝ => (f x^2+g x^2)^(p/2)) :=
    (Real.continuous_rpow_const (by positivity)).comp ((hf.pow 2).add (hg.pow 2))
  rw [←cfc_comp' (fun x:ℝ=>Real.rpow x (p/2)) (fun x=>f x^2+g x^2) gppwAdjacency
    (Real.continuous_rpow_const (by positivity)).continuousOn ((hf.pow 2).add (hg.pow 2)).continuousOn ha]
  let F : C(gppwSpectrumInterval,ℝ) := ⟨fun x=>(f x^2+g x^2)^(p/2),hc.comp continuous_subtype_val⟩
  have hF : gppwCFC F = cfc (fun x:ℝ=>Real.rpow (f x^2+g x^2) (p/2)) gppwAdjacency := by
    rw [cfc_apply (fun x:ℝ => Real.rpow (f x^2+g x^2) (p/2)) gppwAdjacency ha (show ContinuousOn (fun x:ℝ => Real.rpow (f x^2+g x^2) (p/2)) _ from hc.continuousOn)]
    rfl
  rw [←hF,gppw_actual_kesten]
  change (((∫ θ in (0:ℝ)..Real.pi,F (gppwAngle θ)*gppwWeight θ)/gppwWeightMass)^(1/p)) = _
  congr 2
  apply intervalIntegral.integral_congr
  intro θ hθ
  apply congrArg (fun x:ℝ=>x*gppwWeight θ)
  change (f (2*gppwSqrt*Real.cos θ)^2+g (2*gppwSqrt*Real.cos θ)^2)^(p/2)=_
  rw [show f (2*gppwSqrt*Real.cos θ)=(gppwSeriesEval N z (2*gppwSqrt*Real.cos θ)).re from
    (gppwSeriesEval_re _ _ _).symm,
    show g (2*gppwSqrt*Real.cos θ)=(gppwSeriesEval N z (2*gppwSqrt*Real.cos θ)).im from
    (gppwSeriesEval_im _ _ _).symm]
  rw [pow_two,pow_two,← Complex.normSq_apply,← Complex.sq_norm,← Real.rpow_natCast,←Real.rpow_mul (norm_nonneg _)]
  congr 1
  ring

lemma gppwSeriesEval_angle (N:ℕ) (z:ℂ) (θ:ℝ):
    gppwSeriesEval N z (2*gppwSqrt*Real.cos θ) =
      ∑ n∈range N,z^n*(gppwP n (Real.cos θ):ℂ) := by
  unfold gppwSeriesEval
  apply Finset.sum_congr rfl
  intro n hn
  unfold gppwP
  push_cast
  ring

-- Auxiliary axiom audit in scripts/auxiliary.json
-- Auxiliary axiom audit in scripts/auxiliary.json
end
end R407

end

/-! ## R407.GPPWSeriesLimit -/

@[expose] public section
namespace R407
open scoped BigOperators
open Filter Topology Finset MeasureTheory
noncomputable section

lemma gppwPSum_cont (N:ℕ) (z:ℂ):Continuous (gppwPSum N z) := by
  unfold gppwPSum
  apply continuous_finsetSum
  intro n hn
  exact continuous_const.mul (Complex.continuous_ofReal.comp ((gppwP_continuous n).comp Real.continuous_cos))
lemma gppwPSum_tendsto {z:ℂ} (hz:‖z‖<1) {θ:ℝ} (hθ:θ∈Set.Icc 0 Real.pi):
    Tendsto (fun N:ℕ=>gppwPSum (N+3) z θ) atTop (𝓝 (gppwResolvent z θ)) := by
  let r := ‖z‖
  have hr : 0≤r := norm_nonneg _
  have h1 : r<1 := hz
  have h0 : Tendsto (fun n:ℕ=>r^n) atTop (𝓝 0) := tendsto_pow_atTop_nhds_zero_of_lt_one hr h1
  have hN : Tendsto (fun n:ℕ=>(n:ℝ)*r^n) atTop (𝓝 0) :=
    tendsto_self_mul_const_pow_of_lt_one hr h1
  have hA : Tendsto (fun n:ℕ=>r^n*(2*((n:ℝ)+1))) atTop (𝓝 0) := by
    convert (tendsto_const_nhds (x:=(2:ℝ))).mul (hN.add h0) using 1
    · funext n
      ring
    · simp
  have hB : Tendsto (fun n:ℕ=>r^n*(2*((n:ℝ)+2))) atTop (𝓝 0) := by
    convert (tendsto_const_nhds (x:=(2:ℝ))).mul (hN.add ((tendsto_const_nhds (x:=(2:ℝ))).mul h0)) using 1
    · funext n
      ring
    · simp
  have hB' : Tendsto (fun n:ℕ=>r^n*(2*((n:ℝ)+1))) atTop (𝓝 0) := hA
  have hA3:=hA.comp (tendsto_add_atTop_nat 3)
  have hA4:=hA.comp (tendsto_add_atTop_nat 4)
  have hEr : Tendsto (fun n:ℕ=>(r^(n+3)*(2*((↑(n+3):ℝ)+1))+
      r^(n+4)*(2*((↑(n+2):ℝ)+1)))/(1-r)^2) atTop (𝓝 0) := by
    have hsmall : Tendsto (fun n:ℕ=>r^(n+4)*(2*((↑(n+2):ℝ)+1))) atTop (𝓝 0) := by
      apply squeeze_zero (fun n=>by positivity) _ hA4
      intro n
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      push_cast
      linarith
    simpa using (hA3.add hsmall).div_const ((1-r)^2)
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  exact squeeze_zero (fun _=>norm_nonneg _) (fun n=>gppwPSum_error hz n hθ) hEr

lemma gppwPSum_uniform_bound {z:ℂ} (hz:‖z‖<1):
    ∃ B:ℝ,0≤B ∧ ∀ N:ℕ,∀ θ∈Set.Icc 0 Real.pi,‖gppwPSum N z θ‖≤B := by
  have hr : ‖‖z‖‖<1 := by rwa [Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)]
  have h1:=summable_pow_mul_geometric_of_norm_lt_one 1 hr
  have h0:=summable_geometric_of_norm_lt_one hr
  have hsum : Summable (fun n:ℕ=>‖z‖^n*(2*((n:ℝ)+1))) := by
    convert ((h1.add h0).mul_left (2:ℝ)) using 1
    funext n
    simp only [pow_one]
    ring
  refine ⟨∑' n:ℕ,‖z‖^n*(2*((n:ℝ)+1)),tsum_nonneg (fun n=>by positivity),?_⟩
  intro N θ hθ
  unfold gppwPSum
  calc
    _ ≤ ∑ n∈range N,‖z^n*(gppwP n (Real.cos θ):ℂ)‖ := norm_sum_le _ _
    _ ≤ ∑ n∈range N,‖z‖^n*(2*((n:ℝ)+1)) := by
      apply Finset.sum_le_sum
      intro n hn
      rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (gppwP_bound n hθ) (by positivity)
    _ ≤ _ := hsum.sum_le_tsum _ (fun n hn=>by positivity)

lemma gppwSeries_integral_tendsto {p:ℝ} (hp:0<p) {z:ℂ} (hz:‖z‖<1):
    Tendsto (fun N:ℕ=>∫ θ in (0:ℝ)..Real.pi,‖gppwPSum (N+3) z θ‖^p*gppwWeight θ)
      atTop (𝓝 (∫ θ in (0:ℝ)..Real.pi,‖gppwResolvent z θ‖^p*gppwWeight θ)) := by
  obtain ⟨B,hB,hbound⟩ := gppwPSum_uniform_bound hz
  apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _=>B^p)
  · exact Eventually.of_forall (fun N=>(((Real.continuous_rpow_const hp.le).comp ((gppwPSum_cont (N+3) z).norm)).mul gppwWeight_cont).aestronglyMeasurable)
  · apply Eventually.of_forall
    intro N
    apply Eventually.of_forall
    intro θ hθ
    have hθ' : θ∈Set.Icc 0 Real.pi := by
      rw [Set.uIoc_of_le Real.pi_pos.le] at hθ
      exact ⟨hθ.1.le,hθ.2⟩
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (gppwWeight_nonneg _))]
    calc
      _ ≤ B^p*1 := mul_le_mul (Real.rpow_le_rpow (norm_nonneg _) (hbound _ _ hθ') hp.le)
        (gppwWeight_le_one _) (gppwWeight_nonneg _) (Real.rpow_nonneg hB _)
      _ = _ := mul_one _
  · exact continuous_const.intervalIntegrable _ _
  · exact Eventually.of_forall (fun θ hθ=>by
      have hθ' : θ∈Set.Icc 0 Real.pi := by
        rw [Set.uIoc_of_le Real.pi_pos.le] at hθ
        exact ⟨hθ.1.le,hθ.2⟩
      exact (((Real.continuous_rpow_const hp.le).continuousAt.tendsto.comp
        (gppwPSum_tendsto hz hθ').norm).mul_const (gppwWeight θ)))

lemma gppwSeriesLp_limit {p:ℝ} (hp:0<p) {z:ℂ} (hz:‖z‖<1):
    Tendsto (fun N:ℕ=>groupCoreLp p (gppwSeriesCoeffs (N+3) z)) atTop
      (𝓝 (((∫ θ in (0:ℝ)..Real.pi,‖gppwResolvent z θ‖^p*gppwWeight θ)/gppwWeightMass)^(1/p))) := by
  simp_rw [gppwSeriesLp _ _ hp,gppwSeriesEval_angle]
  change Tendsto (fun N:ℕ=>( (∫ θ in (0:ℝ)..Real.pi,‖gppwPSum (N+3) z θ‖^p*gppwWeight θ)/gppwWeightMass)^(1/p)) _ _
  exact (Real.continuous_rpow_const (by positivity)).continuousAt.tendsto.comp
    ((gppwSeries_integral_tendsto hp hz).div_const gppwWeightMass)

-- Auxiliary axiom audit in scripts/auxiliary.json
end
end R407

end

/-! ## R407.GPPWWordOrder -/

@[expose] public section
namespace R407
open FreeGroup Finset
noncomputable section
open Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

/-- Encode the four letters in 1,...,4; 0 is reserved for termination. -/
def gppwLetterCode (a:Letter):ℕ:=1+2*a.1.val+(if a.2 then 1 else 0)

lemma gppwLetterCode_pos (a:Letter):0<gppwLetterCode a:=by unfold gppwLetterCode;omega

lemma gppwLetterCode_le (a:Letter):gppwLetterCode a≤4:=by
  rcases a with ⟨a,b⟩
  have ha:=a.isLt
  cases b <;> simp [gppwLetterCode] <;> omega

lemma gppwLetterCode_inj : Function.Injective gppwLetterCode:=by
  rintro ⟨a,b⟩ ⟨c,d⟩ h
  cases b <;> cases d <;> simp [gppwLetterCode] at h ⊢ <;> omega

def gppwReverseDigit (rev:Bool) (d:ℕ):ℕ:=if rev then 4-d else d

/-- Explicit termination digit makes prefix comparisons reverse as well,
rather than neglecting the ancestor-descendant case. -/
def gppwCodeWord (toggle:Bool) (rev:Bool):List Letter→List ℕ
  | []=>[gppwReverseDigit rev 0]
  | a::as=>gppwReverseDigit rev (gppwLetterCode a)::gppwCodeWord toggle (if toggle then !rev else rev) as

lemma gppw_listSign_head_lt {a b:ℕ} (ha:a<b) (u v:List ℕ):
    gppwOrderSign (a::u) (b::v)=1:=gppwOrderSign_lt (List.Lex.rel ha)

lemma gppw_listSign_head_gt {a b:ℕ} (ha:b<a) (u v:List ℕ):
    gppwOrderSign (a::u) (b::v)=(-1:ℂ):=gppwOrderSign_gt (List.Lex.rel ha)

lemma gppw_listSign_equal_head (a:ℕ) (u v:List ℕ):
    gppwOrderSign (a::u) (a::v)=gppwOrderSign u v:=by
  rcases lt_trichotomy u v with h|rfl|h
  · rw [gppwOrderSign_lt h,gppwOrderSign_lt (List.Lex.cons h)]
  · simp
  · rw [gppwOrderSign_gt h,gppwOrderSign_gt (List.Lex.cons h)]

lemma gppwListCode_reverse_comparison {a b:ℕ} (ha:a≤4) (hb:b≤4) (hne:a≠b) (u v w z:List ℕ):
    gppwOrderSign (a::u) (b::v)*gppwOrderSign ((4-a)::w) ((4-b)::z)=(-1:ℂ):=by
  rcases lt_or_gt_of_ne hne with h|h
  · rw [gppw_listSign_head_lt h,gppw_listSign_head_gt (by omega)]
    simp
  · rw [gppw_listSign_head_gt h,gppw_listSign_head_lt (by omega)]
    simp

lemma gppwListCode_same_comparison {a b:ℕ} (hne:a≠b) (u v w z:List ℕ):
    gppwOrderSign (a::u) (b::v)*gppwOrderSign (a::w) (b::z)=1:=by
  rcases lt_or_gt_of_ne hne with h|h
  · rw [gppw_listSign_head_lt h,gppw_listSign_head_lt h];norm_num
  · rw [gppw_listSign_head_gt h,gppw_listSign_head_gt h];norm_num

theorem gppwCodeWord_sign_product (u v:List Letter) (rev:Bool):
    gppwOrderSign (gppwCodeWord false false u) (gppwCodeWord false false v)*
      gppwOrderSign (gppwCodeWord true rev u) (gppwCodeWord true rev v)=
      if u=v then 0 else (if rev then -1 else 1)*(-1:ℂ)^gppwLcp u v:=by
  induction u generalizing v rev with
  | nil =>
    cases v with
    | nil=>simp [gppwCodeWord]
    | cons b bs=>
      have hpos:=gppwLetterCode_pos b
      have hle:=gppwLetterCode_le b
      cases rev
      · simp only [gppwCodeWord,gppwReverseDigit,Bool.false_eq_true,if_false,gppwLcp,pow_zero,
          reduceCtorEq,one_mul,if_true]
        exact gppwListCode_same_comparison hpos.ne _ _ _ _
      · simp only [gppwCodeWord,gppwReverseDigit,Bool.false_eq_true,if_false,if_true,Bool.not_true,
          gppwLcp,pow_zero,reduceCtorEq,mul_one]
        simpa using gppwListCode_reverse_comparison (a:=0) (b:=gppwLetterCode b) (by omega) hle hpos.ne [] _ [] _
  | cons a as ih=>
    cases v with
    | nil=>
      have hpos:=gppwLetterCode_pos a
      have hle:=gppwLetterCode_le a
      cases rev
      · simp only [gppwCodeWord,gppwReverseDigit,Bool.false_eq_true,if_false,if_true,Bool.not_false,
          gppwLcp,pow_zero,List.cons_ne_nil,one_mul]
        exact gppwListCode_same_comparison hpos.ne' _ _ _ _
      · simp only [gppwCodeWord,gppwReverseDigit,Bool.false_eq_true,if_false,if_true,Bool.not_true,
          gppwLcp,pow_zero,List.cons_ne_nil,mul_one]
        simpa using gppwListCode_reverse_comparison (a:=gppwLetterCode a) (b:=0) hle (by omega) hpos.ne' _ [] _ []
    | cons b bs=>
      by_cases hab:a=b
      · subst b
        simp only [gppwCodeWord,Bool.false_eq_true,if_false,if_true,gppw_listSign_equal_head,gppwLcp,if_pos rfl,List.cons.injEq,true_and]
        rw [ih bs (!rev)]
        by_cases ht:as=bs
        · simp [ht]
        · cases rev <;> simp [ht,pow_add] <;> ring
      · have hne:gppwLetterCode a≠gppwLetterCode b:=fun h=>hab (gppwLetterCode_inj h)
        have ha:=gppwLetterCode_le a
        have hb:=gppwLetterCode_le b
        cases rev
        · simp only [gppwCodeWord,gppwReverseDigit,Bool.false_eq_true,if_false,if_true,
            Bool.not_false,gppwLcp,hab,List.cons.injEq,false_and,pow_zero,one_mul]
          exact gppwListCode_same_comparison hne _ _ _ _
        · simp only [gppwCodeWord,gppwReverseDigit,Bool.false_eq_true,if_false,if_true,
            Bool.not_true,gppwLcp,hab,List.cons.injEq,false_and,pow_zero,mul_one]
          exact gppwListCode_reverse_comparison ha hb hne _ _ _ _

lemma gppwCodeWord_distinct (u v:List Letter) (h:u≠v) (rev:Bool):
    gppwCodeWord true rev u≠gppwCodeWord true rev v:=by
  intro he
  have hprod:=gppwCodeWord_sign_product u v rev
  rw [he,gppwOrderSign_self,mul_zero,if_neg h] at hprod
  have hn:((if rev then -1 else 1):ℂ)≠0:=by cases rev <;> norm_num
  exact (mul_ne_zero hn (pow_ne_zero _ (by norm_num))) hprod.symm

lemma gppwCodeWord_base_distinct (u v:List Letter) (h:u≠v):
    gppwCodeWord false false u≠gppwCodeWord false false v:=by
  intro he
  have hprod:=gppwCodeWord_sign_product u v false
  rw [he,gppwOrderSign_self,zero_mul,if_neg h] at hprod
  exact (mul_ne_zero (by norm_num : (if false then -1 else 1:ℂ)≠0) (pow_ne_zero _ (by norm_num))) hprod.symm

-- Auxiliary axiom audit in scripts/auxiliary.json
end
end R407

end

/-! ## R407.GPPWPolarDual -/

@[expose] public section
namespace R407
open Filter Set Matrix
open scoped ENNReal InnerProductSpace Topology Matrix.Norms.L2Operator ContinuousFunctionalCalculus CStarAlgebra ComplexOrder
noncomputable section
open Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 300000
variable {I:Type*} [Fintype I]

lemma gppwPolarFactor_real (t:ℝ) (ht:0<t) (r:ℝ):
    gppwPolarFactor t (r:ℂ)=((t^((r-1)/2):ℝ):ℂ):=by
  rw [gppwPolarFactor,if_neg ht.ne',Real.rpow_def_of_pos ht,Complex.ofReal_exp]
  congr 1
  push_cast
  ring

theorem gppwPolarPower_trace (A:Matrix I I ℂ) {p:ℝ} (hp:1<p):
    Matrix.trace (star (gppwPolarPower A ((p-1:ℝ):ℂ))*A)=((finiteSchatten p A)^p:ℝ):=by
  let U:=gppwEigenU A
  let D:=Matrix.diagonal (fun i=>gppwPolarFactor (gppwEigen A i) ((p-1:ℝ):ℂ))
  have hD:star D=D:=by
    unfold D
    rw [Matrix.star_eq_conjTranspose,Matrix.diagonal_conjTranspose]
    apply congrArg Matrix.diagonal
    funext i
    have hh:=gppwPolarFactor_star (gppwEigen A i) ((p-1:ℝ):ℂ)
    simpa only [Complex.star_def,Complex.conj_ofReal] using! hh
  have hAU:=gppwEigen_diag A
  change star (A*U)*(A*U)=Matrix.diagonal (fun i=>(gppwEigen A i:ℂ)) at hAU
  change Matrix.trace (star (A*U*D*star U)*A)=_
  rw [StarMul.star_mul,StarMul.star_mul,star_star,hD]
  have htrace:Matrix.trace (U*(D*star (A*U))*A)=
      Matrix.trace (D*(star (A*U)*(A*U))):=by
    rw [show U*(D*star (A*U))*A=U*(D*(star (A*U)*A)) by noncomm_ring,Matrix.trace_mul_comm]
    congr 1
    noncomm_ring
  rw [htrace,hAU,Matrix.diagonal_mul_diagonal,Matrix.trace_diagonal,finiteSchatten_pow_trace A (by linarith:0<p)]
  have htraceC:=matrix_trace_cfc (star A*A) (Matrix.posSemidef_conjTranspose_mul_self A).1 (fun t:ℝ=>t^(p/2))
  change _=((Matrix.trace (cfc (fun t:ℝ=>t^(p/2)) (star A*A))).re:ℂ)
  rw [htraceC,Complex.re_sum,Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro i _
  let t:=gppwEigen A i
  change gppwPolarFactor t ((p-1:ℝ):ℂ)*(t:ℂ)=((t^(p/2):ℝ):ℂ)
  by_cases h0:t=0
  · simp [h0,gppwPolarFactor,Real.zero_rpow (by linarith: p/2≠0)]
  · have ht:0<t:=lt_of_le_of_ne (gppwEigen_nonneg A i) (Ne.symm h0)
    rw [gppwPolarFactor_real t ht,←Complex.ofReal_mul]
    congr 1
    calc
      _=t^((p-1-1)/2)*t^(1:ℝ):=by rw [Real.rpow_one]
      _=_:=by rw [←Real.rpow_add ht];congr 1;ring

/-- For every actual finite Schatten input a genuine norming dual matrix.
The trace is real and equals the input norm; no abstract dual norm assumption. -/
theorem gppw_norming_matrix (A:Matrix I I ℂ) {p q:ℝ} (hpq:p.HolderConjugate q):
    ∃ B:Matrix I I ℂ,finiteSchatten q B≤1∧
      Complex.re (Matrix.trace (star B*A))=finiteSchatten p A:=by
  let a:=finiteSchatten p A
  have ha:0≤a:=finiteSchatten_nonneg p A
  by_cases hz:a=0
  · have hA:A=0:=(finiteSchatten_definite A hpq.pos).1 hz
    refine ⟨0,?_,?_⟩
    · rw [finiteSchatten_zero hpq.symm.pos];norm_num
    · simp [hA,finiteSchatten_zero hpq.pos]
  have ha':0<a:=lt_of_le_of_ne ha (Ne.symm hz)
  let C:Matrix I I ℂ:=((a:ℂ)⁻¹)•A
  have hC:finiteSchatten p C=1:=by
    unfold C
    rw [finiteSchatten_smul _ _ hpq.pos,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ha']
    exact inv_mul_cancel₀ hz
  let B:=gppwPolarPower C ((p-1:ℝ):ℂ)
  have hr:0<p-1:=sub_pos.mpr hpq.lt
  have he:q*(p-1)=p:=by
    have hsum:=hpq.inv_add_inv_eq_one
    field_simp [ne_of_gt hpq.pos,ne_of_gt hpq.symm.pos] at hsum
    nlinarith
  have hB:(finiteSchatten q B)^q=1:=by
    unfold B
    rw [gppwPolarPower_norm _ _ hpq.symm.pos (by rwa [Complex.ofReal_re]),Complex.ofReal_re,he,hC,Real.one_rpow]
  have hb:finiteSchatten q B=1:=(Real.rpow_left_inj (finiteSchatten_nonneg _ _) zero_le_one hpq.symm.pos.ne').mp
    (by rw [hB,Real.one_rpow])
  have ht:=gppwPolarPower_trace C hpq.lt
  rw [hC,Real.one_rpow,Complex.ofReal_one] at ht
  have hAC:A=(a:ℂ)•C:=by unfold C;rw [smul_smul,mul_inv_cancel₀ (by exact_mod_cast hz),one_smul]
  refine ⟨B,hb.le,?_⟩
  rw [show Matrix.trace (star B*A)=(a:ℂ)*Matrix.trace (star B*C) by rw [hAC,Matrix.mul_smul,Matrix.trace_smul];rfl,ht,mul_one,Complex.ofReal_re]

-- Auxiliary axiom audit in scripts/auxiliary.json
end
end R407

end

/-! ## R407.GPPWInterpolate -/

@[expose] public section
namespace R407
open Filter Set Matrix Complex
open scoped ENNReal InnerProductSpace Topology Matrix.Norms.L2Operator ContinuousFunctionalCalculus CStarAlgebra ComplexOrder
noncomputable section
open Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 300000
variable {I:Type*} [Fintype I]

def gppwPolarAtom (A:Matrix I I ℂ) (i:I):Matrix I I ℂ:=
  A*gppwEigenU A*Matrix.diagonal (fun j=>if j=i then 1 else 0)*star (gppwEigenU A)

lemma gppw_diagonal_expand (f:I→ℂ):
    Matrix.diagonal f=∑ i:I,f i•Matrix.diagonal (fun j=>if j=i then 1 else 0):=by
  ext j k
  simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Matrix.diagonal_apply]
  by_cases h:j=k
  · subst k
    simp
  · simp [h]

lemma gppwPolarPower_expand (A:Matrix I I ℂ) (z:ℂ):
    gppwPolarPower A z=∑ i,gppwPolarFactor (gppwEigen A i) z•gppwPolarAtom A i:=by
  unfold gppwPolarPower gppwPolarAtom
  conv_lhs => rw [gppw_diagonal_expand]
  simp [Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_smul,Matrix.smul_mul]

lemma gppwPolarStar_expand (A:Matrix I I ℂ) (z:ℂ):
    gppwPolarStar A z=∑ i,gppwPolarFactor (gppwEigen A i) z•star (gppwPolarAtom A i):=by
  rw [gppwPolarStar_eq,gppwPolarPower_expand,star_sum]
  simp only [star_smul]
  apply Finset.sum_congr rfl
  intro i _
  exact congrArg (fun c:ℂ=>c•star (gppwPolarAtom A i)) (gppwPolarFactor_star _ _)

/-- Explicit scalar function used in the three-lines argument. -/
def gppwInterpScalar (T:Matrix I I ℂ→ₗ[ℂ] Matrix I I ℂ) (A B:Matrix I I ℂ)
    (r s:ℂ→ℂ) (z:ℂ):ℂ:=
  ∑ i:I,∑ j:I,
    gppwPolarFactor (gppwEigen A i) (r z)*gppwPolarFactor (gppwEigen B j) (s z)*
    Matrix.trace (star (gppwPolarAtom B j)*T (gppwPolarAtom A i))

lemma gppwInterpScalar_trace (T:Matrix I I ℂ→ₗ[ℂ] Matrix I I ℂ) (A B:Matrix I I ℂ)
    (r s:ℂ→ℂ) (z:ℂ):
    gppwInterpScalar T A B r s z=Matrix.trace (gppwPolarStar B (s z)*T (gppwPolarPower A (r z))) := by
  rw [gppwPolarStar_expand,gppwPolarPower_expand,map_sum]
  simp only [map_smul,Matrix.sum_mul,Matrix.mul_sum,Matrix.trace_sum,Matrix.smul_mul,Matrix.mul_smul,Matrix.trace_smul,smul_eq_mul]
  simp_rw [Finset.mul_sum]
  unfold gppwInterpScalar
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

lemma gppwInterpScalar_diff (T:Matrix I I ℂ→ₗ[ℂ]Matrix I I ℂ) (A B:Matrix I I ℂ)
    (r s:ℂ→ℂ) (hr:Differentiable ℂ r) (hs:Differentiable ℂ s):
    Differentiable ℂ (gppwInterpScalar T A B r s):=by
  unfold gppwInterpScalar
  let F (i j:I) (z:ℂ) := gppwPolarFactor (gppwEigen A i) (r z) *
    gppwPolarFactor (gppwEigen B j) (s z) * (star (gppwPolarAtom B j) * T (gppwPolarAtom A i)).trace
  have he : (fun z => ∑ i:I, ∑ j:I, F i j z) = ∑ i:I, ∑ j:I, F i j := by
    funext z; simp only [Finset.sum_apply]
  change Differentiable ℂ (fun z => ∑ i:I,∑ j:I,F i j z)
  rw [he]
  apply Differentiable.sum
  intro i _
  apply Differentiable.sum
  intro j _
  change Differentiable ℂ (F i j)
  exact (((gppwPolarFactor_diff (gppwEigen A i)).comp hr).mul
    ((gppwPolarFactor_diff (gppwEigen B j)).comp hs)).mul (differentiable_const _)

lemma gppwPolarFactor_strip_bound (t K:ℝ) (hK:0≤K):
    ∀ z:ℂ,|z.re|≤K→‖gppwPolarFactor t z‖≤Real.exp ((K+1)*|Real.log t|/2) := by
  intro z hz
  by_cases ht:t=0
  · simp [gppwPolarFactor,ht,Real.exp_pos]
  · rw [gppwPolarFactor,if_neg ht,Complex.norm_exp]
    apply Real.exp_le_exp.mpr
    have hle:((z-1)/2*(Real.log t:ℂ)).re=(z.re-1)/2*Real.log t:=by
      simp [Complex.mul_re,Complex.div_re,Complex.normSq_apply]
    rw [hle]
    calc
      _≤|z.re-1|/2*|Real.log t|:=by
        have ha:=le_abs_self ((z.re-1)/2*Real.log t)
        rw [abs_mul,abs_div,abs_of_pos (by norm_num:0<(2:ℝ))] at ha
        exact ha
      _≤_:=by
        have hz':|z.re-1|≤K+1:=(abs_sub_le z.re 0 1).trans (by simpa using add_le_add_left hz (1:ℝ))
        nlinarith [mul_le_mul_of_nonneg_right hz' (abs_nonneg (Real.log t))]

lemma gppwInterpScalar_bdd (T:Matrix I I ℂ→ₗ[ℂ] Matrix I I ℂ) (A B:Matrix I I ℂ)
    (r s:ℂ→ℂ) (K L:ℝ) (hK:0≤K) (hL:0≤L)
    (hr:∀ z∈Complex.HadamardThreeLines.verticalClosedStrip 0 1, |(r z).re|≤K)
    (hs:∀ z∈Complex.HadamardThreeLines.verticalClosedStrip 0 1, |(s z).re|≤L):
    BddAbove ((norm ∘ gppwInterpScalar T A B r s) '' Complex.HadamardThreeLines.verticalClosedStrip 0 1):=by
  let U (i:I):=Real.exp ((K+1)*|Real.log (gppwEigen A i)|/2)
  let V (j:I):=Real.exp ((L+1)*|Real.log (gppwEigen B j)|/2)
  refine ⟨∑ i,∑ j,U i*V j*‖Matrix.trace (star (gppwPolarAtom B j)*T (gppwPolarAtom A i))‖,?_⟩
  rintro _ ⟨z,hz,rfl⟩
  change ‖gppwInterpScalar T A B r s z‖≤_
  unfold gppwInterpScalar
  calc
    _≤∑ i,‖∑ j,gppwPolarFactor (gppwEigen A i) (r z)*gppwPolarFactor (gppwEigen B j) (s z)*
      Matrix.trace (star (gppwPolarAtom B j)*T (gppwPolarAtom A i))‖:=norm_sum_le _ _
    _≤_:=by
      apply Finset.sum_le_sum
      intro i _
      apply (norm_sum_le _ _).trans
      apply Finset.sum_le_sum
      intro j _
      rw [norm_mul,norm_mul]
      exact mul_le_mul_of_nonneg_right (mul_le_mul (gppwPolarFactor_strip_bound _ _ hK _ (hr z hz))
        (gppwPolarFactor_strip_bound _ _ hL _ (hs z hz)) (norm_nonneg _) (Real.exp_pos _).le) (norm_nonneg _)

/-- Affine exponent maps for Schatten interpolation. -/
def gppwInterpExp (p p0 p1:ℝ) (z:ℂ):ℂ:=
    (p:ℂ)*((1-z)/(p0:ℂ)+z/(p1:ℂ))

lemma gppwInterpExp_re (p p0 p1:ℝ) (z:ℂ):
    (gppwInterpExp p p0 p1 z).re=p*((1-z.re)/p0+z.re/p1):=by
  unfold gppwInterpExp
  simp [Complex.mul_re,Complex.div_ofReal_re,Complex.sub_re]

lemma gppwInterpExp_diff (p p0 p1:ℝ):Differentiable ℂ (gppwInterpExp p p0 p1):=by
  unfold gppwInterpExp
  fun_prop

lemma gppwInterpExp_pos {p p0 p1:ℝ} (hp:0<p) (h0:0<p0) (h1:0<p1)
    {z:ℂ} (hz:0≤z.re∧z.re≤1):0<(gppwInterpExp p p0 p1 z).re:=by
  rw [gppwInterpExp_re]
  apply mul_pos hp
  by_cases h:z.re=0
  · rw [h,sub_zero,zero_div,add_zero]
    positivity
  · exact add_pos_of_nonneg_of_pos (div_nonneg (sub_nonneg.mpr hz.2) h0.le)
      (div_pos (lt_of_le_of_ne hz.1 (Ne.symm h)) h1)

lemma gppwInterpExp_abs_bound {p p0 p1:ℝ} (hp:0<p) (h0:0<p0) (h1:0<p1)
    {z:ℂ} (hz:0≤z.re∧z.re≤1):|(gppwInterpExp p p0 p1 z).re|≤p*(1/p0+1/p1):=by
  rw [abs_of_pos (gppwInterpExp_pos hp h0 h1 hz),gppwInterpExp_re]
  exact mul_le_mul_of_nonneg_left (add_le_add (div_le_div_of_nonneg_right (by linarith [hz.1]) h0.le)
    (div_le_div_of_nonneg_right hz.2 h1.le)) hp.le

lemma gppwPolarPower_norm_le_one (A:Matrix I I ℂ) (z:ℂ) {r p:ℝ}
    (hr:0<r) (hz:0<z.re) (hrel:r*z.re=p) (hA:finiteSchatten p A≤1):
    finiteSchatten r (gppwPolarPower A z)≤1:=by
  have he:=gppwPolarPower_norm A z hr hz
  rw [hrel] at he
  apply (Real.rpow_le_rpow_iff (finiteSchatten_nonneg _ _) zero_le_one hr).mp
  rw [he,Real.one_rpow]
  exact (Real.rpow_le_rpow (finiteSchatten_nonneg _ _) hA (by rw [←hrel];positivity)).trans_eq (Real.one_rpow _)

lemma gppwInterpScalar_boundary (T:Matrix I I ℂ→ₗ[ℂ]Matrix I I ℂ) (A B:Matrix I I ℂ)
    {p q p0 p1 q0 q1 C:ℝ} (hpq:p.HolderConjugate q)
    (hpq0:p0.HolderConjugate q0) (hpq1:p1.HolderConjugate q1)
    (hA:finiteSchatten p A≤1) (hB:finiteSchatten q B≤1) (hC:0≤C)
    (hT:∀ D:Matrix I I ℂ,finiteSchatten p0 (T D)≤C*finiteSchatten p0 D)
    {z:ℂ} (hz:z.re=0):
    ‖gppwInterpScalar T A B (gppwInterpExp p p0 p1) (gppwInterpExp q q0 q1) z‖≤2*C:=by
  let r:=gppwInterpExp p p0 p1
  let s:=gppwInterpExp q q0 q1
  have hr:(r z).re=p/p0:=by dsimp[r];rw [gppwInterpExp_re,hz];ring
  have hs:(s z).re=q/q0:=by dsimp[s];rw [gppwInterpExp_re,hz];ring
  have hA':finiteSchatten p0 (gppwPolarPower A (r z))≤1:=gppwPolarPower_norm_le_one _ _ hpq0.pos
    (hr.symm ▸ div_pos hpq.pos hpq0.pos) (by rw [hr];field_simp [ne_of_gt hpq0.pos]) hA
  have hB':finiteSchatten q0 (gppwPolarPower B (star (s z)))≤1:=gppwPolarPower_norm_le_one _ _ hpq0.symm.pos
    (by rw [Complex.star_def,Complex.conj_re,hs];exact div_pos hpq.symm.pos hpq0.symm.pos) (by rw [Complex.star_def,Complex.conj_re,hs];field_simp [ne_of_gt hpq0.symm.pos]) hB
  rw [gppwInterpScalar_trace,gppwPolarStar_eq]
  have hh:=gppw_trace_pair_bound (gppwPolarPower B (star (s z))) (T (gppwPolarPower A (r z))) hpq0.symm
  refine hh.trans ?_
  have hT':finiteSchatten p0 (T (gppwPolarPower A (r z)))≤C:=
    (hT _).trans (by simpa using mul_le_mul_of_nonneg_left hA' hC)
  nlinarith [mul_le_mul hB' hT' (finiteSchatten_nonneg _ _) zero_le_one]

lemma gppwInterpScalar_boundary_one (T:Matrix I I ℂ→ₗ[ℂ]Matrix I I ℂ) (A B:Matrix I I ℂ)
    {p q p0 p1 q0 q1 C:ℝ} (hpq:p.HolderConjugate q)
    (hpq0:p0.HolderConjugate q0) (hpq1:p1.HolderConjugate q1)
    (hA:finiteSchatten p A≤1) (hB:finiteSchatten q B≤1) (hC:0≤C)
    (hT:∀ D:Matrix I I ℂ,finiteSchatten p1 (T D)≤C*finiteSchatten p1 D)
    {z:ℂ} (hz:z.re=1):
    ‖gppwInterpScalar T A B (gppwInterpExp p p0 p1) (gppwInterpExp q q0 q1) z‖≤2*C:=by
  let r:=gppwInterpExp p p0 p1
  let s:=gppwInterpExp q q0 q1
  have hr:(r z).re=p/p1:=by dsimp[r];rw [gppwInterpExp_re,hz];ring
  have hs:(s z).re=q/q1:=by dsimp[s];rw [gppwInterpExp_re,hz];ring
  have hA':finiteSchatten p1 (gppwPolarPower A (r z))≤1:=gppwPolarPower_norm_le_one _ _ hpq1.pos
    (hr.symm ▸ div_pos hpq.pos hpq1.pos) (by rw [hr];field_simp [ne_of_gt hpq1.pos]) hA
  have hB':finiteSchatten q1 (gppwPolarPower B (star (s z)))≤1:=gppwPolarPower_norm_le_one _ _ hpq1.symm.pos
    (by rw [Complex.star_def,Complex.conj_re,hs];exact div_pos hpq.symm.pos hpq1.symm.pos) (by rw [Complex.star_def,Complex.conj_re,hs];field_simp [ne_of_gt hpq1.symm.pos]) hB
  rw [gppwInterpScalar_trace,gppwPolarStar_eq]
  have hh:=gppw_trace_pair_bound (gppwPolarPower B (star (s z))) (T (gppwPolarPower A (r z))) hpq1.symm
  refine hh.trans ?_
  have hT':finiteSchatten p1 (T (gppwPolarPower A (r z)))≤C:=
    (hT _).trans (by simpa using mul_le_mul_of_nonneg_left hA' hC)
  nlinarith [mul_le_mul hB' hT' (finiteSchatten_nonneg _ _) zero_le_one]

/-- Three-lines on actual finite Schatten matrices. Constant 2 is harmless
for dimension-independent boundedness, and follows from the earlier real
trace-pairing proof rather than an assumed interpolation theorem. -/
theorem gppw_interpolate {p q p0 p1 q0 q1 θ C:ℝ}
    (hpq:p.HolderConjugate q) (hpq0:p0.HolderConjugate q0) (hpq1:p1.HolderConjugate q1)
    (hθ:0≤θ∧θ≤1) (hrel:1/p=(1-θ)/p0+θ/p1)
    (hC:0<C) (T:Matrix I I ℂ→ₗ[ℂ]Matrix I I ℂ)
    (hT0:∀ A:Matrix I I ℂ,finiteSchatten p0 (T A)≤C*finiteSchatten p0 A)
    (hT1:∀ A:Matrix I I ℂ,finiteSchatten p1 (T A)≤C*finiteSchatten p1 A)
    (A:Matrix I I ℂ):finiteSchatten p (T A)≤2*C*finiteSchatten p A:=by
  let a:=finiteSchatten p A
  have ha:0≤a:=finiteSchatten_nonneg _ _
  by_cases ha0:a=0
  · have hA:A=0:=(finiteSchatten_definite A hpq.pos).mp ha0
    simp [hA,finiteSchatten_zero hpq.pos]
  have ha':0<a:=lt_of_le_of_ne ha (Ne.symm ha0)
  let D:Matrix I I ℂ:=((a:ℂ)⁻¹)•A
  have hD:finiteSchatten p D=1:=by
    dsimp[D];rw [finiteSchatten_smul _ _ hpq.pos,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ha']
    exact inv_mul_cancel₀ ha0
  obtain ⟨B,hB,hBA⟩:=gppw_norming_matrix (T D) hpq
  let r:=gppwInterpExp p p0 p1
  let s:=gppwInterpExp q q0 q1
  let F:=gppwInterpScalar T D B r s
  have hrθ:r (θ:ℂ)=1:=by
    have hreal:p*((1-θ)/p0+θ/p1)=1:=by rw [←hrel];field_simp [hpq.pos.ne']
    unfold r gppwInterpExp
    exact_mod_cast hreal
  have hrelq:1/q=(1-θ)/q0+θ/q1:=by
    have h:=hpq.inv_add_inv_eq_one
    have h0:=hpq0.inv_add_inv_eq_one
    have h1:=hpq1.inv_add_inv_eq_one
    simp only [←one_div] at h h0 h1
    have hq0:1/q0=1-1/p0:=by linarith
    have hq1:1/q1=1-1/p1:=by linarith
    symm
    calc
      _=(1-θ)*(1/q0)+θ*(1/q1):=by ring
      _=1-((1-θ)/p0+θ/p1):=by rw [hq0,hq1];ring
      _=1/q:=by rw [←hrel];linarith
  have hsθ:s (θ:ℂ)=1:=by
    have hreal:q*((1-θ)/q0+θ/q1)=1:=by rw [←hrelq];field_simp [hpq.symm.pos.ne']
    unfold s gppwInterpExp
    exact_mod_cast hreal
  have hFθ:F (θ:ℂ)=Matrix.trace (star B*T D):=by
    unfold F
    rw [gppwInterpScalar_trace,hrθ,hsθ,gppwPolarStar_eq,star_one,gppwPolarPower_one,gppwPolarPower_one]
  have hd:Differentiable ℂ F:=gppwInterpScalar_diff T D B _ _ (gppwInterpExp_diff _ _ _) (gppwInterpExp_diff _ _ _)
  have hdc:DiffContOnCl ℂ F (HadamardThreeLines.verticalStrip 0 1):=
    ⟨hd.differentiableOn,hd.continuous.continuousOn⟩
  have hbd:=gppwInterpScalar_bdd T D B r s (p*(1/p0+1/p1)) (q*(1/q0+1/q1))
    (mul_nonneg hpq.pos.le (add_nonneg (div_nonneg zero_le_one hpq0.pos.le) (div_nonneg zero_le_one hpq1.pos.le)))
    (mul_nonneg hpq.symm.pos.le (add_nonneg (div_nonneg zero_le_one hpq0.symm.pos.le) (div_nonneg zero_le_one hpq1.symm.pos.le)))
    (fun z hz=>gppwInterpExp_abs_bound hpq.pos hpq0.pos hpq1.pos hz)
    (fun z hz=>gppwInterpExp_abs_bound hpq.symm.pos hpq0.symm.pos hpq1.symm.pos hz)
  have h0 (z:ℂ) (hz:z∈Complex.re ⁻¹' ({0}:Set ℝ)):‖F z‖≤2*C:=
    gppwInterpScalar_boundary T D B hpq hpq0 hpq1 hD.le hB hC.le hT0 hz
  have h1 (z:ℂ) (hz:z∈Complex.re ⁻¹' ({1}:Set ℝ)):‖F z‖≤2*C:=
    gppwInterpScalar_boundary_one T D B hpq hpq0 hpq1 hD.le hB hC.le hT1 hz
  have hθmem:(θ:ℂ)∈HadamardThreeLines.verticalClosedStrip 0 1:=by exact hθ
  have hbound:=HadamardThreeLines.norm_le_interp_of_mem_verticalClosedStrip'
    (f:=F) (z:=(θ:ℂ)) (a:=2*C) (b:=2*C) (by norm_num: (0:ℝ)<1)
    hθmem hdc hbd h0 h1
  simp only [Complex.ofReal_re,sub_zero,div_one] at hbound
  rw [←Real.rpow_add (by positivity:0<2*C),show 1-θ+θ=1 by ring,Real.rpow_one,hFθ] at hbound
  have hTD:finiteSchatten p (T D)≤2*C:=by
    rw [←hBA]
    exact (Complex.re_le_norm _).trans hbound
  have hAD:A=(a:ℂ)•D:=by unfold D;rw [smul_smul,mul_inv_cancel₀ (by exact_mod_cast ha0),one_smul]
  rw [hAD,map_smul,finiteSchatten_smul _ _ hpq.pos,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ha',finiteSchatten_smul _ _ hpq.pos,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos ha',hD,mul_one]
  nlinarith [mul_le_mul_of_nonneg_left hTD ha]

-- Auxiliary axiom audit in scripts/auxiliary.json
end
end R407

end

/-! ## R407.GPPWSignAllP -/

@[expose] public section
namespace R407
open Filter Set Matrix
open scoped ENNReal InnerProductSpace Topology Matrix.Norms.L2Operator ContinuousFunctionalCalculus CStarAlgebra ComplexOrder
noncomputable section
open Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 300000

/-- Explicit dyadic constants. No dimension dependence. -/
def gppwDyadicC : ℕ→ℝ
  | 0=>1
  | n+1=>4*gppwDyadicC n+2

lemma gppwDyadicC_pos (n:ℕ):0<gppwDyadicC n:=by
  induction n with
  | zero=>norm_num [gppwDyadicC]
  | succ n ih=>simp [gppwDyadicC];linarith

theorem gppwSignSchur_dyadic {I : Type*} [Fintype I] [LinearOrder I] (n:ℕ) (A:Matrix I I ℂ):
    @finiteSchatten I _ (Classical.decEq I) ((2:ℝ)^(n+1)) (gppwSignSchur A)≤gppwDyadicC n*(@finiteSchatten I _ (Classical.decEq I) ((2:ℝ)^(n+1)) A):=by
  letI : DecidableEq I := Classical.decEq I
  induction n generalizing A with
  | zero=>simpa [gppwDyadicC] using gppwSignSchur_two A
  | succ n ih=>
    rw [show (2:ℝ)^(n+1+1)=2*2^(n+1) by rw [pow_succ,mul_comm]]
    exact gppwSignSchur_double (one_le_pow₀ (by norm_num:1≤(2:ℝ))) (gppwDyadicC_pos n).le ih A

/-- Matrix trace pairing moves a real-valued Schur multiplier to the
other factor without altering the symbol. -/
lemma gppwSignSchur_trace {I:Type*} [Fintype I] [LinearOrder I] (A B:Matrix I I ℂ):
    Matrix.trace (star B*gppwSignSchur A)=Matrix.trace (star (gppwSignSchur B)*A):=by
  unfold Matrix.trace Matrix.diag
  simp only [Matrix.mul_apply,Matrix.star_apply,gppwSignSchur]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [StarMul.star_mul,gppwOrderSign_star]
  ring

universe u

theorem gppwSignSchur_ge_two (p:ℝ) (hp:2≤p):
    ∃ C:ℝ,0<C∧∀ {I:Type u} [Fintype I] [LinearOrder I] (A:Matrix I I ℂ),
      @finiteSchatten I _ (Classical.decEq I) p (gppwSignSchur A)≤C * (@finiteSchatten I _ (Classical.decEq I) p A):=by
  by_cases h:p=2
  · subst p
    exact ⟨1,zero_lt_one,fun A=>by simpa using gppwSignSchur_two A⟩
  have hp':2<p:=lt_of_le_of_ne hp (Ne.symm h)
  obtain ⟨n,hn⟩:=exists_nat_gt p
  have hpow (k:ℕ):(k:ℝ)+2≤(2:ℝ)^(k+1):=by
    induction k with
    | zero=>norm_num
    | succ k ih=>rw [pow_succ];push_cast;nlinarith [Nat.cast_nonneg (α:=ℝ) k]
  let p1:ℝ:=2^(n+1)
  have hp1:p<p1:=hn.trans_le (by have h:=hpow n;dsimp[p1];linarith)
  have hp12:2<p1:=hp'.trans hp1
  let q:=p.conjExponent
  let q0:ℝ:=2
  let q1:=p1.conjExponent
  have hpq:p.HolderConjugate q:=Real.HolderConjugate.conjExponent (by linarith)
  have hpq0:(2:ℝ).HolderConjugate q0:=by dsimp[q0];norm_num [Real.holderConjugate_iff_eq_conjExponent,Real.conjExponent]
  have hpq1:p1.HolderConjugate q1:=Real.HolderConjugate.conjExponent (by linarith)
  let θ:ℝ:=(1/2-1/p)/(1/2-1/p1)
  have hden:0<(1/2:ℝ)-1/p1:=sub_pos.mpr (one_div_lt_one_div_of_lt (by norm_num) hp12)
  have hθ:0≤θ∧θ≤1:=by
    constructor
    · exact div_nonneg (sub_nonneg.mpr (one_div_le_one_div_of_le (by norm_num) hp)) hden.le
    · dsimp[θ];apply (div_le_one hden).2
      linarith [one_div_le_one_div_of_le (by linarith:0<p) hp1.le]
  have hrel:1/p=(1-θ)/2+θ/p1:=by
    have ht:=div_mul_cancel₀ ((1/2:ℝ)-1/p) hden.ne'
    change θ*(1/2-1/p1)=1/2-1/p at ht
    calc
      _=1/2-θ*(1/2-1/p1):=by rw [ht];ring
      _=_:=by ring
  let C:=gppwDyadicC n+1
  have hC:0<C:=by dsimp[C];linarith [gppwDyadicC_pos n]
  refine ⟨2*C,by positivity,?_⟩
  intro I hI hOrd A
  letI : DecidableEq I := Classical.decEq I
  let T:Matrix I I ℂ→ₗ[ℂ]Matrix I I ℂ:=
    { toFun:=gppwSignSchur
      map_add':=gppwSignSchur_add
      map_smul':=by intro c B;ext i j;simp [gppwSignSchur,Matrix.smul_apply,smul_eq_mul];ring }
  have hT0 (B:Matrix I I ℂ):finiteSchatten 2 (T B)≤C*finiteSchatten 2 B:=
    (gppwSignSchur_two B).trans (le_mul_of_one_le_left (finiteSchatten_nonneg _ _) (by dsimp[C];linarith [gppwDyadicC_pos n]))
  have hT1 (B:Matrix I I ℂ):finiteSchatten p1 (T B)≤C*finiteSchatten p1 B:=
    (gppwSignSchur_dyadic n B).trans (mul_le_mul_of_nonneg_right (by dsimp[C];linarith) (finiteSchatten_nonneg _ _))
  exact gppw_interpolate hpq hpq0 hpq1 hθ hrel hC T hT0 hT1 A

theorem gppwSignSchur_all (p:ℝ) (hp:1<p):
    ∃ C:ℝ,0<C∧∀ {I:Type u} [Fintype I] [LinearOrder I] (A:Matrix I I ℂ),
      @finiteSchatten I _ (Classical.decEq I) p (gppwSignSchur A)≤C * (@finiteSchatten I _ (Classical.decEq I) p A):=by
  by_cases hp2:2≤p
  · exact gppwSignSchur_ge_two p hp2
  · let q:=p.conjExponent
    have hpq:p.HolderConjugate q:=Real.HolderConjugate.conjExponent hp
    have hq:2≤q:=by
      change 2≤p/(p-1)
      apply (le_div_iff₀ (by linarith:0<p-1)).2
      linarith
    obtain ⟨C,hC,h⟩:=gppwSignSchur_ge_two q hq
    refine ⟨2*C,by positivity,?_⟩
    intro I hI hOrd A
    letI : DecidableEq I := Classical.decEq I
    obtain ⟨B,hB,hpair⟩:=gppw_norming_matrix (gppwSignSchur A) hpq
    rw [←hpair,gppwSignSchur_trace]
    have htrace:=gppw_trace_pair_bound (gppwSignSchur B) A hpq.symm
    have hh:finiteSchatten q (gppwSignSchur B)≤C:=(h B).trans
      (by simpa using mul_le_mul_of_nonneg_left hB hC.le)
    exact (Complex.re_le_norm _).trans (htrace.trans
      (by nlinarith [mul_le_mul_of_nonneg_right hh (finiteSchatten_nonneg p A)]))

-- Auxiliary axiom audit in scripts/auxiliary.json
end
end R407

end

/-! ## R407.ActualFiniteZeroExtend -/

@[expose] public section
namespace R407
open Filter Set Matrix
open scoped ENNReal InnerProductSpace Topology Matrix.Norms.L2Operator ContinuousFunctionalCalculus CStarAlgebra ComplexOrder
noncomputable section
open Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 300000
variable {I J:Type*} [Fintype I] [Fintype J]
variable (e:J↪I)

def inclusionMatrix : Matrix I J ℂ := fun i j=>if i=e j then 1 else 0

lemma inclusionMatrix_iso : (inclusionMatrix e)ᴴ*inclusionMatrix e=1 := by
  classical
  ext i j
  rw [Matrix.mul_apply]
  by_cases hij:i=j
  · subst j
    rw [Finset.sum_eq_single (e i)]
    · simp [inclusionMatrix]
    · intro k hk hne; simp [inclusionMatrix,hne]
    · simp
  · rw [Matrix.one_apply_ne hij]
    apply Finset.sum_eq_zero
    intro k hk
    by_cases h1:k=e i <;> by_cases h2:k=e j
    · exact False.elim (hij (e.injective (h1.symm.trans h2)))
    · simp [inclusionMatrix,h1,h2,hij]
    · simp [inclusionMatrix,h1]
    · simp [inclusionMatrix,h1]

def matrixZeroExtend (A:Matrix J J ℂ) : Matrix I I ℂ :=
  inclusionMatrix e*A*(inclusionMatrix e)ᴴ

lemma matrixZeroExtend_on (A:Matrix J J ℂ) (i j:J) :
    matrixZeroExtend e A (e i) (e j)=A i j := by
  unfold matrixZeroExtend
  rw [Matrix.mul_apply,Finset.sum_eq_single j]
  · simp only [Matrix.conjTranspose_apply,inclusionMatrix,if_pos rfl,map_one,mul_one]
    rw [Matrix.mul_apply,Finset.sum_eq_single i]
    · simp [inclusionMatrix]
    · intro k hk hki; simp [inclusionMatrix,e.injective.eq_iff,Ne.symm hki]
    · simp
  · intro s hs hne
    have h:e j≠e s:=fun he=>hne (e.injective he.symm)
    simp [inclusionMatrix,h]
  · simp

lemma matrixZeroExtend_off_row (A:Matrix J J ℂ) (i j:I) (hi:i∉Set.range e):
    matrixZeroExtend e A i j=0 := by
  unfold matrixZeroExtend
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro k hk
  have h:(inclusionMatrix e*A) i k=0:=by
    rw [Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro s hs
    have hn:i≠e s:=fun h=>hi ⟨s,h.symm⟩
    simp [inclusionMatrix,hn]
  rw [h,zero_mul]

lemma matrixZeroExtend_off_col (A:Matrix J J ℂ) (i j:I) (hj:j∉Set.range e):
    matrixZeroExtend e A i j=0 := by
  unfold matrixZeroExtend
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro k hk
  have hn:j≠e k:=fun h=>hj ⟨k,h.symm⟩
  simp [inclusionMatrix,hn]

/-- Actual nonunital star-algebra zero extension along a genuine isometric
coordinate inclusion. -/
def matrixZeroExtendHom:Matrix J J ℂ→⋆ₙₐ[ℂ]Matrix I I ℂ where
  toFun:=matrixZeroExtend e
  map_zero':=by simp [matrixZeroExtend]
  map_add':=by intro A B;simp [matrixZeroExtend,Matrix.mul_add,Matrix.add_mul]
  map_mul':=by
    intro A B
    unfold matrixZeroExtend
    simp only [Matrix.mul_assoc]
    rw [←Matrix.mul_assoc (inclusionMatrix e)ᴴ (inclusionMatrix e) (B*(inclusionMatrix e)ᴴ),inclusionMatrix_iso,Matrix.one_mul]
  map_smul':=by intro r A;simp [matrixZeroExtend,Matrix.mul_smul,Matrix.smul_mul]
  map_star':=by
    intro A
    unfold matrixZeroExtend
    change inclusionMatrix e*Aᴴ*(inclusionMatrix e)ᴴ=(inclusionMatrix e*A*(inclusionMatrix e)ᴴ)ᴴ
    rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc]

lemma matrixZeroExtend_trace (A:Matrix J J ℂ) :
    Matrix.trace (matrixZeroExtend e A)=Matrix.trace A := by
  unfold matrixZeroExtend
  rw [Matrix.trace_mul_comm,←Matrix.mul_assoc,inclusionMatrix_iso,Matrix.one_mul]

lemma matrixZeroExtend_cfc (A:Matrix J J ℂ) (hA:IsSelfAdjoint A) (f:ℝ→ℝ)
    (hf:Continuous f) (hf0:f 0=0):
    matrixZeroExtend e (cfc f A)=cfc f (matrixZeroExtend e A) := by
  let φ:=matrixZeroExtendHom e
  let L:Matrix J J ℂ→ₗ[ℂ]Matrix I I ℂ:=
    {toFun:=φ,map_add':=fun a b=>map_add φ a b,map_smul':=fun c a=>map_smul φ c a}
  have hφ:Continuous φ:=L.continuous_of_finiteDimensional
  have hh:=φ.map_cfcₙ f A hf.continuousOn hf0 hφ hA (hA.map φ)
  rw [cfcₙ_eq_cfc hf.continuousOn hf0,cfcₙ_eq_cfc hf.continuousOn hf0] at hh
  exact hh

/-- Exact finite Schatten p norm invariance when extending by zero along an
arbitrary finite injective label map. This is the consistency needed to
construct the actual finite-rank Schatten core over countable Γ. -/
theorem finiteSchatten_zero_extend (A:Matrix J J ℂ) {p:ℝ}(hp:0<p):
    finiteSchatten p (matrixZeroExtend e A)=finiteSchatten p A := by
  let φ:=matrixZeroExtendHom e
  have he:φ (star A*A)=star (φ A)*φ A:=by rw [map_mul,map_star]
  change matrixZeroExtend e (star A*A)=star (matrixZeroExtend e A)*matrixZeroExtend e A at he
  have hf:Continuous (fun t:ℝ=>t^(p/2)):=Real.continuous_rpow_const (by positivity)
  apply (Real.rpow_left_inj (finiteSchatten_nonneg p _) (finiteSchatten_nonneg p _) hp.ne').mp
  rw [finiteSchatten_pow_trace _ hp,finiteSchatten_pow_trace A hp,←he,
    ←matrixZeroExtend_cfc e _ (IsSelfAdjoint.star_mul_self A) _ hf (Real.zero_rpow (by positivity)),
    matrixZeroExtend_trace]
end
end R407

end

/-! ## R407.ActualSchattenCore -/

@[expose] public section
namespace R407
open Set Filter Matrix
open scoped ENNReal
noncomputable section
open Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 300000
variable {Γ:Type*}
local instance coreLabelsDecEq (F:Finset Γ) : DecidableEq F := Classical.decEq _

def matrixCoreLabels (a:Γ×Γ→₀ℂ):Finset Γ :=
  a.support.image Prod.fst∪a.support.image Prod.snd

lemma matrixCoreLabels_mem (a:Γ×Γ→₀ℂ) (t s:Γ) (h:a (t,s)≠0):
    t∈matrixCoreLabels a∧s∈matrixCoreLabels a := by
  have hs:(t,s)∈a.support:=Finsupp.mem_support_iff.mpr h
  exact ⟨Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(t,s),hs,rfl⟩),
    Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(t,s),hs,rfl⟩)⟩

def matrixOnLabels (a:Γ×Γ→₀ℂ) (F:Finset Γ):Matrix F F ℂ :=
  fun i j=>a (i.val,j.val)

def labelInclusion {F G:Finset Γ} (hFG:F⊆G):F↪G :=
  ⟨fun x=>⟨x.val,hFG x.property⟩,fun _ _ h=>Subtype.ext (congrArg (fun z:G=>z.val) h)⟩

lemma matrixOnLabels_extend (a:Γ×Γ→₀ℂ) {F G:Finset Γ}
    (hAF:matrixCoreLabels a⊆F) (hFG:F⊆G):
    matrixOnLabels a G=matrixZeroExtend (labelInclusion hFG) (matrixOnLabels a F) := by
  ext i j
  by_cases hi:i.val∈F
  · by_cases hj:j.val∈F
    · have hI:labelInclusion hFG ⟨i.val,hi⟩=i:=Subtype.ext rfl
      have hJ:labelInclusion hFG ⟨j.val,hj⟩=j:=Subtype.ext rfl
      have h:=matrixZeroExtend_on (labelInclusion hFG) (matrixOnLabels a F) ⟨i.val,hi⟩ ⟨j.val,hj⟩
      rw [hI,hJ] at h
      exact h.symm
    · have hR:j∉Set.range (labelInclusion hFG):=by
        rintro ⟨k,hk⟩
        exact hj (by rw [←hk];exact k.property)
      rw [matrixZeroExtend_off_col _ _ _ _ hR]
      by_contra hn
      exact hj (hAF (matrixCoreLabels_mem a i.val j.val hn).2)
  · have hR:i∉Set.range (labelInclusion hFG):=by
      rintro ⟨k,hk⟩
      exact hi (by rw [←hk];exact k.property)
    rw [matrixZeroExtend_off_row _ _ _ _ hR]
    by_contra hn
    exact hi (hAF (matrixCoreLabels_mem a i.val j.val hn).1)

def finitelySupportedSchattenPNorm (p:ℝ) (a:Γ×Γ→₀ℂ):ℝ :=
  finiteSchatten p (matrixOnLabels a (matrixCoreLabels a))

lemma finitelySupportedSchattenPNorm_on_labels {p:ℝ}(hp:0<p)(a:Γ×Γ→₀ℂ)
    (F:Finset Γ)(hAF:matrixCoreLabels a⊆F):
    finitelySupportedSchattenPNorm p a=finiteSchatten p (matrixOnLabels a F) := by
  unfold finitelySupportedSchattenPNorm
  rw [matrixOnLabels_extend a (Finset.Subset.refl _) hAF,finiteSchatten_zero_extend (labelInclusion hAF) _ hp]

lemma matrixCoreLabels_add (a b:Γ×Γ→₀ℂ):
    matrixCoreLabels (a+b)⊆matrixCoreLabels a∪matrixCoreLabels b := by
  have hs:(a+b).support⊆a.support∪b.support:=Finsupp.support_add
  unfold matrixCoreLabels
  intro t ht
  rcases Finset.mem_union.mp ht with ht|ht
  · obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp ht
    rcases Finset.mem_union.mp (hs hp) with ha|hb
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨p,ha,rfl⟩))
    · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨p,hb,rfl⟩))
  · obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp ht
    rcases Finset.mem_union.mp (hs hp) with ha|hb
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨p,ha,rfl⟩))
    · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨p,hb,rfl⟩))

lemma matrixCoreLabels_smul (c:ℂ)(a:Γ×Γ→₀ℂ):
    matrixCoreLabels (c•a)⊆matrixCoreLabels a := by
  have hs:(c•a).support⊆a.support:=Finsupp.support_smul
  unfold matrixCoreLabels
  exact Finset.union_subset_union (Finset.image_mono Prod.fst hs) (Finset.image_mono Prod.snd hs)

lemma finitelySupportedSchattenPNorm_triangle {p:ℝ}(hp:1≤p)(a b:Γ×Γ→₀ℂ):
    finitelySupportedSchattenPNorm p (a+b)≤finitelySupportedSchattenPNorm p a+finitelySupportedSchattenPNorm p b := by
  let F:=matrixCoreLabels a∪matrixCoreLabels b
  have hp0:0<p:=zero_lt_one.trans_le hp
  rw [finitelySupportedSchattenPNorm_on_labels hp0 (a+b) F (matrixCoreLabels_add a b),
    finitelySupportedSchattenPNorm_on_labels hp0 a F Finset.subset_union_left,
    finitelySupportedSchattenPNorm_on_labels hp0 b F Finset.subset_union_right]
  exact finiteSchatten_triangle (matrixOnLabels a F) (matrixOnLabels b F) hp

lemma finitelySupportedSchattenPNorm_smul {p:ℝ}(hp:0<p)(c:ℂ)(a:Γ×Γ→₀ℂ):
    finitelySupportedSchattenPNorm p (c•a)=‖c‖*finitelySupportedSchattenPNorm p a := by
  rw [finitelySupportedSchattenPNorm_on_labels hp (c•a) (matrixCoreLabels a) (matrixCoreLabels_smul c a)]
  exact finiteSchatten_smul c (matrixOnLabels a (matrixCoreLabels a)) hp

lemma finitelySupportedSchattenPNorm_definite {p:ℝ}(hp:0<p)(a:Γ×Γ→₀ℂ):
    finitelySupportedSchattenPNorm p a=0↔a=0 := by
  unfold finitelySupportedSchattenPNorm
  rw [finiteSchatten_definite _ hp]
  constructor
  · intro h
    ext p
    by_contra hn
    have hs:=matrixCoreLabels_mem a p.1 p.2 hn
    have he:=congrArg (fun A:Matrix (matrixCoreLabels a) (matrixCoreLabels a) ℂ=>
      A ⟨p.1,hs.1⟩ ⟨p.2,hs.2⟩) h
    exact hn he
  · rintro rfl
    ext i j
    rfl

/-- Type synonym for genuine finitely supported matrices on arbitrary labels,
with the proved Schatten norm rather than the usual function-space norm. -/
def ActualSchattenCore (Γ:Type*) (p:ℝ):Type _:=Γ×Γ→₀ℂ
instance (p:ℝ):AddCommGroup (ActualSchattenCore Γ p):=inferInstanceAs (AddCommGroup (Γ×Γ→₀ℂ))
instance (p:ℝ):Module ℂ (ActualSchattenCore Γ p):=inferInstanceAs (Module ℂ (Γ×Γ→₀ℂ))
instance (p:ℝ):Norm (ActualSchattenCore Γ p):=⟨fun a=>finitelySupportedSchattenPNorm p a⟩

def schattenNormedCore (p:ℝ) [Fact (1≤p)] : NormedSpace.Core ℂ (ActualSchattenCore Γ p) where
  norm_nonneg a:=finiteSchatten_nonneg p _
  norm_smul c a:=finitelySupportedSchattenPNorm_smul (zero_lt_one.trans_le (Fact.out:(1:ℝ)≤p)) c a
  norm_triangle a b:=finitelySupportedSchattenPNorm_triangle (Fact.out:(1:ℝ)≤p) a b
  norm_eq_zero_iff a:=finitelySupportedSchattenPNorm_definite (zero_lt_one.trans_le (Fact.out:(1:ℝ)≤p)) a

instance (p:ℝ) [Fact (1≤p)]:NormedAddCommGroup (ActualSchattenCore Γ p):=
  NormedAddCommGroup.ofCore (schattenNormedCore (Γ:=Γ) p)
instance (p:ℝ) [Fact (1≤p)]:NormedSpace ℂ (ActualSchattenCore Γ p):=
  NormedSpace.ofCore (schattenNormedCore (Γ:=Γ) p)

/-- Actual Banach completion of the legitimate finite Schatten matrix norm
space; the standard finite-coordinate construction of the Schatten class.
Identification with every bounded operator satisfying the trace condition
is a separate density theorem, not an assumed axiom. -/
abbrev ActualSchattenCompletion (Γ:Type*) (p:ℝ) [Fact (1≤p)]:Type _ :=
  UniformSpace.Completion (ActualSchattenCore Γ p)

end
end R407

end

/-! ## R407.ActualSchattenBoundedSchur -/

@[expose] public section
namespace R407
open Filter Set Matrix UniformSpace
open scoped ENNReal Topology
noncomputable section
open Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 300000
variable {Γ:Type*} [Group Γ]
local instance schurLabelsDecEq (F:Finset Γ) : DecidableEq F := Classical.decEq _

def coreSchur (m:Γ→ℂ) (a:Γ×Γ→₀ℂ) : Γ×Γ→₀ℂ :=
  Finsupp.onFinset a.support (fun z=>m (z.1*z.2⁻¹)*a z)
    (fun z hz=>Finsupp.mem_support_iff.mpr (fun he=>hz (by change m (z.1*z.2⁻¹)*a z=0;rw [he,mul_zero])))

@[simp] lemma coreSchur_apply (m:Γ→ℂ) (a:Γ×Γ→₀ℂ) (z:Γ×Γ):
    coreSchur m a z=m (z.1*z.2⁻¹)*a z := rfl
lemma coreSchur_support (m:Γ→ℂ) (a:Γ×Γ→₀ℂ):
    (coreSchur m a).support⊆a.support := Finsupp.support_onFinset_subset
lemma matrixCoreLabels_schur (m:Γ→ℂ) (a:Γ×Γ→₀ℂ):
    matrixCoreLabels (coreSchur m a)⊆matrixCoreLabels a := by
  unfold matrixCoreLabels
  exact Finset.union_subset_union (Finset.image_mono Prod.fst (coreSchur_support m a))
    (Finset.image_mono Prod.snd (coreSchur_support m a))

def finiteLabelSchur (m:Γ→ℂ)(F:Finset Γ)(A:Matrix F F ℂ):Matrix F F ℂ :=
  fun i j=>m (i.val*j.val⁻¹)*A i j

def finiteLabelSchurBound (m:Γ→ℂ) (p C:ℝ) : Prop :=
  ∀(F:Finset Γ)(A:Matrix F F ℂ),
    finiteSchatten p (finiteLabelSchur m F A)≤C*finiteSchatten p A

lemma coreSchur_bound (m:Γ→ℂ) {p C:ℝ} (hp:0<p)
    (h:finiteLabelSchurBound m p C) (a:Γ×Γ→₀ℂ):
    finitelySupportedSchattenPNorm p (coreSchur m a)≤C*finitelySupportedSchattenPNorm p a := by
  let F:=matrixCoreLabels a
  rw [finitelySupportedSchattenPNorm_on_labels hp _ F (matrixCoreLabels_schur m a),
    finitelySupportedSchattenPNorm_on_labels hp a F (Finset.Subset.refl _)]
  exact h F (matrixOnLabels a F)

section Completion
variable (m:Γ→ℂ) (p:ℝ) [Fact (1≤p)]

def coreSchurLinear : ActualSchattenCore Γ p→ₗ[ℂ]ActualSchattenCore Γ p where
  toFun:=coreSchur m
  map_add':=by
    intro a b
    change Γ×Γ→₀ℂ at a b
    change coreSchur m (a+b)=coreSchur m a+coreSchur m b
    ext z
    change m (z.1*z.2⁻¹)*((a:Γ×Γ→₀ℂ) z+(b:Γ×Γ→₀ℂ) z)=m (z.1*z.2⁻¹)*(a:Γ×Γ→₀ℂ) z+m (z.1*z.2⁻¹)*(b:Γ×Γ→₀ℂ) z
    ring
  map_smul':=by
    intro c a
    change Γ×Γ→₀ℂ at a
    change coreSchur m (c•a)=c•coreSchur m a
    ext z
    change m (z.1*z.2⁻¹)*(c*(a:Γ×Γ→₀ℂ) z)=c*(m (z.1*z.2⁻¹)*(a:Γ×Γ→₀ℂ) z)
    ring

def coreSchurContinuous {C:ℝ}(h:finiteLabelSchurBound m p C):
    ActualSchattenCore Γ p→L[ℂ]ActualSchattenCore Γ p :=
  (coreSchurLinear m p).mkContinuous C (coreSchur_bound m (zero_lt_one.trans_le (Fact.out:(1:ℝ)≤p)) h)

lemma coreSchurContinuous_bound {C:ℝ}(hC:0≤C)(h:finiteLabelSchurBound m p C):
    ‖coreSchurContinuous m p h‖≤C :=
  LinearMap.mkContinuous_norm_le _ hC _

def coreSchurAdd {C:ℝ}(h:finiteLabelSchurBound m p C):
    NormedAddGroupHom (ActualSchattenCore Γ p) (ActualSchattenCore Γ p) :=
  (coreSchurLinear m p).toAddMonoidHom.mkNormedAddGroupHom C
    (coreSchur_bound m (zero_lt_one.trans_le (Fact.out:(1:ℝ)≤p)) h)

/-- Genuine continuous extension of the finite Schatten action to its
Banach completion, without assuming any action on arbitrary infinite
matrices or their norm. -/
def completedSchurAdd {C:ℝ}(h:finiteLabelSchurBound m p C):
    NormedAddGroupHom (ActualSchattenCompletion Γ p) (ActualSchattenCompletion Γ p) :=
  (coreSchurAdd m p h).completion

@[simp] lemma completedSchurAdd_coe {C:ℝ}(h:finiteLabelSchurBound m p C)
    (a:ActualSchattenCore Γ p):
    completedSchurAdd m p h (a:ActualSchattenCompletion Γ p)=
      ((coreSchurLinear m p a:ActualSchattenCore Γ p):ActualSchattenCompletion Γ p) :=
  NormedAddGroupHom.completion_coe _ _

def completedSchur {C:ℝ}(h:finiteLabelSchurBound m p C):
    ActualSchattenCompletion Γ p→L[ℂ]ActualSchattenCompletion Γ p where
  toFun:=completedSchurAdd m p h
  map_add':=(completedSchurAdd m p h).map_add'
  map_smul':=by
    intro c a
    let F:=completedSchurAdd m p h
    change F (c•a)=c•F a
    refine UniformSpace.Completion.induction_on a ?_ ?_
    · exact isClosed_eq (F.continuous.comp (continuous_const_smul c))
        ((continuous_const_smul c).comp F.continuous)
    · intro x
      change completedSchurAdd m p h (c•(x:ActualSchattenCompletion Γ p))=c•completedSchurAdd m p h x
      rw [←UniformSpace.Completion.coe_smul,completedSchurAdd_coe,completedSchurAdd_coe,map_smul,
        UniformSpace.Completion.coe_smul]
  cont:=(completedSchurAdd m p h).continuous

theorem completedSchur_norm_le {C:ℝ}(hC:0≤C)(h:finiteLabelSchurBound m p C) :
    ‖completedSchur m p h‖≤C := by
  apply ContinuousLinearMap.opNorm_le_bound _ hC
  intro x
  have he:=NormedAddGroupHom.le_opNorm (completedSchurAdd m p h) x
  apply he.trans
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg x)
  unfold completedSchurAdd
  rw [NormedAddGroupHom.norm_completion]
  exact (coreSchurAdd m p h).opNorm_le_bound hC (coreSchur_bound m (zero_lt_one.trans_le (Fact.out:(1:ℝ)≤p)) h)

end Completion
end
end R407

end

/-! ## R407.GPPWPhaseSchur -/

@[expose] public section
namespace R407
open Filter Set Matrix
open scoped ENNReal InnerProductSpace Topology Matrix.Norms.L2Operator ContinuousFunctionalCalculus CStarAlgebra ComplexOrder
noncomputable section
open Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 300000
universe u v
variable {I:Type u} [Fintype I]

def gppwKeySchur {J:Type v} [LinearOrder J] (key:I→J) (A:Matrix I I ℂ):Matrix I I ℂ:=
  fun i j=>gppwOrderSign (key i) (key j)*A i j

/-- Total lex order with a finite auxiliary index separates repeated keys.
Subtracting block pinching erases the artificial within-key order. -/
theorem gppwKeySchur_bound {p C:ℝ} (hp:1≤p) (hC:0≤C)
    (h:∀ {K:Type u} [Fintype K] [LinearOrder K] (A:Matrix K K ℂ),
      @finiteSchatten K _ (Classical.decEq K) p (gppwSignSchur A)≤C*(@finiteSchatten K _ (Classical.decEq K) p A))
    {J:Type v} [LinearOrder J] (key:I→J) (A:Matrix I I ℂ):
    finiteSchatten p (gppwKeySchur key A)≤2*C*finiteSchatten p A:=by
  let e:=Fintype.equivFin I
  let f:I→J×ₗ(Fin (Fintype.card I)):=fun i=>toLex (key i,e i)
  have hf:Function.Injective f:=by
    intro i j hij
    exact e.injective (congrArg Prod.snd (toLex.injective hij))
  letI : LinearOrder I:=LinearOrder.lift' f hf
  letI : DecidableEq I:=Classical.decEq I
  have hlt (i j:I):i<j↔key i<key j∨key i=key j∧e i<e j:=by
    change f i<f j↔_
    exact Prod.Lex.toLex_lt_toLex
  have hsame (i j:I) (hij:key i≠key j):gppwOrderSign i j=gppwOrderSign (key i) (key j):=by
    rcases lt_or_gt_of_ne hij with hh|hh
    · rw [gppwOrderSign_lt ((hlt i j).mpr (Or.inl hh)),gppwOrderSign_lt hh]
    · rw [gppwOrderSign_gt ((hlt j i).mpr (Or.inl hh)),gppwOrderSign_gt hh]
  let H:=gppwSignSchur A
  have he:gppwKeySchur key A=H-gppwBlockPinch key H:=by
    ext i j
    simp only [gppwKeySchur,Matrix.sub_apply,gppwBlockPinch,H,gppwSignSchur]
    by_cases hij:key i=key j
    · simp [hij]
    · simp [hij,hsame i j hij]
  rw [he,sub_eq_add_neg]
  have hp0:0<p:=zero_lt_one.trans_le hp
  have htri:=finiteSchatten_triangle H (-gppwBlockPinch key H) hp
  rw [←neg_one_smul ℂ,finiteSchatten_smul _ _ hp0] at htri
  simp only [norm_neg,norm_one,one_mul,neg_one_smul] at htri
  have hpinch:=gppwBlockPinch_contract key H hp
  have hH:finiteSchatten p H≤C*finiteSchatten p A:=h A
  linarith

/-- Unitary diagonal phase multiplication on the left/right. -/
lemma gppwPhaseDiag_unitary (z:I→ℂ) (hz:∀i,‖z i‖=1):
    star (Matrix.diagonal z)*Matrix.diagonal z=1:=by
  rw [Matrix.star_eq_conjTranspose,Matrix.diagonal_conjTranspose,Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases hij:i=j
  · subst j
    simp only [Matrix.diagonal_apply_eq,Matrix.one_apply_eq,Pi.star_apply,Complex.star_def,
      ←Complex.normSq_eq_conj_mul_self,Complex.normSq_eq_norm_sq,hz,one_pow,Complex.ofReal_one]
  · simp [Matrix.diagonal_apply,hij,Matrix.one_apply_ne hij]

lemma gppwPhaseDiag_unitary' (z:I→ℂ) (hz:∀i,‖z i‖=1):
    Matrix.diagonal z*star (Matrix.diagonal z)=1:=by
  rw [Matrix.star_eq_conjTranspose,Matrix.diagonal_conjTranspose,Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases hij:i=j
  · subst j
    simp only [Matrix.diagonal_apply_eq,Matrix.one_apply_eq,Pi.star_apply,Complex.star_def]
    rw [mul_comm,←Complex.normSq_eq_conj_mul_self,Complex.normSq_eq_norm_sq,hz,one_pow,Complex.ofReal_one]
  · simp [Matrix.diagonal_apply,hij,Matrix.one_apply_ne hij]

def gppwFreePhaseSchur (w:I→FreeRankTwo) (A:Matrix I I ℂ):Matrix I I ℂ:=
  fun i j=>freePhaseSymbol Complex.I (w i*(w j)⁻¹)*A i j

/-- Completely bounded phase at i, uniformly for arbitrary finite label
maps including repeats. The argument uses actual inverse reduced words. -/
theorem gppwFreePhaseSchur_all (p:ℝ) (hp:1<p):
    ∃ C:ℝ,0<C∧∀ {K:Type u} [Fintype K] (w:K→FreeRankTwo) (A:Matrix K K ℂ),
      finiteSchatten p (gppwFreePhaseSchur w A)≤C*finiteSchatten p A:=by
  obtain ⟨D,hD,h⟩:=gppwSignSchur_all.{u} p hp
  refine ⟨4*D^2+1,by positivity,?_⟩
  intro K hK w A
  let word:K→List Letter:=fun i=>(w i)⁻¹.toWord
  let base:K→List ℕ:=fun i=>gppwCodeWord false false (word i)
  let alt:K→List ℕ:=fun i=>gppwCodeWord true false (word i)
  let z:K→ℂ:=fun i=>Complex.I^(FreeGroup.norm (w i))
  let z':K→ℂ:=fun i=>(-1:ℂ)^(word i).length
  let R:Matrix K K ℂ:=fun i j=>(-1:ℂ)^gppwLcp (word i) (word j)*A i j
  let B:=gppwKeySchur base (gppwKeySchur alt A)
  let E:=Matrix.diagonal z'*gppwBlockPinch word A
  have hR:R=B+E:=by
    ext i j
    change (-1:ℂ)^gppwLcp (word i) (word j)*A i j=
      gppwOrderSign (base i) (base j)*(gppwOrderSign (alt i) (alt j)*A i j)+E i j
    have hprod:=gppwCodeWord_sign_product (word i) (word j) false
    have hE:E i j=z' i*(if word i=word j then A i j else 0):=by
      simp [E,gppwBlockPinch,Matrix.diagonal_mul]
    rw [←mul_assoc,hE]
    change gppwOrderSign (base i) (base j)*gppwOrderSign (alt i) (alt j)=_ at hprod
    rw [hprod]
    by_cases hij:word i=word j
    · have hL:gppwLcp (word i) (word j)=(word i).length:=by rw [←hij,gppwLcp_self]
      rw [if_pos hij,hL,if_pos hij]
      simp [z']
    · simp [hij]
  have hB:finiteSchatten p B≤4*D^2*finiteSchatten p A:=by
    have h1:=gppwKeySchur_bound hp.le hD.le h alt A
    have h2:=gppwKeySchur_bound hp.le hD.le h base (gppwKeySchur alt A)
    exact h2.trans (by nlinarith [mul_le_mul_of_nonneg_left h1 (by positivity:0≤2*D)])
  have hE:finiteSchatten p E≤finiteSchatten p A:=by
    have hz' (i:K):‖z' i‖=1:=by simp [z',norm_pow]
    rw [show E=Matrix.diagonal z'*gppwBlockPinch word A from rfl,
      finiteSchatten_unitary_left _ _ (gppwPhaseDiag_unitary z' hz') (by linarith)]
    exact gppwBlockPinch_contract word A hp.le
  have hphase:gppwFreePhaseSchur w A=Matrix.diagonal z*R*Matrix.diagonal z:=by
    ext i j
    rw [Matrix.mul_diagonal,Matrix.diagonal_mul]
    change freePhaseSymbol Complex.I (w i*(w j)⁻¹)*A i j=z i*((-1:ℂ)^gppwLcp (word i) (word j)*A i j)*z j
    rw [gppw_i_phase]
    dsimp[z,word]
    ring
  have hz (i:K):‖z i‖=1:=by simp [z,norm_pow,Complex.norm_I]
  rw [hphase,finiteSchatten_unitary_right _ _ (gppwPhaseDiag_unitary' z hz) (by linarith),
    finiteSchatten_unitary_left _ _ (gppwPhaseDiag_unitary z hz) (by linarith),hR]
  exact (finiteSchatten_triangle B E hp.le).trans (by nlinarith)

theorem gppw_actual_SchurCoreCbBounded (p:ℝ) (hp:1<p):
    SchurCoreCbBounded p (freePhaseSymbol Complex.I):=by
  obtain ⟨C,hC,h⟩:=gppwFreePhaseSchur_all.{0} p hp
  refine ⟨C,hC.le,?_⟩
  intro n k i A
  have hh:=h (fun x:Fin n×Fin k=>i x.1) A
  exact hh

theorem gppw_actual_finiteLabelSchurBound (p:ℝ) (hp:1<p):
    ∃ C:ℝ,0<C∧finiteLabelSchurBound (freePhaseSymbol Complex.I) p C:=by
  obtain ⟨C,hC,h⟩:=gppwFreePhaseSchur_all.{0} p hp
  refine ⟨C,hC,?_⟩
  intro F A
  exact h (fun x:F=>x.val) A

theorem gppw_actual_product_finiteLabelSchurBound {Γ:Type} [Group Γ] (p:ℝ) (hp:1<p):
    ∃ C:ℝ,0<C∧finiteLabelSchurBound (fun z:FreeRankTwo×Γ=>freePhaseSymbol Complex.I z.1) p C:=by
  obtain ⟨C,hC,h⟩:=gppwFreePhaseSchur_all.{0} p hp
  refine ⟨C,hC,?_⟩
  intro F A
  exact h (fun x:F=>x.val.1) A

-- Auxiliary axiom audit in scripts/auxiliary.json
-- Auxiliary axiom audit in scripts/auxiliary.json
-- Auxiliary axiom audit in scripts/auxiliary.json
end
end R407

end

/-! ## R407.GPPWScale -/

@[expose] public section
namespace R407
noncomputable section
lemma gppw_exists_small_pow {a b:ℝ} (ha:0<a) (hb:0<b) :
    ∃ ε:ℝ,0<ε ∧ ε<1/2 ∧ ε^a<b := by
  let ε := min (1/4:ℝ) ((b/2)^(1/a))
  have he : 0<ε := lt_min (by norm_num) (Real.rpow_pos_of_pos (by positivity) _)
  refine ⟨ε,he,(min_le_left _ _).trans_lt (by norm_num),?_⟩
  have h := Real.rpow_le_rpow he.le (min_le_right (1/4:ℝ) ((b/2)^(1/a))) ha.le
  rw [← Real.rpow_mul (by positivity),show 1/a*a=1 by field_simp,Real.rpow_one] at h
  exact h.trans_lt (by linarith)

lemma gppw_choose_scale {a B D:ℝ} (ha:0<a) (hB:0<B) (hD:0≤D):
    ∃ ε:ℝ,0<ε ∧ ε<1/2 ∧ D*ε^a<B := by
  obtain ⟨ε,he,he2,h⟩:=gppw_exists_small_pow ha (div_pos hB (by linarith:0<D+1))
  refine ⟨ε,he,he2,?_⟩
  have h1:= (lt_div_iff₀ (by linarith:0<D+1)).mp h
  nlinarith [Real.rpow_pos_of_pos he a]

lemma gppw_ratio_normalize {p C a b W:ℝ} (hp:0<p) (hC:0≤C) (ha:0≤a) (hb:0≤b) (hW:0<W)
    (h:C^p*a<b) : C*(a/W)^(1/p)<(b/W)^(1/p) := by
  have h' : C^p*(a/W)<b/W := by rw [←mul_div_assoc]; exact div_lt_div_of_pos_right h hW
  have hn:=Real.rpow_lt_rpow (mul_nonneg (Real.rpow_nonneg hC _) (div_nonneg ha hW.le)) h' (show 0<1/p by positivity)
  rw [Real.mul_rpow (Real.rpow_nonneg hC _) (div_nonneg ha hW.le),← Real.rpow_mul hC,
    show p*(1/p)=1 by field_simp,Real.rpow_one] at hn
  exact hn


lemma gppw_ratio_from_scale {p C A B β δ:ℝ} (hC:0≤C) (hA:0≤A) (hB:0<B) (hδ:0<δ)
    (F G:ℝ→ℝ)
    (hF:∀ ε:ℝ,0<ε→ε<1/2→F ε≤A*ε^(β+δ))
    (hG:∀ ε:ℝ,0<ε→ε<1/2→B*ε^β≤G ε) :
    ∃ ε:ℝ,0<ε ∧ ε<1/2 ∧ C^p*F ε<G ε := by
  obtain ⟨ε,he,he2,hs⟩:=gppw_choose_scale hδ hB
    (mul_nonneg (Real.rpow_nonneg hC p) hA)
  refine ⟨ε,he,he2,?_⟩
  calc
    C^p*F ε ≤ C^p*(A*ε^(β+δ)) := mul_le_mul_of_nonneg_left (hF ε he he2) (Real.rpow_nonneg hC p)
    _ = (C^p*A*ε^δ)*ε^β := by rw [Real.rpow_add he]; ring
    _ < B*ε^β := mul_lt_mul_of_pos_right hs (Real.rpow_pos_of_pos he β)
    _ ≤ G ε := hG ε he he2

end
end R407

end

/-! ## R407.GPPWFiniteWitness -/

@[expose] public section
namespace R407
open MeasureTheory Filter Topology
noncomputable section

/-- Any strict scalar resolvent ratio gives a genuine finite free-group
Fourier polynomial with the strict corresponding actual tracial norm ratio.
There is no limit object substituted for the finite witness. -/
theorem gppw_finite_witness_from_energy_ratio {p C:ℝ} (hp:0<p) (hC:0≤C) (z:ℂ)
    (hz:‖z‖<1) (hiz:‖Complex.I*z‖<1)
    (hE:C^p*(∫ θ in (0:ℝ)..Real.pi,‖gppwResolvent z θ‖^p*gppwWeight θ) <
      ∫ θ in (0:ℝ)..Real.pi,‖gppwResolvent (Complex.I*z) θ‖^p*gppwWeight θ) :
    ∃ f:FreeRankTwo→₀ℂ,
      C*groupCoreLp p f < groupCoreLp p (fourierCoefficients (freePhaseSymbol Complex.I) f) := by
  have hN (v:ℂ):0 ≤ ∫ θ in (0:ℝ)..Real.pi,‖gppwResolvent v θ‖^p*gppwWeight θ := by
    apply intervalIntegral.integral_nonneg Real.pi_pos.le
    intro θ hθ
    exact mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (gppwWeight_nonneg _)
  have hstrict:=gppw_ratio_normalize hp hC (hN z) (hN (Complex.I*z)) gppwWeightMass_pos hE
  have hlim1 := (gppwSeriesLp_limit hp hz).const_mul C
  have hlim2 := gppwSeriesLp_limit hp hiz
  obtain ⟨N,hN⟩:=(hlim1.eventually_lt hlim2 hstrict).exists
  refine ⟨gppwSeriesCoeffs (N+3) z,?_⟩
  rw [gppwSeries_phase]
  exact hN

-- Auxiliary axiom audit in scripts/auxiliary.json
end
end R407

end

/-! ## R407.GPPWEnergyComparison -/

@[expose] public section
namespace R407
open Filter Topology MeasureTheory
noncomputable section

lemma gppw_integral_exponent_comparison {p r:ℝ} (hp:0<p) (hpr:p≤r) {z:ℂ} (hz:‖z‖<1):
    (∫ θ in (0:ℝ)..Real.pi,‖gppwResolvent z θ‖^p*gppwWeight θ)
      ≤ gppwWeightMass+∫ θ in (0:ℝ)..Real.pi,‖gppwResolvent z θ‖^r*gppwWeight θ := by
  have hr:0<r:=hp.trans_le hpr
  have hR : Continuous (gppwResolvent z) := by
    unfold gppwResolvent
    apply continuous_const.div _ (gppwDen_ne hz)
    unfold gppwDen
    fun_prop
  have hcont (q:ℝ) (hq:0<q) : Continuous (fun θ:ℝ=>‖gppwResolvent z θ‖^q*gppwWeight θ) :=
    ((Real.continuous_rpow_const hq.le).comp hR.norm).mul gppwWeight_cont
  unfold gppwWeightMass
  rw [←intervalIntegral.integral_add (gppwWeight_cont.intervalIntegrable _ _) ((hcont r hr).intervalIntegrable _ _)]
  apply intervalIntegral.integral_mono_on Real.pi_pos.le ((hcont p hp).intervalIntegrable _ _)
    ((gppwWeight_cont.add (hcont r hr)).intervalIntegrable _ _)
  intro θ hθ
  have h : ‖gppwResolvent z θ‖^p ≤ 1+‖gppwResolvent z θ‖^r := by
    by_cases ha:‖gppwResolvent z θ‖≤1
    · have h1 := Real.rpow_le_rpow (norm_nonneg _) ha hp.le
      rw [Real.one_rpow] at h1
      linarith [Real.rpow_nonneg (norm_nonneg (gppwResolvent z θ)) r]
    · have h1 := Real.rpow_le_rpow_of_exponent_le (le_of_not_ge ha) hpr
      linarith
  have hh := mul_le_mul_of_nonneg_right h (gppwWeight_nonneg θ)
  change ‖gppwResolvent z θ‖^p * gppwWeight θ ≤ gppwWeight θ + ‖gppwResolvent z θ‖^r * gppwWeight θ
  linarith

lemma gppw_integral_imag_neg (p ρ:ℝ):
    (∫ θ in (0:ℝ)..Real.pi,‖gppwResolvent (-Complex.I*(ρ:ℂ)) θ‖^p*gppwWeight θ)
    = ∫ θ in (0:ℝ)..Real.pi,‖gppwResolvent (Complex.I*(ρ:ℂ)) θ‖^p*gppwWeight θ := by
  have h (θ:ℝ): gppwResolvent (-Complex.I*(ρ:ℂ)) θ =
      star (gppwResolvent (Complex.I*(ρ:ℂ)) θ) := by
    unfold gppwResolvent gppwDen
    simp [star_div₀,star_sub,star_mul,star_pow]
    rw [←Complex.ofReal_cos]
    simp only [Complex.conj_ofReal]
    congr 1 <;> ring
  simp_rw [h,norm_star]

-- Auxiliary axiom audit in scripts/auxiliary.json
-- Auxiliary axiom audit in scripts/auxiliary.json
end
end R407

end

/-! ## R407.GPPWScalarRatio -/

@[expose] public section
namespace R407
noncomputable section

/-- Algebraic receiver of the two regimes of scalar resolvent Lp energies.
The actual integrals furnishing these bounds are separately proved. -/
theorem gppw_scalar_ratio_lt_two
    (E : ℝ→ℂ→ℝ) (W:ℝ) (hW:0<W)
    (hmono:∀ {p r ε:ℝ},0<p→p≤r→0<ε→ε<1/2→
      E p ((1-ε:ℝ):ℂ)≤W+E r ((1-ε:ℝ):ℂ))
    (hUpper:∀ {r ε:ℝ},3/2<r→0<ε→ε<1/2→
      E r ((1-ε:ℝ):ℂ) ≤ ((16:ℝ)^r/(2*r-3))*ε^(3-2*r))
    (hLower:∀ {p ε:ℝ},0<p→0<ε→ε<1/2→
      (4:ℝ)^(-p)/16*ε^(1-p) ≤ E p (Complex.I*((1-ε:ℝ):ℂ)))
    {p C:ℝ} (hp:1<p) (hp2:p<2) (hC:0≤C):
    ∃ ε:ℝ,0<ε ∧ ε<1/2 ∧ C^p*E p ((1-ε:ℝ):ℂ) < E p (Complex.I*((1-ε:ℝ):ℂ)) := by
  let r:= (max (3/2:ℝ) p + (p+2)/2)/2
  have hmid : max (3/2:ℝ) p < (p+2)/2 := max_lt (by linarith) (by linarith)
  have hr1 : 3/2<r := (le_max_left (3/2:ℝ) p).trans_lt (by unfold r; linarith)
  have hpr : p≤r := (le_max_right (3/2:ℝ) p).trans (by unfold r; linarith)
  have hr2 : r<(p+2)/2 := by unfold r; linarith
  let A:=W+(16:ℝ)^r/(2*r-3)
  let B:=(4:ℝ)^(-p)/16
  have hA:0<A := add_pos hW (div_pos (by positivity) (by linarith))
  have hB:0<B := by unfold B; positivity
  have ha:0<p+2-2*r := by linarith
  have hrec:=gppw_ratio_from_scale (p:=p) (β:=1-p) hC hA.le hB ha
    (fun ε=>E p ((1-ε:ℝ):ℂ))
    (fun ε=>E p (Complex.I*((1-ε:ℝ):ℂ)))
  apply hrec
  · intro ε he he2
    have hU:=hUpper hr1 he he2
    have hE:=hmono (show 0<p by linarith) hpr he he2
    have hpow : 1≤ε^(3-2*r) := by
      rw [←Real.rpow_zero ε]
      exact Real.rpow_le_rpow_of_exponent_ge he (by linarith) (by linarith)
    rw [show 1-p+(p+2-2*r)=3-2*r by ring]
    unfold A
    nlinarith [mul_le_mul_of_nonneg_right hpow hW.le]
  · intro ε he he2
    exact hLower (show 0<p by linarith) he he2

theorem gppw_scalar_ratio_gt_two
    (E : ℝ→ℂ→ℝ)
    (hUpper:∀ {p ε:ℝ},1<p→0<ε→ε<1/2→
      E p (-Complex.I*((1-ε:ℝ):ℂ)) ≤ (2*(8:ℝ)^p/(p-1))*ε^(1-p))
    (hLower:∀ {p ε:ℝ},0<p→0<ε→ε<1/2→
      (3:ℝ)^(-p)/128*ε^(3-2*p) ≤ E p ((1-ε:ℝ):ℂ))
    {p C:ℝ} (hp:2<p) (hC:0≤C):
    ∃ ε:ℝ,0<ε ∧ ε<1/2 ∧ C^p*E p (-Complex.I*((1-ε:ℝ):ℂ)) < E p ((1-ε:ℝ):ℂ) := by
  let A:=2*(8:ℝ)^p/(p-1)
  let B:=(3:ℝ)^(-p)/128
  have hA:0<A := by unfold A; exact div_pos (by positivity) (by linarith)
  have hB:0<B := by unfold B; positivity
  apply gppw_ratio_from_scale (p:=p) (β:=3-2*p) hC hA.le hB (show 0<p-2 by linarith)
    (fun ε=>E p (-Complex.I*((1-ε:ℝ):ℂ)))
    (fun ε=>E p ((1-ε:ℝ):ℂ))
  · intro ε he he2
    rw [show 3-2*p+(p-2)=1-p by ring]
    exact hUpper (show 1<p by linarith) he he2
  · intro ε he he2
    exact hLower (show 0<p by linarith) he he2

-- Auxiliary axiom audit in scripts/auxiliary.json
-- Auxiliary axiom audit in scripts/auxiliary.json
end
end R407

end

/-! ## R407.GPPWActualFourier -/

@[expose] public section
namespace R407
open Filter Topology MeasureTheory
noncomputable section

lemma gppw_energy_exponent {p r:ℝ} (hp:0<p) (hpr:p≤r) {z:ℂ} (hz:‖z‖<1):
    gppwEnergy p z ≤ gppwWeightMass+gppwEnergy r z :=
  gppw_integral_exponent_comparison hp hpr hz

lemma gppw_imag_energy_neg (p ρ:ℝ):
    gppwEnergy p (-Complex.I*(ρ:ℂ)) = gppwEnergy p (Complex.I*(ρ:ℂ)) :=
  gppw_integral_imag_neg p ρ

lemma gppw_energy_ratio_lt_two {p C:ℝ} (hp:1<p) (hp2:p<2) (hC:0≤C):
    ∃ ε:ℝ,0<ε ∧ ε<1/2 ∧
      C^p*gppwEnergy p ((1-ε:ℝ):ℂ) < gppwEnergy p (Complex.I*((1-ε:ℝ):ℂ)) := by
  apply gppw_scalar_ratio_lt_two gppwEnergy gppwWeightMass gppwWeightMass_pos
    (fun hp hpr he he2=>gppw_energy_exponent hp hpr (gppw_real_z_norm he he2))
    (fun hr he he2=>gppw_real_energy_upper hr he he2)
    (fun hp he he2=>gppw_imag_energy_lower hp he he2) hp hp2 hC

lemma gppw_energy_ratio_gt_two {p C:ℝ} (hp:2<p) (hC:0≤C):
    ∃ ε:ℝ,0<ε ∧ ε<1/2 ∧
      C^p*gppwEnergy p (-Complex.I*((1-ε:ℝ):ℂ)) < gppwEnergy p ((1-ε:ℝ):ℂ) := by
  apply gppw_scalar_ratio_gt_two gppwEnergy _ (fun hp he he2=>gppw_real_energy_lower hp he he2) hp hC
  intro p ε hp he he2
  rw [gppw_imag_energy_neg]
  exact gppw_imag_energy_upper hp he he2

/-- Genuine radial finite-polynomial witnesses to the fixed phase
Fourier unboundedness, using actual group-CFC trace p expressions. -/
theorem gppw_actual_FourierCoreUnbounded (p:ℝ) (hp:1<p) (hp2:p≠2) :
    FourierCoreUnbounded p (freePhaseSymbol Complex.I) := by
  intro C hC
  have hp0:0<p:=by linarith
  have hZ : ∃ z:ℂ,‖z‖<1 ∧ ‖Complex.I*z‖<1 ∧
      C^p*gppwEnergy p z < gppwEnergy p (Complex.I*z) := by
    rcases lt_or_gt_of_ne hp2 with h | h
    · obtain ⟨ε,he,he2,hE⟩:=gppw_energy_ratio_lt_two hp h hC
      exact ⟨((1-ε:ℝ):ℂ),gppw_real_z_norm he he2,gppw_imag_z_norm he he2,hE⟩
    · obtain ⟨ε,he,he2,hE⟩:=gppw_energy_ratio_gt_two h hC
      have hz : Complex.I*(-Complex.I*((1-ε:ℝ):ℂ))=((1-ε:ℝ):ℂ) := by
        rw [←mul_assoc,mul_neg,Complex.I_mul_I,neg_neg,one_mul]
      refine ⟨-Complex.I*((1-ε:ℝ):ℂ),?_,?_,?_⟩
      · rw [norm_mul,norm_neg,Complex.norm_I,one_mul]
        exact gppw_real_z_norm he he2
      · rw [hz]; exact gppw_real_z_norm he he2
      · rwa [hz]
  obtain ⟨z,hz,hiz,hE⟩:=hZ
  exact gppw_finite_witness_from_energy_ratio hp0 hC z hz hiz hE

theorem gppw_actual_free_separation_at_i (p:ℝ) (hp:1<p) (hp2:p≠2) :
    SchurCoreCbBounded p (freePhaseSymbol Complex.I) ∧
      FourierCoreUnbounded p (freePhaseSymbol Complex.I) :=
  ⟨gppw_actual_SchurCoreCbBounded p hp,gppw_actual_FourierCoreUnbounded p hp hp2⟩

-- Auxiliary axiom audit in scripts/auxiliary.json
-- Auxiliary axiom audit in scripts/auxiliary.json
end
end R407

end
