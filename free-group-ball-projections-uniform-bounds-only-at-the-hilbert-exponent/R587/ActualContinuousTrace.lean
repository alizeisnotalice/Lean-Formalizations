module
public import R587.ActualMatrixTrace
public import Mathlib.Topology.ContinuousMap.ContinuousSqrt
@[expose] public section
noncomputable section
namespace R587
open MeasureTheory Set
open scoped CStarAlgebra ComplexOrder
variable {A X:Type*}[CStarAlgebra A][PartialOrder A][StarOrderedRing A]
  [TopologicalSpace X][CompactSpace X][MeasurableSpace X][BorelSpace X]
noncomputable instance actualCStarContinuousSqrt : ContinuousSqrt A where
  sqrt x:=CFC.sqrt (x.2-x.1)
  continuousOn_sqrt:=CFC.continuousOn_sqrt.comp (continuous_snd.sub continuous_fst).continuousOn
    (fun x hx=>sub_nonneg.mpr hx)
  sqrt_nonneg x hx:=CFC.sqrt_nonneg _
  sqrt_mul_sqrt x hx:=by rw [CFC.sqrt_mul_sqrt_self _ (sub_nonneg.mpr hx)];abel

variable (μ:Measure X)[IsProbabilityMeasure μ][Measure.IsOpenPosMeasure μ]

def continuousTraceLM (τ:ComplexTracialState A):C(X,A)→ₗ[ℂ]ℂ where
  toFun f:=∫ x,τ.complexTrace (f x) ∂μ
  map_add' f g:=by
    simp only [ContinuousMap.add_apply,map_add]
    exact integral_add (τ.complexTrace.continuous.comp f.continuous |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (τ.complexTrace.continuous.comp g.continuous |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  map_smul' r f:=by
    simp only [ContinuousMap.smul_apply,map_smul,RingHom.id_apply]
    exact integral_smul r _

theorem continuousTrace_bound (τ:ComplexTracialState A)(f:C(X,A)):
    ‖continuousTraceLM μ τ f‖≤‖τ.complexTrace‖*‖f‖:=by
  change ‖∫ x,τ.complexTrace (f x) ∂μ‖≤_
  calc
    _≤∫ x,‖τ.complexTrace (f x)‖ ∂μ:=norm_integral_le_integral_norm _
    _≤∫ _x:X,‖τ.complexTrace‖*‖f‖ ∂μ:=integral_mono
      ((τ.complexTrace.continuous.comp f.continuous).norm.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (integrable_const _) (fun x=>(τ.complexTrace.le_opNorm _).trans
        (mul_le_mul_of_nonneg_left (f.norm_coe_le_norm x) (norm_nonneg _)))
    _=_:=by simp

def continuousTrace (τ:ComplexTracialState A):C(X,A)→L[ℂ]ℂ:=
  (continuousTraceLM μ τ).mkContinuous ‖τ.complexTrace‖ (continuousTrace_bound μ τ)

theorem continuousTrace_apply (τ:ComplexTracialState A)(f:C(X,A)):
    continuousTrace μ τ f=∫ x,τ.complexTrace (f x) ∂μ:=rfl

theorem continuousTrace_re (τ:ComplexTracialState A)(f:C(X,A)):
    (continuousTrace μ τ f).re=∫ x,τ.realTrace (f x) ∂μ:=by
  rw [continuousTrace_apply]
  exact (Complex.reCLM.integral_comp_comm ((τ.complexTrace.continuous.comp f.continuous).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _))).symm.trans (integral_congr_ae (ae_of_all _ fun x=>τ.re_eq _))

theorem continuousTrace_normalized (τ:ComplexTracialState A):continuousTrace μ τ (1:C(X,A))=1:=by
  simp [continuousTrace_apply,τ.normalized]

theorem continuousTrace_star (τ:ComplexTracialState A)(f:C(X,A)):
    continuousTrace μ τ (star f)=star (continuousTrace μ τ f):=by
  simp only [continuousTrace_apply,ContinuousMap.star_apply,τ.star_eq,Complex.star_def,integral_conj]

theorem continuousTrace_cyclic (τ:ComplexTracialState A)(f g:C(X,A)):
    continuousTrace μ τ (f*g)=continuousTrace μ τ (g*f):=by
  simp only [continuousTrace_apply,ContinuousMap.mul_apply]
  exact integral_congr_ae (ae_of_all _ fun x=>τ.tracial _ _)

theorem continuousTrace_nonneg (τ:ComplexTracialState A){f:C(X,A)}(hf:0≤f):
    0≤(continuousTrace μ τ f).re:=by
  rw [continuousTrace_re]
  exact integral_nonneg fun x=>τ.realTrace.nonneg (hf x)

theorem continuousTrace_faithful (τ:ComplexTracialState A){f:C(X,A)}(hf:0≤f)
    (h0:(continuousTrace μ τ f).re=0):f=0:=by
  rw [continuousTrace_re] at h0
  have hc:Continuous (fun x=>τ.realTrace (f x)):=by
    simp_rw [←τ.re_eq]
    exact Complex.continuous_re.comp (τ.complexTrace.continuous.comp f.continuous)
  have hAE:∀ᵐx ∂μ,τ.realTrace (f x)=0:=(integral_eq_zero_iff_of_nonneg
    (fun x=>τ.realTrace.nonneg (hf x)) (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).mp h0
  have hEq:(fun x=>τ.realTrace (f x))=(fun _=>0):=(hc.ae_eq_iff_eq μ continuous_const).mp hAE
  ext x
  exact τ.realTrace.faithful _ (hf x) (congrFun hEq x)

def continuousRealTrace (τ:ComplexTracialState A):RealTracialState C(X,A) where
  toPositiveLinearMap:={
    toFun:=fun f=>(continuousTrace μ τ f).re
    map_add':=by intro f g;rw [map_add,Complex.add_re]
    map_smul':=by intro r f;change (continuousTrace μ τ ((r:ℂ)•f)).re=r*(continuousTrace μ τ f).re;rw [map_smul,smul_eq_mul,Complex.re_ofReal_mul]
    monotone':=by intro f g hfg;have H:=continuousTrace_nonneg μ τ (sub_nonneg.mpr hfg);rw [map_sub,Complex.sub_re] at H;linarith }
  normalized:=by change (continuousTrace μ τ 1).re=1;rw [continuousTrace_normalized];rfl
  tracial:=by intro f g;change (continuousTrace μ τ (f*g)).re=(continuousTrace μ τ (g*f)).re;rw [continuousTrace_cyclic]
  faithful:=fun f hf h0=>continuousTrace_faithful μ τ hf h0

def continuousTracialState (τ:ComplexTracialState A):ComplexTracialState C(X,A) where
  realTrace:=continuousRealTrace μ τ
  complexTrace:=continuousTrace μ τ
  re_eq:=fun _=>rfl
  normalized:=continuousTrace_normalized μ τ
  star_eq:=continuousTrace_star μ τ
  tracial:=continuousTrace_cyclic μ τ

theorem continuousTrace_pmoment (τ:ComplexTracialState A)(f:C(X,A)){p:ℝ}(hp:0<p):
    freeMoment (continuousTracialState μ τ).realTrace (star f*f) (p/2)=
      ∫ x,freeMoment τ.realTrace (star (f x)*f x) (p/2) ∂μ:=by
  letI : CStarAlgebra C(X,A) := inferInstance
  letI : ContinuousFunctionalCalculus ℝ C(X,A) IsSelfAdjoint := (IsSelfAdjoint.instIsometricContinuousFunctionalCalculus (A:=C(X,A))).toContinuousFunctionalCalculus
  unfold freeMoment
  change (continuousTrace μ τ (cfc (p := IsSelfAdjoint) (fun t:ℝ=>t^(p/2)) (star f*f : C(X,A)))).re=_
  rw [continuousTrace_re]
  apply integral_congr_ae
  exact ae_of_all _ fun x=>by
    have he: (cfc (p := IsSelfAdjoint) (fun t:ℝ=>t^(p/2)) (star f*f : C(X,A))) x=cfc (p := IsSelfAdjoint) (fun t:ℝ=>t^(p/2)) (star (f x)*f x):=by
      let e:C(X,A)→⋆ₐ[ℂ]A:={
        toFun:=fun g=>g x
        map_one':=rfl
        map_zero':=rfl
        map_add':=fun _ _=>rfl
        map_mul':=fun _ _=>rfl
        commutes':=fun _=>rfl
        map_star':=fun _=>rfl }
      have H:=e.map_cfc (p := IsSelfAdjoint) (fun t:ℝ=>t^(p/2))  (star f*f : C(X,A))
        (Real.continuous_rpow_const (by positivity:0≤p/2)).continuousOn
        (continuous_eval_const x) (IsSelfAdjoint.star_mul_self f)
        (IsSelfAdjoint.star_mul_self (f x))
      exact H
    dsimp only
    rw [he]

end R587
