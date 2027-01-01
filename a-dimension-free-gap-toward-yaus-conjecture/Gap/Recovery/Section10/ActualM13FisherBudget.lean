module
public import Gap.Recovery.Section10.ActualM13Normalize
public import Gap.Geometry.CommonSquarePhysicalJet
public import Gap.Geometry.CommonScaleFisherM10
public import Gap.Geometry.CommonGradientLawM6

@[expose] public noncomputable section
namespace YauGap.Geometry
open MeasureTheory Set Moving Endpoint Selection Recovery Comparison Heat Filter
open scoped ENNReal NNReal InnerProductSpace Topology ContDiff

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n} {s : ℝ}
  {hn : 0 < n} {p : RoundDensityBounds ρ} {pair : SmoothPair ρ A} {ι : Type*}

theorem actual_m13_fisher_root (Q : CommonPhysicalSources hn p pair s ι)
    {c C T a b M : ℝ}(B : Transport.Range Q c C T)
    {f : ℝ→ℝ}(hf : ContDiff ℝ ∞ f)(hfC : HasCompactSupport f)
    (hF : ∀z,|f z|≤1)(hSupp : ∀z∉Icc c C,f z=0)
    {Lf : ℝ}(hLf:0≤Lf)(hLd:∀z,|deriv f z|≤Lf)
    {D : ℝ≥0}{D₃ D₀ : ι→ℝ}{y:ι→RoundDomain n}{K:ι→ℝ}{K₀ R : ℝ}
    (hK₀ : 0≤K₀)(hR:0≤R)(hBud:CommonM6Budget Q a b T M D D₃ D₀ y K K₀)
    (hΓ : commonScaleGradientBudget B≤ENNReal.ofReal (R*K₀)) :
    let E t := ∫x in centralBand c C s Q.scale t,
      commonCutoffRootCost Q (commonScaleFactorGrad Q (f^2) t) x ∂weighted ρ
    Integrable E (logTime T) ∧ (∫t,E t∂logTime T)≤(4*Lf^2*R)*K₀ ∧
      (∫⁻t,∫⁻x,ENNReal.ofReal (commonCutoffFisher Q (commonScaleFactor Q f t)
        (commonScaleFactorGrad Q f t) x)∂weighted ρ∂logTime T) ≤
      ENNReal.ofReal ((2*commonBandLength c C+8*Lf^2*R)*K₀) := by
  intro E
  have hL : 0≤commonBandLength c C := commonBandLength_nonneg B.hc B.hcc
  have hF₀ : (∑ i∈Q.indices,Q.c i*(∫x,componentFisherBase (Q.component i) x∂weighted ρ))≤K₀ :=
    le_of_mul_le_mul_left hBud.fisher B.hs
  have hFin : ENNReal.ofReal (4*Lf^2)*commonScaleGradientBudget B < ⊤ :=
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hΓ.trans_lt ENNReal.ofReal_lt_top)
  obtain ⟨hEI,hE⟩:=common_square_scale_root_bound B hf hfC hF hSupp hLf hLd hFin
  have hE' : ENNReal.ofReal (∫t,E t∂logTime T) ≤ ENNReal.ofReal ((4*Lf^2*R)*K₀) := by
    refine hE.trans ((mul_le_mul' le_rfl hΓ).trans_eq ?_)
    rw [←ENNReal.ofReal_mul (by positivity)]
    congr 1; ring
  refine ⟨hEI,(ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hE',?_⟩
  have h:=actual_common_scale_fisher_time B hF hSupp hLd
  refine h.trans ((add_le_add (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal hF₀))
    (mul_le_mul' le_rfl hΓ)).trans_eq ?_)
  rw [show (2:ℝ≥0∞)=ENNReal.ofReal 2 by norm_num,show (8:ℝ≥0∞)=ENNReal.ofReal 8 by norm_num]
  repeat rw [←ENNReal.ofReal_mul (by positivity)]
  rw [←ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

end YauGap.Geometry
