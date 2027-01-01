module
public import R587.ActualCornerUsefulMass
public import Mathlib.Analysis.Normed.Group.FunctionSeries
@[expose] public section
noncomputable section
namespace R587
open MeasureTheory Set Complex

theorem cornerWaveVScalar_continuous_cos {σ δ:ℝ}(hσ:0≤σ)(hσ1:σ≤1)(hδ:0<δ)(hδ1:δ≤1)
    (α β t:ℝ):
    Continuous (fun θ:ℝ=>cornerWaveVScalar σ δ α β t (Real.cos θ)):=by
  unfold cornerWaveVScalar cornerWavePScalar
  simp_rw [Algebra.smul_def]
  apply Continuous.mul continuous_const
  apply Continuous.add continuous_const
  apply Continuous.mul continuous_const
  apply continuous_tsum (u:=fun m:ℕ=>2*(‖cornerWaveCoeff δ α β m‖*((m:ℝ)+1)))
  · intro m
    exact continuous_const.mul (Complex.continuous_ofReal.comp ((cornerScalarPoly σ m).continuous.comp Real.continuous_cos))
  · convert (cornerWaveCoeff_linear_summable hδ hδ1 α β).mul_left 2 using 1
    funext m
    ring
  · intro m θ
    rw [norm_mul,norm_mul,norm_pow,toeplitzPhase_norm,one_pow,mul_one,Complex.norm_real,Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left (cornerP_uniform hσ hσ1 m ⟨Real.neg_one_le_cos θ,Real.cos_le_one θ⟩) (norm_nonneg _)).trans_eq (by ring)

theorem cornerWaveVScalar_continuous_time {σ δ:ℝ}(hσ:0≤σ)(hσ1:σ≤1)(hδ:0<δ)(hδ1:δ≤1)
    (α β:ℝ){x:ℝ}(hx:x∈Icc (-1:ℝ) 1):
    Continuous (fun t:ℝ=>cornerWaveVScalar σ δ α β t x):=by
  unfold cornerWaveVScalar cornerWavePScalar
  simp_rw [Algebra.smul_def]
  apply Continuous.mul continuous_const
  apply Continuous.add continuous_const
  apply Continuous.mul continuous_const
  apply continuous_tsum (u:=fun m:ℕ=>2*(‖cornerWaveCoeff δ α β m‖*((m:ℝ)+1)))
  · intro m
    have h:Continuous toeplitzPhase:=by unfold toeplitzPhase;fun_prop
    exact (continuous_const.mul (h.pow m)).mul continuous_const
  · convert (cornerWaveCoeff_linear_summable hδ hδ1 α β).mul_left 2 using 1
    funext m
    ring
  · intro m t
    rw [norm_mul,norm_mul,norm_pow,toeplitzPhase_norm,one_pow,mul_one,Complex.norm_real,Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left (cornerP_uniform hσ hσ1 m hx) (norm_nonneg _)).trans_eq (by ring)

def cornerWaveVariance (σ δ α β t:ℝ):ℝ:=
  ∫θ,(‖cornerWaveVScalar σ δ α β t (Real.cos θ)‖^2-1)^2 ∂cornerAngleMeasure σ

theorem cornerAngleMeasure_ae_Ioo {σ:ℝ}:
    ∀ᵐ θ∂cornerAngleMeasure σ,θ∈Ioo 0 Real.pi:=by
  unfold cornerAngleMeasure
  apply (withDensity_absolutelyContinuous _ _).ae_le
  change ∀ᵐ θ ∂volume.restrict (Ioc (0:ℝ) Real.pi),θ∈Ioo 0 Real.pi
  rw [ae_restrict_iff' measurableSet_Ioc]
  have hne:∀ᵐ θ∂(volume:Measure ℝ),θ≠Real.pi:=by rw [ae_iff];simp
  filter_upwards [hne] with θ hneq hθ
  exact ⟨hθ.1,lt_of_le_of_ne hθ.2 hneq⟩

theorem cornerAngleMeasure_integrable_continuous {σ:ℝ}(hσ:0≤σ)(hσ1:σ<1){f:ℝ→ℝ}(hf:Continuous f):
    Integrable f (cornerAngleMeasure σ):=by
  letI:=cornerAngleMeasure_probability hσ hσ1
  obtain ⟨C,hC⟩:=isCompact_Icc.exists_bound_of_continuousOn (s:=Icc (0:ℝ) Real.pi) hf.continuousOn
  apply Integrable.of_bound hf.measurable.aestronglyMeasurable C
  filter_upwards [cornerAngleMeasure_ae_Ioo (σ:=σ)] with θ hθ
  exact hC θ ⟨hθ.1.le,hθ.2.le⟩

end R587
