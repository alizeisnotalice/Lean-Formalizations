module

public import Gap.Geometry.CommonCutoffEnergyIdentity
public import Gap.Geometry.CommonPositivePrimitiveTime

/-! # Total-variation part of the common W17 logarithmic-time budget -/

@[expose] public noncomputable section

open Filter MeasureTheory Set InnerProductSpace YauGap.Selection YauGap.Endpoint YauGap.Moving
  YauGap.Transport YauGap.Comparison
open scoped ContDiff Topology InnerProductSpace ENNReal

namespace YauGap.Geometry

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n} {s : ℝ}
  {hn : 0 < n} {p : RoundDensityBounds ρ} {pair : SmoothPair ρ A} {ι : Type*}

def commonStressVariationBudget (S : CommonPhysicalSources hn p pair s ι) (K : ι → ℝ) : ℝ :=
  ∑ i ∈ S.indices,S.c i*((8*Real.exp 2/(S.component i).ε)*(S.component i).M^2*K i)

set_option maxHeartbeats 1000000 in
theorem actual_common_cutoff_main_budget (S : CommonPhysicalSources hn p pair s ι) (hs : 0 < s)
    {c C T : ℝ} (hc : 0 < c) (hcc : c ≤ C) (hT : 0 < T) (hTU : 2*T ≤ S.U)
    (hSmall : C*Real.exp 1920000*(2^52 : ℝ)*T^48 ≤ 1)
    (K : ι → ℝ) (hK : ∀ i ∈ S.indices, ‖weightedH2Value p (S.component i).q‖^2 ≤ K i)
    (hE : ∀ i ∈ S.indices, (∫ x,⟪A x (roundH2Gradient (S.component i).u x),
      roundH2Gradient (S.component i).u x⟫_ℝ ∂weighted ρ) ≤ 9*K i)
    (f : ℝ → Lp ℝ 2 (weighted ρ))
    (hF : ∀ᵐ t ∂logTime T,
      0 ≤ᵐ[weighted ρ] (f t : Amb n → ℝ) ∧
      (weighted ρ).withDensity (fun y => ENNReal.ofReal (f t y)) ≤
        S.law.restrict (centralBand c C s S.scale t)) :
    (∫⁻ t,ENNReal.ofReal
      |∫ x,commonStressSource S x*((1-sharpHighMovingCutoff s t (S.scale t) x)*
        stressHeatPrimitive (weighted ρ) (f t) t (cutoffTime t) x) ∂weighted ρ| ∂logTime T) ≤
      ENNReal.ofReal (commonPositivePrimitiveConstant c C*s*commonStressVariationBudget S K) := by
  let τ := weighted ρ
  let D := commonStressSource S
  let ν := τ.withDensity (fun x => ENNReal.ofReal |D x|)
  let σ t := S.law.restrict (centralBand c C s S.scale t)
  let J t := stressHeatPrimitive τ (f t) t (cutoffTime t)
  let χ t x := 1-sharpHighMovingCutoff s t (S.scale t) x
  let : IsFiniteMeasure S.law := ⟨by exact (S.law_mass_sq_budget hs.le).trans_lt ENNReal.ofReal_lt_top⟩
  have hσ (t : ℝ) : ∀ᵐ x ∂σ t, ‖x‖ = Real.sqrt n :=
    ae_restrict_of_ae ((withDensity_absolutelyContinuous _ _).ae_le pair.2.2.1.2.1)
  have hν : ∀ᵐ x ∂ν, ‖x‖ = Real.sqrt n :=
    (withDensity_absolutelyContinuous _ _).ae_le pair.2.2.1.2.1
  have hi : Integrable D τ := commonStressSource_integrable S hs.le
  have hνM : ν univ = ENNReal.ofReal (∫ x,|D x| ∂τ) := by
    rw [show ν = τ.withDensity (fun x => ENNReal.ofReal |D x|) from rfl,
      withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hi.abs (ae_of_all _ fun x => abs_nonneg _)]
  let : IsFiniteMeasure ν := ⟨by rw [hνM]; exact ENNReal.ofReal_lt_top⟩
  have hC := hc.trans_le hcc
  have hO := commonGaussianOccupationConstant_nonneg hc hcc
  have hConst : 0 ≤ commonPositivePrimitiveConstant c C*s := by
    unfold commonPositivePrimitiveConstant
    positivity
  have hB := commonStressSource_variation S hs K hK hE
  have hνB : ν univ ≤ ENNReal.ofReal (commonStressVariationBudget S K) := by
    rw [hνM]
    exact ENNReal.ofReal_le_ofReal hB
  have hPt : ∀ᵐ t ∂logTime T, ENNReal.ofReal |∫ x,D x*(χ t x*J t x) ∂τ| ≤
      ∫⁻ x,positiveStressPrimitive (σ t) t x ∂ν := by
    filter_upwards [hF,ae_time T] with t ht hTime
    have hχ : ∀ᵐ x ∂τ, |χ t x| ≤ 1 := ae_of_all _ fun x => by
      have hi := sharpHighScalarCutoff_mem_Icc (s/t^18) (S.scale t x)
      change |1-sharpHighScalarCutoff (s/t^18) (S.scale t x)| ≤ 1
      rw [abs_of_nonneg (sub_nonneg.mpr hi.2)]
      exact sub_le_self _ hi.1
    exact stressHeatPrimitive_test_dominated hn pair ht.1 (hσ t) ht.2 t (cutoffTime t)
      hχ hi.aestronglyMeasurable
  have hAux : ∀ᵐ t ∂logTime T, ENNReal.ofReal |∫ x,D x*(χ t x*J t x) ∂τ| ≤
      ∫⁻ x,positiveStressPrimitive ν t x ∂σ t := by
    filter_upwards [hPt,ae_time T] with t ht hTime
    exact ht.trans_eq (positiveStressPrimitive_pair_symm hn hTime.1).symm
  refine (lintegral_mono_ae hAux).trans ?_
  refine (common_positive_primitive_pair_time S hs hc hcc hT hTU hSmall hν).trans ?_
  rw [ENNReal.ofReal_mul hConst]
  exact mul_le_mul_right hνB _

end YauGap.Geometry
