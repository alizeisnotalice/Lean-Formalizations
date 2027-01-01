module

public import Gap.Geometry.CommonHighCutoffJet
public import Gap.Geometry.CommonWeightGradientBudget
public import Gap.Angular.WeakSobolevProduct

@[expose] public noncomputable section

open Filter MeasureTheory Set InnerProductSpace YauGap.Selection YauGap.Moving
  YauGap.Endpoint YauGap.Transport
open scoped ContDiff Topology InnerProductSpace ENNReal NNReal

namespace YauGap.Geometry

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n} {s : ℝ}
  {hn : 0 < n} {p : RoundDensityBounds ρ} {pair : SmoothPair ρ A} {ι : Type*}

def commonOmittedWeight (Q : CommonPhysicalSources hn p pair s ι) (t : ℝ) :=
  Q.weight*sharpHighMovingCutoff s t (Q.scale t)

def commonOmittedGradient (Q : CommonPhysicalSources hn p pair s ι) (t : ℝ) (x : Amb n) :=
  let χ := sharpHighMovingCutoff s t (Q.scale t)
  χ x • commonGradient Q x+Q.weight x • gradS χ x

def commonOmittedStrain (Q : CommonPhysicalSources hn p pair s ι) (t : ℝ) (x : Amb n) :=
  let D := commonOmittedGradient Q t x
  ⟪A x D,D⟫_ℝ/Q.weight x

/-- The actual common high charge and its weighted first-order jet. -/
theorem common_omitted_jet (Q : CommonPhysicalSources hn p pair s ι) (hs : 0 < s)
    {t : ℝ} (ht : 0 < t) (htU : 2*t ≤ Q.U) :
    VolumeHOne (commonOmittedWeight Q t) (commonOmittedGradient Q t) ∧
      (∀ x, 0 ≤ commonOmittedWeight Q t x ∧ commonOmittedWeight Q t x ≤ Q.weight x) ∧
      (∀ x, ‖x‖ = Real.sqrt n → Q.scale t x/s < (t^18)⁻¹ →
        commonOmittedWeight Q t x = 0 ∧ commonOmittedStrain Q t x = 0) := by
  let χ := sharpHighMovingCutoff s t (Q.scale t)
  let B := ∑ i ∈ Q.indices,Q.c i*(Q.component i).M^4
  have hB : 0 ≤ B := Finset.sum_nonneg
    (fun i hi => mul_nonneg (Q.positive i hi).le (pow_nonneg (Q.component i).M_nonneg _))
  obtain ⟨hW₀,_,hWB⟩ := Q.weight_bounded hs.le
  have hχ (x : Amb n) : χ x ∈ Icc (0:ℝ) 1 := sharpHighScalarCutoff_mem_Icc _ _
  have hF₀ (x : Amb n) : 0 ≤ commonOmittedWeight Q t x ∧ commonOmittedWeight Q t x ≤ Q.weight x := by
    change 0 ≤ Q.weight x*χ x ∧ Q.weight x*χ x ≤ Q.weight x
    exact ⟨mul_nonneg (hW₀ x) (hχ x).1,mul_le_of_le_one_right (hW₀ x) (hχ x).2⟩
  have hJet := actual_common_high_cutoff_jet Q hs ht htU
  have hχ₁ : VolumeHOne χ (gradS χ) := by
    apply volumeHOne_of_uniform_jet_approx
    intro δ hδ
    obtain ⟨f,hfs,hf⟩ := hJet.2.1 δ hδ
    refine ⟨fun x => 1-f x,contDiff_const.sub hfs,fun x hx => ?_⟩
    have he (x : Amb n) : gradS (fun y => 1-f y) x = -gradS f x := by
      unfold gradS gradient
      rw [((hfs.differentiable (by simp) x).hasFDerivAt.const_sub (1:ℝ)).fderiv,map_neg,map_neg]
    rw [he]
    obtain ⟨hV,hG⟩ := hf x hx
    change |1-χ x-f x| ≤ δ at hV
    change ‖-gradS χ x-gradS f x‖ ≤ δ at hG
    rw [show χ x-(1-f x) = -(1-χ x-f x) by ring,abs_neg,
      show gradS χ x-(-gradS f x) = -(-gradS χ x-gradS f x) by abel,norm_neg]
    exact ⟨hV,hG⟩
  have hAC := Measure.absolutelyContinuous_of_le_smul p.le_weighted
  have hwB' : ∀ᵐ x ∂round n, Q.weight x ≤ B := hAC hWB
  have hwB : ∀ᵐ x ∂round n, |Q.weight x| ≤ B :=
    hwB'.mono fun x hx => by rwa [abs_of_nonneg (hW₀ x)]
  have hF : VolumeHOne (commonOmittedWeight Q t) (commonOmittedGradient Q t) :=
    volumeHOne_mul_bounded (actual_common_weight_HOne Q hs.le) hχ₁ hB zero_le_one
      hwB (ae_of_all _ fun x => (abs_of_nonneg (hχ x).1).symm ▸ (hχ x).2)
  refine ⟨hF,hF₀,fun x hx hLow => ?_⟩
  have hχ₀ : χ x = 0 := sharpHighMovingCutoff_low hs ht hLow.le
  have hd : gradS χ x = 0 := neg_eq_zero.mp (hJet.2.2 x hx hLow)
  change Q.weight x*χ x = 0 ∧ commonOmittedStrain Q t x = 0
  have hG : commonOmittedGradient Q t x = 0 := by
    change χ x • commonGradient Q x+Q.weight x • gradS χ x = 0
    simp [hχ₀,hd]
  simp [commonOmittedStrain,hχ₀,hG]

end YauGap.Geometry
