module
public import Gap.Selection.RankThreeSummedLevelHeat

/-! # Summing arbitrary Hilbert-valued fields with a Gaussian level bound -/

@[expose] public noncomputable section
open MeasureTheory Filter Set InnerProductSpace
open scoped ContDiff Topology InnerProductSpace
namespace YauGap.RankOne
open scoped ENNReal
open YauGap.Heat
open YauGap.Geometry YauGap.Selection
variable {n : ℕ} {A U : Amb n → End n} {ρ F G L b w p W f g u : Amb n → ℝ}
  {s δ M K H : ℝ}

open Function
open YauGap.Moving YauGap.Recovery

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]

def bandCost (D c : ℝ) (j : ℤ) := D*Real.exp (-c*((j:ℝ)*Real.log 2)^2)
def occupationCost : ℝ := 8*Real.log 2+Real.log (2^53)/48

theorem bandCost_summable {D c : ℝ} (hc : 0 < c) : Summable (bandCost D c) := by
  have h := summable_integer_gaussian (c := c*(Real.log 2)^2)
    (mul_pos hc (sq_pos_of_pos (Real.log_pos (by norm_num))))
  have he : bandCost D c = fun j : ℤ => D*Real.exp (-(c*(Real.log 2)^2)*(j:ℝ)^2) := by
    funext j
    unfold bandCost
    congr 2
    ring
  rw [he]
  exact h.mul_left _

theorem occ_pos : 0 ≤ occupationCost := by
  have h₁ : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have h₂ : 0 ≤ Real.log ((2:ℝ)^53) := Real.log_nonneg (by norm_num)
  unfold occupationCost
  positivity

def bandConstant (D c : ℝ) := 1+(∑' j, bandCost D c j)*Real.sqrt occupationCost

theorem bandConstant_pos {D c : ℝ} (hD : 0 < D) : 0 < bandConstant D c :=
  add_pos_of_pos_of_nonneg zero_lt_one
    (mul_nonneg (tsum_nonneg fun _j => mul_nonneg hD.le (Real.exp_nonneg _)) (Real.sqrt_nonneg _))

theorem sum_level_test (V : MovingHeatLevel n) {T B D c : ℝ}
    (hTU : 2*T ≤ V.limit) (hB : Real.log 2 ≤ B) (hD : 0 < D) (hc : 0 < c)
    {Z : ℝ → Amb n → E} (hZ : StronglyMeasurable (Function.uncurry Z))
    (hMeas : ∀ r, Integrable (fun x => ‖Z r x‖^2) (round n))
    {W : Amb n → E} (hW : StronglyMeasurable W) (hW₂ : Integrable (fun x => ‖W x‖^2) (round n))
    {N : ℝ → ℝ} :
    let τ := volume.restrict {r | Real.exp r ≤ T}
    Integrable (fun r => (N r)^2) τ →
    (∀ r, Real.exp r ≤ T → ∀ j : ℤ,
      (∫ x in {x | |V.level (Real.exp r) x-(j:ℝ)*Real.log 2| ≤ B},
        ‖Z r x‖^2 ∂round n) ≤ (bandCost D c j)^2 * (N r)^2) →
    Integrable (fun r => ∫ x,⟪Z r x,W x⟫_ℝ ∂round n) τ ∧
      |∫ r,∫ x,⟪Z r x,W x⟫_ℝ ∂round n ∂τ| ≤
        bandConstant D c * Real.sqrt (∫ r,(N r)^2 ∂τ) * Real.sqrt (∫ x,‖W x‖^2 ∂round n) := by
  intro τ hN hLoc
  let w := bandCost D c
  let K := occupationCost
  let C := bandConstant D c
  have hK : 0 ≤ K := occ_pos
  have hw : Summable w := bandCost_summable hc
  have hw₀ (j : ℤ) : 0 ≤ w j := mul_nonneg hD.le (Real.exp_nonneg _)
  have hτ : τ = volume.restrict {r | Real.exp r ≤ T} := rfl
  have hSet : MeasurableSet {r | Real.exp r ≤ T} := measurableSet_le Real.measurable_exp measurable_const
  have hAE : ∀ᵐ r ∂τ, Real.exp r ≤ T := by
    rw [hτ]
    exact ae_restrict_mem hSet
  let ℓ (p : ℝ × Amb n) := V.level (Real.exp p.1) p.2
  let S := logarithmicDyadicBands ℓ
  have hℓ : Measurable ℓ :=
    V.measurable_level.comp ((Real.measurable_exp.comp measurable_fst).prodMk measurable_snd)
  have hS : ∀ j, MeasurableSet (S j) := logarithmicDyadicBands_measurable hℓ
  have hOcc (j : ℤ) : ∀ᵐ x ∂round n, τ {r | (r,x) ∈ S j} ≤ ENNReal.ofReal K := by
    filter_upwards [round_support n] with x hx
    have hsx : MeasurableSet {r | (r,x) ∈ S j} :=
      (hS j).preimage (measurable_id.prodMk measurable_const)
    rw [hτ,Measure.restrict_apply hsx]
    refine (measure_mono (t := {a : ℝ | Real.exp a ≤ T ∧
      (j:ℝ)*Real.log 2 ≤ V.level (Real.exp a) x ∧
      V.level (Real.exp a) x < ((j:ℝ)+1)*Real.log 2}) ?_).trans ?_
    · intro r hr
      exact ⟨hr.2,hr.1.1,hr.1.2⟩
    · exact V.occupation T hTU j x hx
  have hCover (r : ℝ) : (⋃ j : ℤ, {x | (r,x) ∈ S j}) = (univ : Set (Amb n)) :=
    logarithmicDyadicBands_cover (fun x => ℓ (r,x))
  have hDisj (r : ℝ) : Pairwise (Disjoint on fun j => {x | (r,x) ∈ S j}) :=
    logarithmicDyadicBands_disjoint (fun x => ℓ (r,x))
  have hLocal (j : ℤ) : ∀ᵐ r ∂τ,
      (∫ x in {x | (r,x) ∈ S j},‖Z r x‖^2 ∂round n) ≤ (w j)^2*(N r)^2 := by
    filter_upwards [hAE] with r hr
    let Bset := {x : Amb n | |V.level (Real.exp r) x-(j:ℝ)*Real.log 2| ≤ B}
    have hSubset : {x | (r,x) ∈ S j} ⊆ Bset := by
      intro x hx
      change |V.level (Real.exp r) x-(j:ℝ)*Real.log 2| ≤ B
      exact (logarithmicDyadicBands_abs ℓ hx).trans hB
    exact (setIntegral_mono_set (hMeas r).integrableOn (ae_of_all _ fun _ => sq_nonneg _)
      (ae_of_all _ hSubset)).trans (hLoc r hr j)
  have hBound := integrate_occupied_jet_bands_integrable τ hS hDisj hCover hK hOcc hZ hMeas hW hW₂ hN
    (ae_of_all _ fun _ => sq_nonneg _) hw hw₀ hLocal
  refine ⟨hBound.1,hBound.2.trans ?_⟩
  have hC₁ : (∑' j,w j)*Real.sqrt K ≤ C := le_add_of_nonneg_left zero_le_one
  have hNonneg₁ := Real.sqrt_nonneg (∫ r,(N r)^2 ∂τ)
  have hNonneg₂ := Real.sqrt_nonneg (∫ x,‖W x‖^2 ∂round n)
  exact (by
    calc
      _ = ((∑' j,w j)*Real.sqrt K)*Real.sqrt (∫ r,(N r)^2 ∂τ)*Real.sqrt (∫ x,‖W x‖^2 ∂round n) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC₁ hNonneg₁) hNonneg₂)

end YauGap.RankOne
