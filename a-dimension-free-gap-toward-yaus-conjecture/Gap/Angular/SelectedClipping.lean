module

public import Gap.Angular.SobolevClipping
public import Gap.Endpoint.SelectedResponseBudgets

@[expose] public section

namespace YauGap.Endpoint

open Filter MeasureTheory Geometry Selection
open scoped Topology ContDiff InnerProductSpace

theorem selected_clipping_energy (I : ℕ → Input) {C : ℝ} (r : CommonTestResponses I C) :
    ∃ M : ℝ, 0 ≤ M ∧ ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧
    ∀ᶠ i in atTop, ∀ (H : Amb (I i).dim → ℝ) (dH : Amb (I i).dim → Amb (I i).dim),
      VolumeHOne H dH →
      clipRegionBudget (I i).dim (I i).ρ (I i).A (r.s i) (r.a i) H ≤
        5*M * sobolevFormNorm (I i).dim (I i).ρ (I i).A (r.s i) H dH +
          ε i * (1 + sobolevFormNorm (I i).dim (I i).ρ (I i).A (r.s i) H dH) := by
  let τ i := weighted (I i).ρ
  let M := 1 + Real.sqrt (C+1)
  let D i := defectFormValue (τ i) (I i).A (r.a i)
  let ε i := 2 * M * Real.sqrt (D i)
  have hM : 1 ≤ M := by dsimp only [M]; linarith only [Real.sqrt_nonneg (C+1)]
  have hTau (i : ℕ) := (I i).pair.2.2.1
  have hMass (i : ℕ) : massSq (τ i) (r.a i) ≤ C ∧ massSq (τ i) (r.b i) ≤ C := by
    have hb := r.mass_bound i
    have h0 := massSq_nonneg (τ i) (r.y i)
    have h1 := massSq_nonneg (τ i) (r.a i)
    have h2 := massSq_nonneg (τ i) (r.b i)
    have h3 := massSq_nonneg (τ i) (r.c₂ i)
    exact ⟨by linarith only [hb,h0,h2,h3],by linarith only [hb,h0,h1,h3]⟩
  have hC : 0 ≤ C := (massSq_nonneg (τ 0) (r.a 0)).trans (hMass 0).1
  have hD := (selected_response_defects_tendsto I r).2.1
  have hε : Tendsto ε atTop (𝓝 0) := by
    have hS := Real.continuous_sqrt.continuousAt.tendsto.comp hD
    simpa only [ε, Function.comp_def, Real.sqrt_zero,mul_zero] using hS.const_mul (2*M)
  refine ⟨M,by linarith only [hM],ε,hε,?_⟩
  filter_upwards [hD.eventually_lt_const (show (0 : ℝ) < 1 by norm_num)] with i hi
  intro H dH hH
  have hd : 0 < (I i).dim := by have := (I i).dim_ge; omega
  have hmA := (hMass i).1
  have hmB := (hMass i).2
  have hG := scaled_volume_gradient_le_of_chain hd (I i).pair hC (r.smooth i).2.1 (r.smooth i).2.2.1
    (fun x hx ↦ (r.chain i x hx).2.1) (r.centered i).2.2.1 (r.centered i).2.1 hmA hmB
  have he : energy (τ i) (I i).A (r.a i) ≤ C+1 := by
    have hc' : (∫ x, r.a i x ∂τ i) = 0 := (r.centered i).2.1
    have hEq : variance (τ i) (r.a i) = massSq (τ i) (r.a i) := by
      simp only [variance,hc',sub_zero,massSq]
    have hfull := hi
    unfold D defectFormValue at hfull
    rw [hEq] at hfull
    linarith only [hfull,hmA,hC]
  have hClose : Real.sqrt (C+1) ≤ M := by dsimp only [M]; linarith
  have hSqrt (a : ℝ) (ha : a ≤ C) : Real.sqrt a ≤ M :=
    (Real.sqrt_le_sqrt (by linarith only [ha] : a ≤ C+1)).trans hClose
  have h := sobolev_clipping_energy_rep (I i).dim_ge (I i).pair (r.scale_pos i).le (show 0 ≤ M by linarith only [hM])
    (r.smooth i).2.1 (r.smooth i).2.2.1.continuous hH (r.centered i).2.1
    (fun x hx ↦ (r.chain i x hx).2.1) (hSqrt _ hmA) (hSqrt _ hmB)
    ((Real.sqrt_le_sqrt he).trans hClose) (hSqrt _ hG)
  refine h.trans (add_le_add_right ?_ _)
  let S := sobolevFormNorm (I i).dim (I i).ρ (I i).A (r.s i) H dH
  change 2 * Real.sqrt (D i) * (M + S) ≤ (2 * M * Real.sqrt (D i)) * (1 + S)
  have hS : 0 ≤ S := Real.sqrt_nonneg _
  have hSM : S ≤ M * S := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hM hS
  have hMS : M + S ≤ M*(1+S) := by
    rw [mul_add,mul_one]
    exact add_le_add_right hSM M
  calc
    _ ≤ 2 * Real.sqrt (D i) * (M*(1+S)) :=
      mul_le_mul_of_nonneg_left hMS (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
    _ = _ := by ring


end YauGap.Endpoint
