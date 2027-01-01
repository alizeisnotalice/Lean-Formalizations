module

public import Gap.Endpoint.OverlapBochnerCost
public import Mathlib.MeasureTheory.Function.LpSeminorm.Prod
public import Mathlib.Analysis.InnerProductSpace.ProdL2

@[expose] public noncomputable section

namespace YauGap.Endpoint

open MeasureTheory Filter Set InnerProductSpace
open scoped ENNReal Topology InnerProductSpace

variable {Ω T V : Type*} [MeasurableSpace Ω] [MeasurableSpace T]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-- Fubini for the physical L² pairing once the two genuine integrals
are integrable. -/
theorem time_inner_fubini (μ : Measure Ω) (ν : Measure T) [SFinite μ] [SFinite ν]
    {F : Ω × T → V} (z : Lp V 2 μ)
    (q : T → Lp V 2 μ) (hRep : ∀ᵐ t ∂ν, ⇑(q t) =ᵐ[μ] fun x => F (x,t))
    (hW : MemLp (fun x => ∫ t,F (x,t) ∂ν) 2 μ)
    (hH : Integrable (fun y : Ω × T => ⟪z y.1,F y⟫_ℝ) (μ.prod ν))
    (hfSl : ∀ᵐ x ∂μ, Integrable (fun t => F (x,t)) ν) :
    Integrable (fun t => ⟪z,q t⟫_ℝ) ν ∧
      ⟪z,hW.toLp _⟫_ℝ = ∫ t,⟪z,q t⟫_ℝ ∂ν := by
  let H (y : Ω × T) := ⟪z y.1,F y⟫_ℝ
  have hT : (fun t => ∫ x,H (x,t) ∂μ) =ᵐ[ν] fun t => ⟪z,q t⟫_ℝ := by
    filter_upwards [hRep] with t ht
    rw [L2.inner_def]
    exact integral_congr_ae (ht.mono fun x hx => congrArg (fun v : V => ⟪z x,v⟫_ℝ) hx.symm)
  refine ⟨hH.integral_prod_right.congr hT,?_⟩
  rw [L2.inner_def]
  calc
    (∫ x,⟪z x,hW.toLp _ x⟫_ℝ ∂μ) = ∫ x,∫ t,H (x,t) ∂ν ∂μ := by
      apply integral_congr_ae
      filter_upwards [hW.coeFn_toLp,hfSl] with x hx hi
      rw [hx,← integral_inner hi]
    _ = ∫ y,H y ∂μ.prod ν := (integral_prod H hH).symm
    _ = ∫ t,∫ x,H (x,t) ∂μ ∂ν := integral_prod_symm H hH
    _ = ∫ t,⟪z,q t⟫_ℝ ∂ν := integral_congr_ae hT
/-- A finite time integral represented pointwise is paired in physical
L² by the actual Fubini integral. No measurability of selected L²
representatives as functions of time is needed. -/
theorem finite_time_inner_fubini (μ : Measure Ω) (ν : Measure T) [SFinite μ]
    [IsFiniteMeasure ν] {F : Ω × T → V} (hF : MemLp F 2 (μ.prod ν)) (z : Lp V 2 μ)
    (q : T → Lp V 2 μ) (hRep : ∀ᵐ t ∂ν, ⇑(q t) =ᵐ[μ] fun x => F (x,t))
    (hW : MemLp (fun x => ∫ t,F (x,t) ∂ν) 2 μ) :
    Integrable (fun t => ⟪z,q t⟫_ℝ) ν ∧
      ⟪z,hW.toLp _⟫_ℝ = ∫ t,⟪z,q t⟫_ℝ ∂ν := by
  let H (y : Ω × T) := ⟪z y.1,F y⟫_ℝ
  have hz : MemLp (fun y : Ω × T => z y.1) 2 (μ.prod ν) := (Lp.memLp z).comp_fst ν
  have hH : Integrable H (μ.prod ν) := by
    refine (L2.integrable_inner (𝕜 := ℝ) (hz.toLp _) (hF.toLp _)).congr ?_
    filter_upwards [hz.coeFn_toLp,hF.coeFn_toLp] with y h₁ h₂
    rw [h₁,h₂]
  have hfSl : ∀ᵐ x ∂μ, Integrable (fun t => F (x,t)) ν := by
    have hSq := (hF.integrable_norm_pow (p := 2) (by norm_num)).prod_right_ae
    filter_upwards [hSq,hF.aestronglyMeasurable.prodMk_left] with x hs hm
    exact ((memLp_two_iff_integrable_sq_norm hm).mpr hs).integrable (by norm_num)
  exact time_inner_fubini μ ν z q hRep hW hH hfSl

end YauGap.Endpoint
