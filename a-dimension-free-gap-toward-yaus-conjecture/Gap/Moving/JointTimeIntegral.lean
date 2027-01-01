module

public import Gap.Moving.PotentialTestGreen
public import Mathlib.Topology.Order.ProjIcc
public import Mathlib.Analysis.Calculus.FDeriv.Partial

@[expose] public noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff Topology

namespace YauGap.Moving

/-- Variable lower endpoints of a continuous compact-time family
preserve joint continuity in the endpoint and spatial parameter. -/
theorem continuousOn_joint_time_integral {X V : Type*} [TopologicalSpace X]
    [FirstCountableTopology X] [LocallyCompactSpace X] [NormedAddCommGroup V]
    [NormedSpace ℝ V] [CompleteSpace V] {a b : ℝ} (hab : a ≤ b)
    {f : ℝ → X → V}
    (hf : ContinuousOn (fun p : X × ℝ => f p.2 p.1) (univ ×ˢ Icc a b)) :
    ContinuousOn (fun p : X × ℝ => ∫ l in p.2..b, f l p.1) (univ ×ˢ Icc a b) := by
  let κ := fun l : ℝ => (projIcc a b hab l : ℝ)
  let g := fun l x => f (κ l) x
  have hκ : Continuous κ := continuous_subtypeVal.comp continuous_projIcc
  have hκJ (l : ℝ) : κ l ∈ Icc a b := (projIcc a b hab l).2
  have hκeq (l : ℝ) (hl : l ∈ Icc a b) : κ l = l :=
    congrArg Subtype.val (projIcc_of_mem hab hl)
  have hg : Continuous (fun p : X × ℝ => g p.2 p.1) := by
    apply continuousOn_univ.mp
    exact hf.comp (continuous_fst.prodMk (hκ.comp continuous_snd)).continuousOn
      (fun p _ => ⟨mem_univ _,hκJ p.2⟩)
  let F := fun (p : X × ℝ) (l : ℝ) => g ((b-p.2)*l+p.2) p.1
  have hF : Continuous (Function.uncurry F) := by
    have harg : Continuous (fun p : (X × ℝ) × ℝ => (p.1.1,(b-p.1.2)*p.2+p.1.2)) := by fun_prop
    exact hg.comp harg
  have hv := (continuous_const.sub continuous_snd : Continuous (fun p : X × ℝ => b-p.2)).smul
    (continuous_parametric_integral_of_continuous (μ := volume) hF (isCompact_Icc (a := (0:ℝ)) (b := 1)))
  apply hv.continuousOn.congr
  intro p hp
  change (∫ l in p.2..b, f l p.1) = (b-p.2) • ∫ l in Icc 0 1, F p l
  rw [← restrict_Ioc_eq_restrict_Icc,← intervalIntegral.integral_of_le zero_le_one]
  have he := intervalIntegral.smul_integral_comp_mul_add (a := (0:ℝ)) (b := 1)
    (fun l => g l p.1) (b-p.2) p.2
  change _ = (b-p.2) • ∫ l in (0:ℝ)..1, g ((b-p.2)*l+p.2) p.1
  rw [he,show (b-p.2)*0+p.2=p.2 by ring,show (b-p.2)*1+p.2=b by ring]
  apply intervalIntegral.integral_congr
  intro l hl
  have hIp : p.2 ∈ Icc a b := hp.2
  rw [uIcc_of_le hIp.2] at hl
  change f l p.1 = f (κ l) p.1
  rw [hκeq l ⟨hIp.1.trans hl.1,hl.2⟩]

end YauGap.Moving
