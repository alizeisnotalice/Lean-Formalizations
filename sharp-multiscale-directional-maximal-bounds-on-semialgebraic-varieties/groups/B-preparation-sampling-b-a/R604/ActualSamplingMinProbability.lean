module
public import R604.ActualMarkerFarScale
public import Mathlib.MeasureTheory.Constructions.Pi

@[expose] public section
namespace R604
open Set MeasureTheory Filter Function
open scoped ENNReal
noncomputable section

def uniqueSampleMin {Ω:Type*} {N:ℕ} (d:Ω→ℝ) (j:Fin N):Set (Fin N→Ω):=
  {x|∀i:Fin N,i≠j→d (x j)<d (x i)}

theorem uniqueSampleMin_measurable {Ω:Type*} [MeasurableSpace Ω] {N:ℕ}
    {d:Ω→ℝ} (hd:Measurable d) (j:Fin N):MeasurableSet (uniqueSampleMin d j):=by
  have H:uniqueSampleMin d j=⋂i:Fin N,⋂(_ : i≠j),{x:Fin N→Ω|d (x j)<d (x i)}:=by
    ext x
    simp [uniqueSampleMin]
  rw [H]
  exact MeasurableSet.iInter (fun i=>MeasurableSet.iInter (fun _=>measurableSet_lt (hd.comp (measurable_pi_apply j)) (hd.comp (measurable_pi_apply i))))

theorem uniqueSampleMin_pairwise {Ω:Type*} {N:ℕ} (d:Ω→ℝ):Pairwise (Disjoint on uniqueSampleMin (N:=N) d):=by
  intro i j hij
  apply disjoint_left.mpr
  intro x hi hj
  exact (not_lt_of_ge (hj i hij).le) (hi j hij.symm)

theorem uniqueSampleMin_equal_measure {Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω) [IsProbabilityMeasure μ]
    {N:ℕ} {d:Ω→ℝ} (hd:Measurable d) (i j:Fin N):
    (Measure.pi (fun _:Fin N=>μ)) (uniqueSampleMin d i)=(Measure.pi (fun _:Fin N=>μ)) (uniqueSampleMin d j):=by
  classical
  let e:Fin N≃Fin N:=Equiv.swap i j
  let F: (Fin N→Ω)≃ᵐ(Fin N→Ω):=MeasurableEquiv.piCongrLeft (fun _:Fin N=>Ω) e
  have hF:MeasurePreserving F (Measure.pi (fun _:Fin N=>μ)) (Measure.pi (fun _:Fin N=>μ)):=
    measurePreserving_piCongrLeft (α:=fun _:Fin N=>Ω) (fun _=>μ) e
  have hEi:e i=j:=by simp [e]
  have hEq:F ⁻¹' uniqueSampleMin d j=uniqueSampleMin d i:=by
    ext x
    change F x∈uniqueSampleMin d j ↔ x∈uniqueSampleMin d i
    have hApp:∀k,F x (e k)=x k:=fun k=>MeasurableEquiv.piCongrLeft_apply_apply (β:=fun _:Fin N=>Ω) e x k
    constructor
    · intro h k hk
      have hne:e k≠j:=by intro H;exact hk (e.injective (H.trans hEi.symm))
      have H:=h (e k) hne
      rw [←hEi,hApp,hApp] at H
      exact H
    · intro h k hk
      have hne:e.symm k≠i:=by intro H;apply hk;rw [←hEi,←H,e.apply_symm_apply]
      have H:=h (e.symm k) hne
      rw [←hApp i,←hApp (e.symm k),hEi,e.apply_symm_apply] at H
      exact H
  have H:=congrArg (fun ν:Measure (Fin N→Ω)=>ν (uniqueSampleMin d j)) hF.map_eq
  rw [Measure.map_apply hF.measurable (uniqueSampleMin_measurable hd j),hEq] at H
  exact H

/-- The literal exchangeability lemma, with ties allowed and
strict inequalities for the unique minimum. -/
theorem actual_unique_sample_min_probability {Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω) [IsProbabilityMeasure μ]
    {N:ℕ} {d:Ω→ℝ} (hd:Measurable d) (j:Fin N):
    (Measure.pi (fun _:Fin N=>μ)) (uniqueSampleMin d j)≤(N:ℝ≥0∞)⁻¹:=by
  let ν:Measure (Fin N→Ω):=Measure.pi (fun _:Fin N=>μ)
  have hSum:∑i:Fin N,ν (uniqueSampleMin d i)≤1:=by
    rw [←measure_biUnion_finset (s:=Finset.univ) (fun i _ j _ h=>uniqueSampleMin_pairwise d h) (fun i _=>uniqueSampleMin_measurable hd i)]
    exact (measure_mono (subset_univ _)).trans_eq (measure_univ)
  have hEq:∀i:Fin N,ν (uniqueSampleMin d i)=ν (uniqueSampleMin d j):=
    fun i=>uniqueSampleMin_equal_measure μ hd i j
  simp_rw [hEq,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hSum
  have H:=mul_le_mul' (a:=(N:ℝ≥0∞)⁻¹) le_rfl hSum
  have hN0:(N:ℝ≥0∞)≠0:=by exact_mod_cast (show N≠0 by have := j.isLt;omega)
  rw [←mul_assoc,ENNReal.inv_mul_cancel hN0 (by finiteness),one_mul,mul_one] at H
  exact H

end
end R604
