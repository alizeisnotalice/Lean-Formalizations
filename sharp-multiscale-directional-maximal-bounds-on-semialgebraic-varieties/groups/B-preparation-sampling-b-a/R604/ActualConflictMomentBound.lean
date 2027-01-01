module
public import R604.ActualConflictMomentGeneral

@[expose] public section
namespace R604
open Set MeasureTheory Filter
open scoped ENNReal Classical
noncomputable section
universe u v w

/-- The first conflict moment estimate for any genuine finite marked
sample model. All constants precede the sample size and model.
The structural hypothesis is the four-witness retention; the
per-half cardinal bound is the actual combinatorial segment count. -/
theorem actual_conflict_moment_bound (b:ℝ)(hb:0<b):
    ∃C:ℝ≥0∞,C≠⊤∧∀{β:Type u}{Ω:Type v}{γ:Type w}[Fintype β][DecidableEq β][MeasurableSpace Ω]
      [Fintype γ][DecidableEq γ] (D:ConflictSampleModel β Ω γ)(μ:Measure Ω)[IsProbabilityMeasure μ]
      (hR:16≤Fintype.card β)(M:ℕ)
      (hM:∀H∈(Finset.univ:Finset β).powersetCard (Fintype.card β/2),∀x,(D.groups H x).card≤M),
      (∫⁻x:β→Ω,∑c∈D.groups Finset.univ (fun i=>x i),(μ (D.bad Finset.univ (fun i=>x i) c))^b
        ∂Measure.pi (fun _=>μ))≤(M:ℝ≥0∞)*C*((Fintype.card β-Fintype.card β/2+1:ℕ):ℝ≥0∞)^(-b):=by
  obtain ⟨C,hC,HC⟩:=conflict_ENNReal_moment b hb
  refine ⟨256*C,by finiteness,?_⟩
  intro β Ω γ _ _ _ _ _ D μ _ hR M hM
  let P:Finset (Finset β):=(Finset.univ:Finset β).powersetCard (Fintype.card β/2)
  let ν:Measure (β→Ω):=Measure.pi (fun _=>μ)
  let Q:=fun x:β→Ω=>∑c∈D.groups Finset.univ (fun i=>x i),(μ (D.bad Finset.univ (fun i=>x i) c))^b
  have hP:0<P.card:=by dsimp [P];rw [Finset.card_powersetCard,Finset.card_univ];exact Nat.choose_pos (by omega)
  have hp0:(P.card:ℝ≥0∞)≠0:=by exact_mod_cast hP.ne'
  have hpTop:(P.card:ℝ≥0∞)≠⊤:=by finiteness
  have H:(∫⁻x,(P.card:ℝ≥0∞)*Q x∂ν)≤∫⁻x,256*∑H∈P,D.halfCost μ b H x∂ν:=
    lintegral_mono (D.pointwise_half μ b hR)
  rw [lintegral_const_mul' _ _ hpTop,lintegral_const_mul' _ _ (by norm_num),
    lintegral_finsetSum _ (fun H _=>D.halfCost_measurable μ b H)] at H
  have HB:∀H∈P,(∫⁻x,D.halfCost μ b H x∂ν)≤
      (M:ℝ≥0∞)*C*((Fintype.card β-Fintype.card β/2+1:ℕ):ℝ≥0∞)^(-b):=by
    intro H hH
    have HH:=D.halfCost_bound μ b hb C HC H M (hM H hH)
    have hCard:H.card=Fintype.card β/2:=(Finset.mem_powersetCard.mp hH).2
    simpa [hCard,ν] using HH
  have H' := H.trans (mul_le_mul' le_rfl (Finset.sum_le_sum HB))
  rw [Finset.sum_const,nsmul_eq_mul] at H'
  have H'':(P.card:ℝ≥0∞)*(∫⁻x,Q x∂ν)≤
      (P.card:ℝ≥0∞)*((M:ℝ≥0∞)*(256*C)*((Fintype.card β-Fintype.card β/2+1:ℕ):ℝ≥0∞)^(-b)):=by
    refine H'.trans_eq ?_
    ac_rfl
  have Hc:=mul_le_mul' (a:=(P.card:ℝ≥0∞)⁻¹) le_rfl H''
  rw [←mul_assoc,ENNReal.inv_mul_cancel hp0 hpTop,one_mul,←mul_assoc,ENNReal.inv_mul_cancel hp0 hpTop,one_mul] at Hc
  exact Hc

end
end R604
