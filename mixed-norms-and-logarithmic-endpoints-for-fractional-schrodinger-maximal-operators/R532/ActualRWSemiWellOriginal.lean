module
public import R532.ActualRWSemiWellFinal

@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset Metric Asymptotics
open scoped Classical ENNReal NNReal Topology BigOperators
noncomputable section
set_option maxHeartbeats 4000000

theorem rwSemiWell_uniform_from_ratio (F:Finset (ℤ×ℤ))(v:ℤ×ℤ→ℝ)
    (hF:F.Nonempty)(hv:∀q∈F,0≤ v q){A:ℝ}(hA:1≤ A)
    (hRatio:∀q∈F,∀r∈F,v q≤ A*v r)(q:ℤ×ℤ)(hq:q∈F):
    v q≤ A*(∑r∈F,v r)/F.card ∧ (∑r∈F,v r)/(A*F.card)≤ v q:=by
  have hF':0<(F.card:ℝ):=by exact_mod_cast Finset.card_pos.mpr hF
  have hA':0<A:=zero_lt_one.trans_le hA
  constructor
  · apply (le_div_iff₀ hF').2
    calc
      _=∑r∈F,v q:=by simp [nsmul_eq_mul,mul_comm]
      _≤∑r∈F,A*v r:=Finset.sum_le_sum (fun r hr=>hRatio q hq r hr)
      _=_:=by rw [Finset.mul_sum]
  · apply (div_le_iff₀ (mul_pos hA' hF')).2
    calc
      _≤∑r∈F,A*v q:=Finset.sum_le_sum (fun r hr=>hRatio r hr q hq)
      _=_:=by simp [nsmul_eq_mul];ring

theorem rw_actual_lemma51_original_dyadic
    (e:ℕ)(he:0<e){A:ℝ}(hA:1≤ A):
    ∃C:ℝ,0<C∧∀M N:ℕ,M≤ N→
      let E:=rwSemiWellRoundedSchedule M e he
      ∀D:RWSemiWellPoints M ((M+e-1)/e) N E A,∀T:Finset (ℤ×ℤ),
      (∀t∈T,-1≤ rwScale 2 N*t.1 ∧ rwScale 2 N*((t.1:ℝ)+1)≤1)→
      (∀t∈T,∀j≤ e,1≤ j→(rwSemiTubeCount N (E.d j) D.P t:ℝ)≤
        (rwScale 2 M)^(-(1/(e:ℝ)))*rwScale 2 (E.d j)*(rwSemiParents N (E.d j) D.P).card)→
      ∀a b:ℝ,2≤ a→0<b→
      (rwScale 2 N)^(1-2*(1/(e:ℝ)))*rwWeightTotal D.P D.v<a*b→
      (∀t∈T,a≤(rwFourRichParents D.P D.v (rwScale 2 N) (2^(N-M)) b t).card)→
      (T.card:ℝ)≤ C*(rwWeightTotal D.P D.v)^2/(a^3*b^2)*(rwScale 2 N)^(-5*(1/(e:ℝ))):=by
  obtain ⟨C,hC,H⟩:=rw_actual_lemma51_all e he hA
  refine ⟨C,hC,?_⟩
  intro M N hMN
  dsimp only
  intro D T hT hCap a b ha hb hProd hRich
  have hP:(rwScale 2 M)^(-(1/(e:ℝ)))≤(2:ℝ)^((M+e-1)/e:ℕ):=by
    rw [rwScale_as_rpow,←Real.rpow_mul (by norm_num),←Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (by simpa only [neg_mul_neg,mul_comm] using (rwSemiWellRounded_H M e he).1)
  have hGood:∀t∈T,D.goodTube t:=by
    intro t ht
    refine ⟨hT t ht,?_⟩
    intro j hj hj1
    exact (hCap t ht j hj hj1).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hP (rwScale_pos (by norm_num) _).le) (Nat.cast_nonneg _))
  exact H M N hMN D T hGood a b ha hb hProd hRich

end
end R532
