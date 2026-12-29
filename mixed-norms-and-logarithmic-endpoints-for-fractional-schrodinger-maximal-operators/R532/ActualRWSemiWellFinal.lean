module
public import R532.ActualRWSemiWellLiteral

@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset Metric Asymptotics
open scoped Classical ENNReal NNReal Topology BigOperators
noncomputable section
set_option maxHeartbeats 5000000

theorem rwFourRich_mass_bound (P:Finset (ℤ×ℤ))(v:ℤ×ℤ→ℝ)(hv:∀p∈P,0≤ v p)
    (δ:ℝ)(V:ℕ)(t:ℤ×ℤ)(b:ℝ):
    b*(rwFourRichParents P v δ V b t).card≤ rwWeightTotal P v:=by
  let R:=rwFourRichParents P v δ V b t
  have hM(q:ℤ×ℤ)(hq:q∈R):b≤ rwFourCoarseMass P v δ V t q:=(Finset.mem_filter.mp hq).2
  have hM'(q:ℤ×ℤ):rwFourCoarseMass P v δ V t q≤ rwWeightedParentMass P v V q:=by
    unfold rwFourCoarseMass rwWeightedParentMass
    exact Finset.sum_le_sum_of_subset_of_nonneg (fun p hp=>Finset.mem_filter.mpr
      ⟨(Finset.mem_filter.mp hp).1,(Finset.mem_filter.mp hp).2.1⟩)
      (fun p hp _=>hv p (Finset.mem_filter.mp hp).1)
  calc
    _=∑q∈R,b:=by simp [R,nsmul_eq_mul,mul_comm]
    _≤∑q∈R,rwWeightedParentMass P v V q:=Finset.sum_le_sum (fun q hq=>(hM q hq).trans (hM' q))
    _≤∑q∈P.image (rwParent V),rwWeightedParentMass P v V q:=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun q _ _=>rwParentMass_nonnegative P v hv _ q)
    _=_:=rwParentMass_total P v V

theorem rw_actual_lemma51_all (e:ℕ)(he:0<e){A:ℝ}(hA:1≤ A):
    ∃C:ℝ,0<C∧∀M N:ℕ,M≤ N→
      let E:=rwSemiWellRoundedSchedule M e he
      ∀D:RWSemiWellPoints M ((M+e-1)/e) N E A,∀T:Finset (ℤ×ℤ),
      (∀t∈T,D.goodTube t)→∀a b:ℝ,2≤ a→0<b→
      (rwScale 2 N)^(1-2*(1/(e:ℝ)))*rwWeightTotal D.P D.v<a*b→
      (∀t∈T,a≤(rwFourRichParents D.P D.v (rwScale 2 N) (2^(N-M)) b t).card)→
      (T.card:ℝ)≤ C*(rwWeightTotal D.P D.v)^2/(a^3*b^2)*(rwScale 2 N)^(-5*(1/(e:ℝ))):=by
  by_cases h:2<e
  · exact rw_actual_lemma51_rounded e h hA
  · refine ⟨1,by norm_num,?_⟩
    intro M N hMN
    dsimp only
    intro D T hT a b ha hb hMass hRich
    have ha':0<a:=by linarith
    have hW:=D.total_pos
    by_cases hT':T.Nonempty
    · obtain ⟨t,ht⟩:=hT'
      have H₁:a*b≤ rwWeightTotal D.P D.v:=
        (mul_le_mul_of_nonneg_right (hRich t ht) hb.le).trans
          ((by rw [mul_comm];exact rwFourRich_mass_bound D.P D.v D.nonnegative _ _ t b) :
            ((rwFourRichParents D.P D.v (rwScale 2 N) (2^(N-M)) b t).card:ℝ)*b≤_)
      have he':0<(e:ℝ):=by exact_mod_cast he
      have he2:(e:ℝ)≤2:=by exact_mod_cast (le_of_not_gt h)
      have hε:(1:ℝ)/2≤1/(e:ℝ):=by apply (le_div_iff₀ he').2;linarith only [he2]
      have H₂:1≤(rwScale 2 N)^(1-2*(1/(e:ℝ))):=by
        rw [rwScale_real_threshold]
        apply Real.one_le_rpow (by norm_num)
        exact mul_nonneg (by linarith only [hε]) (Nat.cast_nonneg _)
      have H₃:=mul_le_mul_of_nonneg_right H₂ hW.le
      rw [one_mul] at H₃
      exact False.elim ((not_le_of_gt hMass) (H₁.trans H₃))
    · rw [Finset.not_nonempty_iff_eq_empty.mp hT',Finset.card_empty,Nat.cast_zero]
      have hPow:0≤(rwScale 2 N)^(-5*(1/(e:ℝ))):=Real.rpow_nonneg (rwScale_pos (by norm_num) N).le _
      positivity

end
end R532
