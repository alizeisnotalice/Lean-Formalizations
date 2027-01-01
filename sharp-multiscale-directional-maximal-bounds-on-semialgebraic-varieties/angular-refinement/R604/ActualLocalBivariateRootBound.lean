module
public import R604.ActualLemma51Scalar

@[expose] public section
namespace R604
open Set Filter Polynomial
open scoped Topology NNReal
noncomputable section

/-- With nonzero leading specialization, all nearby real roots
have one fixed local bound. This supplies the compactness input
for honest root-continuation (no roots disappearing to infinity). -/
theorem actual_local_bivariate_root_bound (p:RealBivariate)(t:ℝ)
    (hLead:p.leadingCoeff.eval t≠0):
    ∃B:ℝ,0<B∧∀ᶠu in 𝓝 t,∀y:ℝ,bivariateEval p u y=0→|y|<B:=by
  classical
  let δ:ℝ≥0:=‖p.leadingCoeff.eval t‖₊/2
  have hPos:0<‖p.leadingCoeff.eval t‖₊:=nnNorm_pos.mpr hLead
  have hδ:0<δ:=by dsimp [δ];exact div_pos hPos (by norm_num)
  have hL:∀ᶠu in 𝓝 t,δ<‖p.leadingCoeff.eval u‖₊:=
    continuousAt_const.eventually_lt (p.leadingCoeff.continuous.continuousAt.nnNorm) (by dsimp [δ];exact half_lt_self hPos)
  let K:ℝ≥0:= (∑i∈Finset.range (p.natDegree+1),‖(p.coeff i).eval t‖₊)+1
  have hK:∀ᶠu in 𝓝 t,∀i∈Finset.range (p.natDegree+1),‖(p.coeff i).eval u‖₊<K:=by
    apply (eventually_all_finset _).mpr
    intro i hi
    apply (p.coeff i).continuous.continuousAt.nnNorm.eventually_lt continuousAt_const
    dsimp [K]
    have H:‖(p.coeff i).eval t‖₊≤∑j∈Finset.range (p.natDegree+1),‖(p.coeff j).eval t‖₊:=
      Finset.single_le_sum (f:=fun j=>‖(p.coeff j).eval t‖₊) (fun _ _=>zero_le) hi
    exact H.trans_lt (lt_add_of_pos_right _ (by norm_num))
  let B:ℝ≥0:=K/δ+1
  refine ⟨(B:ℝ),by dsimp [B];positivity,?_⟩
  filter_upwards [hL,hK] with u hu hK'
  have hu0:p.leadingCoeff.eval u≠0:=by
    intro h
    rw [h,nnnorm_zero] at hu
    exact not_lt_of_ge (zero_le) hu
  have hDeg:=bivariateAt_degree hu0
  have hP:bivariateAt p u≠0:=by
    intro h
    have hh:=congrArg (fun p:Polynomial ℝ=>p.coeff (p.natDegree)) h
    have hC:(bivariateAt p u).coeff p.natDegree=p.leadingCoeff.eval u:=by
      rw [bivariateAt,Polynomial.coeff_map,Polynomial.coeff_natDegree];rfl
    rw [←hC,h] at hu0
    simp at hu0
  have hLC:(bivariateAt p u).leadingCoeff=p.leadingCoeff.eval u:=by
    rw [←Polynomial.coeff_natDegree,hDeg,bivariateAt,Polynomial.coeff_map,Polynomial.coeff_natDegree]
    rfl
  intro y hy
  have hRoot: (bivariateAt p u).IsRoot y:=hy
  have hBound:(bivariateAt p u).cauchyBound≤B:=by
    apply (Polynomial.cauchyBound_le (B:=K) ?_).trans
    · rw [hLC]
      exact add_le_add (div_le_div_of_nonneg_left (show 0≤K from zero_le) hδ hu.le) le_rfl
    · intro i hi
      rw [hDeg] at hi
      have H:=hK' i (Finset.mem_range.mpr (hi.trans_le (Nat.le_succ _)))
      exact le_of_lt (by simpa [bivariateAt,Polynomial.coeff_map] using H)
  have H:‖y‖₊ < B:=(Polynomial.IsRoot.norm_lt_cauchyBound hP hRoot).trans_le hBound
  exact_mod_cast H

end
end R604
