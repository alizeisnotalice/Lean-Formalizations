module
public import R604.ActualPreparedHigherDimensionalPolynomial
public import R604.ActualGroupDimensionZero
public import R604.ActualGroupScaleSquared

@[expose] public section
namespace R604
open Set MeasureTheory Filter Polynomial
open scoped ENNReal Classical
noncomputable section
universe u
set_option maxHeartbeats 3000000

/-- Actual group theorem in square norm form, uniformly over all
finite observed labels of a genuine semialgebraic carrier. -/
def GroupSquareBound (a n s k:ℕ)(p:ℕ[X])(C:ℝ≥0∞):Prop:=
  ∀{D:ℕ}{S:Set (Ambient a)}{V:Ambient a→Fin s→Ambient (n+1)},
    GroupCarrier D k S V→∀(E:Finset (Ambient a)),(∀z∈E,z∈S)→∀f:AmbientL2 (n+1),
      (∫⁻x,(groupMaximal E V f x)^2∂volume)≤
        C*((p.eval D:ℕ):ℝ≥0∞)*groupScaleSquared k E.card*ENNReal.ofReal ‖f‖^2

theorem actual_groupSquareBound_zero (a n s:ℕ):
    ∃p:ℕ[X],∃C:ℝ≥0∞,C≠⊤∧GroupSquareBound a n s 0 p C:=by
  refine ⟨cadBudgetPoly a,24^s,by finiteness,?_⟩
  intro D S V H E hE f
  have h:=actual_group_dimensionZero_square a n s H E id hE f
  simpa only [id_eq,cadBudgetPoly_eval,groupScaleSquared,if_true,mul_one] using h

theorem actual_groupSquareBound_one (a n s:ℕ):
    ∃p:ℕ[X],∃C:ℝ≥0∞,C≠⊤∧GroupSquareBound a n s 1 p C:=by
  obtain ⟨C,hC,H⟩:=actual_group_dimensionOne_square a n s
  refine ⟨groupDimOneBudgetPoly a (n+1) s,C,hC,?_⟩
  intro D S V hV E hE f
  simpa [groupScaleSquared] using H hV E id hE f

theorem groupScaleSquared_two (N:ℕ):
    (ENNReal.ofReal ((N:ℝ)^(1/4:ℝ)))^2=groupScaleSquared 2 N:=by
  simp only [groupScaleSquared,show (2:ℕ)≠0 by decide,show (2:ℕ)≠1 by decide,if_false]
  rw [←ENNReal.ofReal_rpow_of_nonneg (Nat.cast_nonneg N) (by norm_num:0≤(1/4:ℝ)),
    ←ENNReal.rpow_natCast,←ENNReal.rpow_mul,ENNReal.ofReal_natCast]
  norm_num

/-- The prepared-cell estimate for arbitrary dimension m+1≥2,
uniform in all actually possible derivative-chain lengths b. The
fixed constants and polynomial are independent of the original
label count, complexity, and all sign/zero choices. -/
theorem actual_uniform_prepared_group_bound (m n s:ℕ)(hm:1≤m)
    (Q pL:ℕ[X])(CL:ℝ≥0∞)(hCL:CL≠⊤)(hInd:GroupSquareBound m n (s*(n+1)) m pL CL):
    ∃p:ℕ[X],∃C:ℝ≥0∞,C≠⊤∧∀{D:ℕ}{α:Type u}[Fintype α]
      (P:SamplingPreparedCell m (n+1) s D α)(hQ:P.K≤((Q.eval D:ℕ):ℝ))
      (hN:1≤Fintype.card α)(f:AmbientL2 (n+1)),
      (∫⁻x,(groupMaximal Finset.univ P.original f x)^2∂volume)≤
        C*((p.eval D:ℕ):ℝ≥0∞)*groupScaleSquared (m+1) (Fintype.card α)*ENNReal.ofReal ‖f‖^2:=by
  have hSpec:∀b:Fin s→Fin (n+1),∃p:ℕ[X],∃C:ℝ≥0∞,C≠⊤∧∀{D:ℕ}{α:Type u}[Fintype α]
      (P:SamplingPreparedCell m (n+1) s D α)(hb:P.b=fun i=>(b i).val)(hQ:P.K≤((Q.eval D:ℕ):ℝ))
      (hN:1≤Fintype.card α)(f:AmbientL2 (n+1)),
      (∫⁻x,(groupMaximal Finset.univ P.original f x)^2∂volume)≤
        C*((p.eval D:ℕ):ℝ≥0∞)*groupScaleSquared (m+1) (Fintype.card α)*ENNReal.ofReal ‖f‖^2:=by
    intro b
    by_cases hm1:m=1
    · subst m
      obtain ⟨p,C,hC,H⟩:=actual_prepared_twoDimensional_polynomial n s (fun i=>(b i).val) Q
      refine ⟨p,C,hC,?_⟩
      intro D α _ P hb hQ hN f
      simpa only [groupScaleSquared_two] using H P hb hQ hN f
    · have hm2:2≤m:=by omega
      have hI:∀{G:ℕ}(T:Finset (Ambient m)){S:Set (Ambient m)}{W:Ambient m→Fin (s*(n+1))→Ambient (n+1)},
        GroupCarrier G m S W→(∀z∈T,z∈S)→∀g:AmbientL2 (n+1),
        (∫⁻x,(groupMaximal T W g x)^2∂volume)≤
          CL*((pL.eval G:ℕ):ℝ≥0∞)*(T.card:ℝ≥0∞)^(((m:ℝ)-1)/(m:ℝ))*ENNReal.ofReal ‖g‖^2:=by
        intro G T S W hW hT g
        simpa [groupScaleSquared,show m≠0 by omega,hm1] using hInd hW T hT g
      obtain ⟨p,C,hC,H⟩:=actual_prepared_higherDimensional_polynomial n s m hm2 (fun i=>(b i).val) Q pL CL hCL hI
      refine ⟨p,C,hC,?_⟩
      intro D α _ P hb hQ hN f
      have hE:(((m+1:ℕ):ℝ)-1)/((m+1:ℕ):ℝ)=(m:ℝ)/(m+1:ℕ):=by push_cast;ring
      simpa [groupScaleSquared,show m+1≠0 by omega,show m+1≠1 by omega,show m≠0 by omega,hE] using H P hb hQ hN f
  choose p C hC H using hSpec
  let pAll:ℕ[X]:=∑b:Fin s→Fin (n+1),p b
  let CAll:ℝ≥0∞:=∑b:Fin s→Fin (n+1),C b
  refine ⟨pAll,CAll,by unfold CAll;exact ENNReal.sum_ne_top.mpr (fun b _=>hC b),?_⟩
  intro D α _ P hQ hN f
  have hNon:(Finset.univ:Finset α).Nonempty:=Finset.one_le_card.mp (by simpa using hN)
  obtain ⟨z,hz⟩:=hNon
  have hLen:∀i:Fin s,P.b i<n+1:=by
    intro i
    rw [←P.hb z i]
    exact (P.D z i).length_lt_dim (P.hac z)
  let b:Fin s→Fin (n+1):=fun i=>⟨P.b i,hLen i⟩
  have hb:P.b=fun i=>(b i).val:=rfl
  have hP:(p b).eval D≤pAll.eval D:=by
    unfold pAll
    rw [Polynomial.eval_finsetSum]
    exact Finset.single_le_sum (f:=fun i=>(p i).eval D) (fun _ _=>Nat.zero_le _) (Finset.mem_univ b)
  have hB:(C b)≤CAll:=Finset.single_le_sum (f:=C) (fun _ _=>zero_le) (Finset.mem_univ b)
  exact (H b P hb hQ hN f).trans (mul_le_mul' (mul_le_mul' (mul_le_mul' hB (by exact_mod_cast hP)) le_rfl) le_rfl)

end
end R604
