module
public import R604.ActualParameterBooleanSignQueries

@[expose] public section
namespace R604
open Polynomial Set List SignType
noncomputable section

def parameterQueryValues (d:ℕ):List ℤ:=(List.range (2*d+1)).map (fun (j:ℕ)=>(j:ℤ)-(d:ℤ))

theorem parameterQueryValues_mem (d:ℕ)(k:ℤ)(hk:|k|≤(d:ℤ)):k∈parameterQueryValues d:=by
  have hB:=abs_le.mp hk
  have h:k+(d:ℤ)≥0:=by omega
  let j:ℕ:=(k+(d:ℤ)).toNat
  have hj:(j:ℤ)=k+(d:ℤ):=Int.toNat_of_nonneg h
  unfold parameterQueryValues
  refine List.mem_map.mpr ⟨j,List.mem_range.mpr ?_,?_⟩ <;> omega

theorem actual_parameterTarski_value_bound {n:ℕ}(P Q:ParameterPolynomial n)(y:Ambient n):
    |tarskiQueryOn (parameterPolynomialSpecialize P y) (parameterPolynomialSpecialize Q y) univ|≤
      (P.natDegree:ℤ):=by
  classical
  let p:=parameterPolynomialSpecialize P y
  let q:=parameterPolynomialSpecialize Q y
  change |tarskiQueryOn p q univ|≤_
  simp only [tarskiQueryOn,Set.mem_univ,Finset.filter_true]
  calc
    _≤∑t∈p.roots.toFinset,|(sign (q.eval t):ℤ)|:=Finset.abs_sum_le_sum_abs _ _
    _≤∑_t∈p.roots.toFinset,(1:ℤ):=by
      apply Finset.sum_le_sum
      intro t _
      generalize sign (q.eval t)=s
      cases s <;> decide
    _=(p.roots.toFinset.card:ℤ):=by simp
    _≤(P.natDegree:ℤ):=by
      exact_mod_cast (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' p).trans
        (Polynomial.natDegree_map_le (f:=MvPolynomial.eval (fun i=>y i)) (p:=P)))

abbrev ParameterIntegerBranch (n:ℕ):=SAExpr n×ℤ

def parameterQueryBranches {n:ℕ}(P:ParameterPolynomial n):ParameterSignQueries n→List (ParameterIntegerBranch n)
  | []=>[(.truth,0)]
  | q::qs=>(parameterQueryValues P.natDegree).flatMap (fun k=>
      (parameterQueryBranches P qs).map (fun b=>
        (.conj (parameterTarskiExpr P q.2 k) b.1,q.1*k+b.2)))

theorem parameterQueryBranches_sound {n:ℕ}(P:ParameterPolynomial n)(L:ParameterSignQueries n)
    (y:Ambient n)(b:ParameterIntegerBranch n)(hb:b∈parameterQueryBranches P L)(hx:b.1.holds y):
    b.2=queryRootCount (parameterPolynomialSpecialize P y) (specializeSignQueries L y):=by
  induction L generalizing b with
  | nil=>
    have he:b=(SAExpr.truth,0):=by simpa [parameterQueryBranches] using hb
    rw [he]
    rfl
  | cons q qs ih=>
    simp only [parameterQueryBranches,List.mem_flatMap,List.mem_map] at hb
    obtain ⟨k,hk,b',hb',rfl⟩:=hb
    change (parameterTarskiExpr P q.2 k).holds y∧b'.1.holds y at hx
    have hq:=(parameterTarskiExpr_exact P q.2 k y).mp hx.1
    have ht:=ih b' hb' hx.2
    simp only [specializeSignQueries,List.map_cons,queryRootCount,List.sum_cons]
    rw [hq]
    exact congrArg (_+·) ht

theorem parameterQueryBranches_complete {n:ℕ}(P:ParameterPolynomial n)(L:ParameterSignQueries n)
    (y:Ambient n):
    ∃b∈parameterQueryBranches P L,b.1.holds y∧
      b.2=queryRootCount (parameterPolynomialSpecialize P y) (specializeSignQueries L y):=by
  induction L with
  | nil=>exact ⟨(.truth,0),by simp [parameterQueryBranches],trivial,rfl⟩
  | cons q qs ih=>
    let k:=tarskiQueryOn (parameterPolynomialSpecialize P y) (parameterPolynomialSpecialize q.2 y) univ
    have hk:k∈parameterQueryValues P.natDegree:=parameterQueryValues_mem _ _ (actual_parameterTarski_value_bound P q.2 y)
    obtain ⟨b,hb,hx,hv⟩:=ih
    refine ⟨(.conj (parameterTarskiExpr P q.2 k) b.1,q.1*k+b.2),?_,?_,?_⟩
    · exact List.mem_flatMap.mpr ⟨k,hk,List.mem_map.mpr ⟨b,hb,rfl⟩⟩
    · exact ⟨(parameterTarskiExpr_exact P q.2 k y).mpr rfl,hx⟩
    · simp only [specializeSignQueries,List.map_cons,queryRootCount,List.sum_cons]
      exact congrArg (_+·) hv

def parameterRootExistsExpr {n:ℕ}(P:ParameterPolynomial n)(a:SAExpr (n+1)):SAExpr n:=
  SAExpr.orList (((parameterQueryBranches P (parameterFiniteSignQueries a)).filter
    (fun b=>0<b.2)).map Prod.fst)

theorem parameterRootExistsExpr_exact {n:ℕ}(P:ParameterPolynomial n)(a:SAExpr (n+1))(y:Ambient n):
    (parameterRootExistsExpr P a).holds y↔
      ∃t∈(parameterPolynomialSpecialize P y).roots.toFinset,a.holds (concatAmbient y (scalarPoint t)):=by
  simp only [parameterRootExistsExpr,SAExpr.orList_exact,List.mem_map,List.mem_filter,decide_eq_true_eq]
  simp_rw [←trueFiberExpr_evaluation]
  rw [←queryRootCount_pos_iff]
  constructor
  · rintro ⟨_,⟨b,⟨hb,hpos⟩,rfl⟩,hx⟩
    have h:=parameterQueryBranches_sound P (parameterFiniteSignQueries a) y b hb hx
    rw [parameterFiniteSignQueries_specialize] at h
    rwa [←h]
  · intro h
    obtain ⟨b,hb,hx,he⟩:=parameterQueryBranches_complete P (parameterFiniteSignQueries a) y
    rw [parameterFiniteSignQueries_specialize] at he
    exact ⟨_,⟨b,⟨hb,he.symm ▸ h⟩,rfl⟩,hx⟩

end
end R604
