module
public import R604.ActualPolynomialWallComponents
public import Mathlib.Algebra.MvPolynomial.Funext

@[expose] public section
namespace R604
open Set Filter MvPolynomial
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 1000000

theorem actual_nonzero_polynomial_dense_complement {n:ℕ}(p:MvPolynomial (Fin n) ℝ)(hp:p≠0):
    Dense {x:Ambient n|saEval p x≠0}:=by
  apply dense_iff_inter_open.mpr
  intro U hU hNon
  by_contra H
  have hz:∀x∈U,saEval p x=0:=by
    intro x hx
    by_contra he
    exact H ⟨x,hx,he⟩
  obtain ⟨x,hx⟩:=hNon
  have hA:AnalyticOnNhd ℝ (saEval p) Set.univ:=by
    intro z hz
    exact analytic_saEval_of_coord id z (fun j=>ambientCoordinate_analytic j z) p
  have h0:AnalyticOnNhd ℝ (fun _:Ambient n=>(0:ℝ)) Set.univ:=
    fun z hz=>analyticAt_const
  have hEq:saEval p=ᶠ[𝓝 x](fun _=>0):=Filter.Eventually.mono (hU.mem_nhds hx) hz
  have heq:=hA.eq_of_eventuallyEq h0 hEq
  apply hp
  apply MvPolynomial.funext
  intro u
  exact congrFun heq (WithLp.toLp 2 u)

theorem actual_same_sign_nonzero_on_preconnected {X:Type*}[TopologicalSpace X]
    (f:X→ℝ)(hf:Continuous f)(S:Set X)(hConn:IsPreconnected S)(hS:∀x∈S,f x≠0)
    {x y:X}(hx:x∈S)(hy:y∈S):sameRealSign (f x) (f y):=by
  let g:S→ℝ:=fun z=>f z.val
  have hG:Continuous g:=hf.comp continuous_subtype_val
  have hZ:IsLocallyConstant fun z:S=>g z=0:=by
    apply (IsLocallyConstant.iff_eventually_eq _).2
    intro z
    filter_upwards with w
    exact propext (iff_of_false (hS w.val w.property) (hS z.val z.property))
  letI:PreconnectedSpace S:=isPreconnected_iff_preconnectedSpace.mp hConn
  have h:=(continuous_locallyConstant_sign_of_zero g hG hZ).apply_eq_of_isPreconnected
    isPreconnected_univ (Set.mem_univ (⟨x,hx⟩:S)) (Set.mem_univ (⟨y,hy⟩:S))
  exact ⟨Iff.of_eq (congrArg Prod.fst h),Iff.of_eq (congrArg Prod.snd h)⟩

theorem SAExpr.cutPolynomial_nonzero_atoms {n:ℕ}(a:SAExpr n)(x:Ambient n)
    (h:saEval a.cutPolynomial x≠0)(p:MvPolynomial (Fin n) ℝ)(hp:p∈a.atoms)(hp0:p≠0):
    saEval p x≠0:=by
  intro h0
  apply h
  unfold SAExpr.cutPolynomial saEval
  rw [map_prod]
  exact Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨hp,hp0⟩) h0

/-- Exact mixed-order L^n component estimate for arbitrary OPEN Boolean
semialgebraic sets. Every original open complement component contains a
point avoiding all nonzero low-degree atoms, whose full combined-wall
component remains inside the original set by actual sign invariance. -/
theorem actual_open_semialgebraic_wall_components {n D L:ℕ}{Y:Set (Ambient n)}
    (hY:SemialgebraicComplexity D Y)(hOpen:IsOpen Y)
    (Q:MvPolynomial (Fin n) ℝ)(hL:Q.totalDegree≤L)(hL1:1≤L):
    let U:={x∈Y|saEval Q x≠0}
    Finite (actualTopologicalComponents U)∧
      Nat.card (actualTopologicalComponents U)≤(2*D^2+3)^n*L^n:=by
  obtain ⟨a,ha,hd,he⟩:=hY
  let R:=a.cutPolynomial*Q
  let U: Set (Ambient n):={x∈Y|saEval Q x≠0}
  let V: Set (Ambient n):={x|saEval R x≠0}
  let C:=actualTopologicalComponents U
  have hUOpen:IsOpen U:=hOpen.inter (isOpen_ne.preimage (saEval_continuous Q))
  have hDense:=actual_nonzero_polynomial_dense_complement a.cutPolynomial a.cutPolynomial_ne_zero
  have hRep:∀K:C,∃z∈K.val,z∈V:=by
    intro K
    obtain ⟨x,hx,hK⟩:=K.property
    have hKOpen:IsOpen K.val:=hK.symm ▸ hUOpen.connectedComponentIn
    have hNon:K.val.Nonempty:=⟨x,hK.symm ▸ mem_connectedComponentIn hx⟩
    obtain ⟨z,hz,hCut⟩:=(dense_iff_inter_open.mp hDense) K.val hKOpen hNon
    have hzU: z∈U:=connectedComponentIn_subset U x (hK ▸ hz)
    refine ⟨z,hz,?_⟩
    change saEval (a.cutPolynomial*Q) z≠0
    unfold saEval
    rw [map_mul]
    exact mul_ne_zero hCut hzU.2
  choose r hr hV using hRep
  have hVeq:∀z:Ambient n,z∈V↔saEval a.cutPolynomial z≠0∧saEval Q z≠0:=by
    intro z
    change saEval (a.cutPolynomial*Q) z≠0↔_
    unfold saEval
    rw [map_mul,mul_ne_zero_iff]
  have hSub:∀K:C,connectedComponentIn V (r K)⊆U:=by
    intro K z hz
    obtain ⟨x,hx,hK⟩:=K.property
    have hxU:r K∈U:=connectedComponentIn_subset U x (hK ▸ hr K)
    have hA':r K∈a.denotation:=Eq.mpr (congrArg (fun T:Set (Ambient n)=>r K∈T) he) hxU.1
    have hA:a.holds (r K):=hA'
    have hzV:=connectedComponentIn_subset V (r K) hz
    have hRzero:saEval a.cutPolynomial z≠0∧saEval Q z≠0:=
      (hVeq z).mp hzV
    refine ⟨?_,hRzero.2⟩
    apply Eq.mp (congrArg (fun T:Set (Ambient n)=>z∈T) he)
    apply (a.holds_same_atom_signs (r K) z ?_).mp hA
    intro p hp
    by_cases hp0:p=0
    · simp [hp0,saEval,sameRealSign]
    · apply actual_same_sign_nonzero_on_preconnected (saEval p) (saEval_continuous p)
        (connectedComponentIn V (r K)) isPreconnected_connectedComponentIn _ (mem_connectedComponentIn (hV K)) hz
      intro w hw
      have hW:w∈V:=connectedComponentIn_subset V (r K) hw
      exact a.cutPolynomial_nonzero_atoms w ((hVeq w).mp hW).1 p hp hp0
  let f:C→actualTopologicalComponents V:=fun K=>⟨connectedComponentIn V (r K),r K,hV K,rfl⟩
  have hf:Function.Injective f:=by
    intro K K' h
    apply Subtype.ext
    have hCC:connectedComponentIn V (r K)=connectedComponentIn V (r K'):=congrArg Subtype.val h
    have hMem:r K'∈connectedComponentIn V (r K):=hCC.symm ▸ mem_connectedComponentIn (hV K')
    have hCon:IsPreconnected (connectedComponentIn V (r K)):=isPreconnected_connectedComponentIn
    have hK':r K'∈connectedComponentIn U (r K):=
      (hCon.subset_connectedComponentIn (mem_connectedComponentIn (hV K)) (hSub K)) hMem
    obtain ⟨x,hx,hxK⟩:=K.property
    obtain ⟨y,hy,hyK⟩:=K'.property
    calc
      K.val=connectedComponentIn U x:=hxK
      _=connectedComponentIn U (r K):=connectedComponentIn_eq (hxK ▸ hr K)
      _=connectedComponentIn U (r K'):=connectedComponentIn_eq hK'
      _=connectedComponentIn U y:=(connectedComponentIn_eq (hyK ▸ hr K')).symm
      _=K'.val:=hyK.symm
  have hR:R.totalDegree≤D^2+L:=(MvPolynomial.totalDegree_mul _ _).trans
    (Nat.add_le_add ((a.cutPolynomial_degree).trans (by rw [pow_two];gcongr)) hL)
  have H:=actual_polynomial_wall_components R hR
  haveI:Finite (actualTopologicalComponents V):=H.1
  refine ⟨Finite.of_injective f hf,(Nat.card_le_card_of_injective f hf).trans (H.2.trans ?_)⟩
  rw [←mul_pow]
  apply Nat.pow_le_pow_left
  nlinarith

end
end R604
