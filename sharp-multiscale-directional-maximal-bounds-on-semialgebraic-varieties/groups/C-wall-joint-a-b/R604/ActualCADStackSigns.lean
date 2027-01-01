module
public import R604.ActualCADStackContinuous

@[expose] public section
namespace R604
open Polynomial Set Filter
open scoped Classical Topology
noncomputable section

theorem continuous_locallyConstant_sign_of_zero {X:Type*}[TopologicalSpace X](f:X→ℝ)
    (hf:Continuous f)(hZ:IsLocallyConstant fun x=>f x=0):
    IsLocallyConstant fun x=>(f x<0,0<f x):=by
  apply (IsLocallyConstant.iff_eventually_eq _).2
  intro x
  rcases lt_trichotomy (f x) 0 with H|H|H
  · have hE:=hf.continuousAt.eventually_lt continuousAt_const H
    filter_upwards [hE] with y hy
    simp [H,hy,not_lt_of_ge H.le,not_lt_of_ge hy.le]
  · filter_upwards [hZ.eventually_eq x] with y hy
    have h0:f y=0:=(Iff.of_eq hy).mpr H
    simp [H,h0]
  · have hE:=continuousAt_const.eventually_lt hf.continuousAt H
    filter_upwards [hE] with y hy
    simp [H,hy,not_lt_of_ge H.le,not_lt_of_ge hy.le]

theorem cadStackSample_same_sign {n s D N:ℕ}
    (F:Fin s→MvPolynomial (Fin (n+1)) ℝ)(hF:∀i,(F i).totalDegree≤D)
    (C:Set (Ambient n))(hC:∀x∈C,∀y∈C,CADSameProjectionZeroPattern (D:=D) F x y)
    (hN:∀x:C,(cadRealRootUnion (D:=D) F x.val).card=N)(hCon:IsPreconnected C)
    (k:ℕ)(b:Bool)(hk:CADValidStackLabel N k b)(i:CADDerivativeIndex s D)(x y:C):
    sameRealSign
     ((cadSpecializedRealPolynomial F i x.val).eval (cadStackSample (D:=D) F k b x.val))
     ((cadSpecializedRealPolynomial F i y.val).eval (cadStackSample (D:=D) F k b y.val)):=by
  let f:=fun x:C=>(cadSpecializedRealPolynomial F i x.val).eval (cadStackSample (D:=D) F k b x.val)
  have hc:Continuous f:=cadRealPolynomial_eval_continuous_of_sample F hF C i _
    (cadStackSample_continuous F hF C hC hN k b)
  have hZ:IsLocallyConstant fun x=>f x=0:=cadStackSample_zero_locallyConstant F hF C hC hN k b hk i
  letI:PreconnectedSpace C:=isPreconnected_iff_preconnectedSpace.mp hCon
  have h:= (continuous_locallyConstant_sign_of_zero f hc hZ).apply_eq_of_isPreconnected
    isPreconnected_univ (Set.mem_univ x) (Set.mem_univ y)
  exact ⟨Iff.of_eq (congrArg Prod.fst h),Iff.of_eq (congrArg Prod.snd h)⟩

theorem polynomial_same_sign_of_no_roots (p:ℝ[X]){x y:ℝ}(hxy:x≤y)
    (hNo:∀t∈Icc x y,p.eval t≠0):sameRealSign (p.eval x) (p.eval y):=by
  have hX:=hNo x ⟨le_rfl,hxy⟩
  have hY:=hNo y ⟨hxy,le_rfl⟩
  have hPos:0<p.eval x↔0<p.eval y:=by
    constructor
    · intro h
      by_contra! hy
      obtain ⟨z,hz,h0⟩:=intermediate_value_Icc' hxy p.continuous.continuousOn
        (show (0:ℝ)∈Icc (p.eval y) (p.eval x) from ⟨hy,h.le⟩)
      exact hNo z hz h0
    · intro h
      by_contra! hx
      obtain ⟨z,hz,h0⟩:=intermediate_value_Icc hxy p.continuous.continuousOn
        (show (0:ℝ)∈Icc (p.eval x) (p.eval y) from ⟨hx,h.le⟩)
      exact hNo z hz h0
  exact ⟨by
    have h1: p.eval x<0↔¬0<p.eval x:=by constructor <;> intro h <;> (first | linarith | exact lt_of_le_of_ne (le_of_not_gt h) hX)
    have h2: p.eval y<0↔¬0<p.eval y:=by constructor <;> intro h <;> (first | linarith | exact lt_of_le_of_ne (le_of_not_gt h) hY)
    rw [h1,h2,hPos],hPos⟩

theorem cad_same_fiberLabel_same_sign {n s D:ℕ}
    (F:Fin s→MvPolynomial (Fin (n+1)) ℝ)(x:Ambient n)(i:CADDerivativeIndex s D)
    (a b:ℝ)(hLabel:cutLabel (cadRealRootUnion (D:=D) F x) a =
      cutLabel (cadRealRootUnion (D:=D) F x) b):
    sameRealSign (cadSpecializedRealPolynomial F i x |>.eval a)
      (cadSpecializedRealPolynomial F i x |>.eval b):=by
  let p:=cadSpecializedRealPolynomial F i x
  change sameRealSign (p.eval a) (p.eval b)
  by_cases hp:p=0
  · simp [hp,sameRealSign]
  have H:∀l r:ℝ,l<r→cutLabel (cadRealRootUnion (D:=D) F x) l =
      cutLabel (cadRealRootUnion (D:=D) F x) r→sameRealSign (p.eval l) (p.eval r):=by
    intro l r hlr hl
    apply polynomial_same_sign_of_no_roots p hlr.le
    intro t ht h
    have ht0:t∈p.roots.toFinset:=Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp).mpr h)
    exact cutLabel_equal_no_root hlr hl t ht (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,ht0⟩)
  rcases lt_trichotomy a b with hab|rfl|hab
  · exact H a b hab hLabel
  · exact sameRealSign_refl _
  · exact sameRealSign_symm (H b a hab hLabel.symm)

theorem cadSpecializedRealPolynomial_iterated_derivative {n s D:ℕ}
    (F:Fin s→MvPolynomial (Fin (n+1)) ℝ)(i:CADDerivativeIndex s D)(x:Ambient n):
    cadSpecializedRealPolynomial F i x=(Polynomial.derivative^[i.2.val])
      (parameterPolynomialSpecialize (splitLastPolynomial (F i.1)) x):=by
  unfold cadSpecializedRealPolynomial cadProjectedDerivative parameterPolynomialSpecialize
  induction i.2.val with
  | zero=>rfl
  | succ k ih=>rw [Function.iterate_succ_apply',Function.iterate_succ_apply',←Polynomial.derivative_map,ih]

end
end R604
