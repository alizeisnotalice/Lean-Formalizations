module
public import R604.ActualBivariateFactorDegree

@[expose] public section
namespace R604
open Set Polynomial
noncomputable section

def bivariateEval (p:RealBivariate)(t y:ℝ):ℝ:=(bivariateAt p t).eval y

theorem bivariateEval_mul (p q:RealBivariate)(t y:ℝ):
    bivariateEval (p*q) t y=bivariateEval p t y*bivariateEval q t y:=by
  simp [bivariateEval,bivariateAt,Polynomial.map_mul]

theorem bivariateEval_zero (t y:ℝ):bivariateEval 0 t y=0:=by simp [bivariateEval,bivariateAt]

theorem bivariateEval_add (p q:RealBivariate)(t y:ℝ):
    bivariateEval (p+q) t y=bivariateEval p t y+bivariateEval q t y:=by
  simp [bivariateEval,bivariateAt,Polynomial.map_add]

theorem bivariateEval_continuous (p:RealBivariate):Continuous (fun x:ℝ×ℝ=>bivariateEval p x.1 x.2):=by
  induction p using Polynomial.induction_on' with
  | add p q hp hq=>simp only [bivariateEval_add];exact hp.add hq
  | monomial n a=>
    have H:∀t y:ℝ,bivariateEval (monomial n a) t y=a.eval t*y^n:=by
      intro t y;rw [bivariateEval,bivariateAt,Polynomial.map_monomial,Polynomial.eval_monomial];rfl
    simp_rw [H]
    exact (a.continuous.comp continuous_fst).mul (continuous_snd.pow _)

/-- Along an irreducible, nonconstant algebraic branch every
polynomial is either zero identically on the branch, or its
zeros project into an explicit finite cut of quadratic degree.
This dichotomy uses actual Gauss and resultant identities, not
a semialgebraic monotonicity premise. -/
theorem actual_irreducible_branch_cut {p q:RealBivariate}{M:ℕ}
    (hp:Irreducible p)(hDeg:0<p.natDegree)
    (hP:bivariateDegreeLE p M)(hQ:bivariateDegreeLE q M):
    (∀t y:ℝ,bivariateEval p t y=0→bivariateEval q t y=0)∨
     ∃E:Finset ℝ,E.card≤2*M^2∧∀t y:ℝ,bivariateEval p t y=0→bivariateEval q t y=0→t∈E:=by
  let φ:=algebraMap (Polynomial ℝ) (FractionRing (Polynomial ℝ))
  have hPrim:=bivariate_irreducible_primitive hp hDeg
  have hIrred:Irreducible (p.map φ):=
    (Polynomial.IsPrimitive.irreducible_iff_irreducible_map_fraction_map (K:=FractionRing (Polynomial ℝ)) hPrim).mp hp
  rcases dvd_or_isCoprime (p.map φ) (q.map φ) hIrred with hD|hC
  · left
    obtain ⟨r,rfl⟩:=Polynomial.IsPrimitive.dvd_of_fraction_map_dvd_fraction_map hPrim hD
    intro t y h
    rw [bivariateEval_mul,h,zero_mul]
  · right
    exact bivariate_projection_cut hP hQ (Or.inl hDeg.ne') hC

theorem actual_irreducible_branch_sign {p q:RealBivariate}{M:ℕ}
    (hp:Irreducible p)(hDeg:0<p.natDegree)
    (hP:bivariateDegreeLE p M)(hQ:bivariateDegreeLE q M):
    ∃T:Finset ℝ,T.card≤2*M^2∧∀u v:ℝ,u≤v→(∀t∈Icc u v,t∉T)→
      ∀g:ℝ→ℝ,ContinuousOn g (Icc u v)→(∀t∈Icc u v,bivariateEval p t (g t)=0)→
      (bivariateEval q u (g u)=0↔bivariateEval q v (g v)=0)∧
      (0<bivariateEval q u (g u)↔0<bivariateEval q v (g v)):=by
  rcases actual_irreducible_branch_cut hp hDeg hP hQ with hAll|⟨T,hT,hCuts⟩
  · refine ⟨∅,by simp,?_⟩
    intro u v huv hNo g hg hRoot
    rw [hAll _ _ (hRoot u ⟨le_rfl,huv⟩),hAll _ _ (hRoot v ⟨huv,le_rfl⟩)]
    exact ⟨Iff.rfl,Iff.rfl⟩
  · refine ⟨T,hT,?_⟩
    intro u v huv hNo g hg hRoot
    let f:=fun t=>bivariateEval q t (g t)
    have hF:ContinuousOn f (Icc u v):=(bivariateEval_continuous q).comp_continuousOn (continuous_id.continuousOn.prodMk hg)
    have hn:∀t∈Icc u v,f t≠0:=fun t ht h=>hNo t ht (hCuts t (g t) (hRoot t ht) h)
    have hU:=hn u ⟨le_rfl,huv⟩
    have hV:=hn v ⟨huv,le_rfl⟩
    change (f u=0↔f v=0)∧(0<f u↔0<f v)
    refine ⟨iff_of_false hU hV,?_⟩
    constructor
    · intro h
      by_contra! h'
      obtain ⟨t,ht,hz⟩:=intermediate_value_Icc' huv hF (show (0:ℝ)∈Icc (f v) (f u) from ⟨h',h.le⟩)
      exact hn t ht hz
    · intro h
      by_contra! h'
      obtain ⟨t,ht,hz⟩:=intermediate_value_Icc huv hF (show (0:ℝ)∈Icc (f u) (f v) from ⟨h',h.le⟩)
      exact hn t ht hz

end
end R604
