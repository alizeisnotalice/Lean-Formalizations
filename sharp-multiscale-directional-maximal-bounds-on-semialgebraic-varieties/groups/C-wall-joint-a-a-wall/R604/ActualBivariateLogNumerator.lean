module
public import R604.ActualBivariateDifferential

@[expose] public section
namespace R604
open Set Filter Polynomial
open scoped Topology
noncomputable section

theorem bivariateDegreeLE_add {p q:RealBivariate}{M N:ℕ}
    (hp:bivariateDegreeLE p M)(hq:bivariateDegreeLE q N):bivariateDegreeLE (p+q) (max M N):=by
  constructor
  · exact (Polynomial.natDegree_add_le p q).trans (max_le_max hp.1 hq.1)
  · intro i
    rw [coeff_add]
    exact (Polynomial.natDegree_add_le _ _).trans (max_le_max (hp.2 _) (hq.2 _))

theorem bivariateDegreeLE_neg {p:RealBivariate}{M:ℕ}(h:bivariateDegreeLE p M):bivariateDegreeLE (-p) M:=by
  exact ⟨by simpa using h.1,fun i=>by simpa using h.2 i⟩

theorem bivariateDegreeLE_mono {p:RealBivariate}{M N:ℕ}(h:bivariateDegreeLE p M)(hm:M≤N):
    bivariateDegreeLE p N:=⟨h.1.trans hm,fun i=>(h.2 i).trans hm⟩

theorem bivariateDegreeLE_mul {p q:RealBivariate}{M N:ℕ}
    (hp:bivariateDegreeLE p M)(hq:bivariateDegreeLE q N):bivariateDegreeLE (p*q) (M+N):=by
  constructor
  · exact Polynomial.natDegree_mul_le.trans (Nat.add_le_add hp.1 hq.1)
  · apply (bivariate_swap_degree_iff _ _).mp
    rw [map_mul]
    exact Polynomial.natDegree_mul_le.trans
      (Nat.add_le_add ((bivariate_swap_degree_iff p M).mpr hp.2) ((bivariate_swap_degree_iff q N).mpr hq.2))

def bivariateLogDen (p:RealBivariate):RealBivariate:=Polynomial.X * bivariateDY p

def bivariateLogNumer (p:RealBivariate):RealBivariate:=
    ((-(bivariateDX (bivariateDX p))*bivariateDY p+bivariateDY (bivariateDX p)*bivariateDX p) *
      bivariateLogDen p)+bivariateDX p*
        (bivariateDX (bivariateLogDen p)*bivariateDY p-(bivariateDY (bivariateLogDen p)*bivariateDX p))

theorem bivariateLogDen_degree {p:RealBivariate}{M:ℕ}(hP:bivariateDegreeLE p M):
    bivariateDegreeLE (bivariateLogDen p) (M+1):=by
  unfold bivariateLogDen
  have hX:bivariateDegreeLE (Polynomial.X:RealBivariate) 1:=by
    constructor
    · simp
    · intro i
      rw [Polynomial.coeff_X]
      split_ifs <;> simp
  exact bivariateDegreeLE_mono (bivariateDegreeLE_mul hX (bivariateDY_degree hP)) (by omega)

theorem bivariateLogNumer_degree {p:RealBivariate}{M:ℕ}(hP:bivariateDegreeLE p M):
    bivariateDegreeLE (bivariateLogNumer p) (3*M+1):=by
  have hX:=bivariateDX_degree hP
  have hY:=bivariateDY_degree hP
  have hB:=bivariateLogDen_degree hP
  have hA:=bivariateDegreeLE_add (bivariateDegreeLE_mul (bivariateDegreeLE_neg (bivariateDX_degree hX)) hY)
    (bivariateDegreeLE_mul (bivariateDY_degree hX) hX)
  have hC:=bivariateDegreeLE_add (bivariateDegreeLE_mul (bivariateDX_degree hB) hY)
    (bivariateDegreeLE_neg (bivariateDegreeLE_mul (bivariateDY_degree hB) hX))
  unfold bivariateLogNumer
  apply bivariateDegreeLE_mono (bivariateDegreeLE_add (bivariateDegreeLE_mul hA hB)
    (bivariateDegreeLE_mul hX (by simpa only [sub_eq_add_neg] using hC)))
  omega

theorem bivariateEval_X (t y:ℝ):bivariateEval (Polynomial.X:RealBivariate) t y=y:=by simp [bivariateEval,bivariateAt]

theorem bivariateEval_neg (p:RealBivariate)(t y:ℝ):bivariateEval (-p) t y= -bivariateEval p t y:=by
  simp [bivariateEval,bivariateAt]

theorem bivariateEval_sub (p q:RealBivariate)(t y:ℝ):bivariateEval (p-q) t y=bivariateEval p t y-bivariateEval q t y:=by
  rw [sub_eq_add_neg,bivariateEval_add,bivariateEval_neg,sub_eq_add_neg]

theorem bivariate_implicit_log_derivative {p:RealBivariate}{g:ℝ→ℝ}{t dg:ℝ}
    (hg:HasDerivAt g dg t)(hRoot:∀ᶠ x in 𝓝 t,bivariateEval p x (g x)=0)
    (hY:bivariateEval (bivariateDY p) t (g t)≠0)(hg0:g t≠0):
    dg/g t= -bivariateEval (bivariateDX p) t (g t)/bivariateEval (bivariateLogDen p) t (g t):=by
  have H:=bivariate_implicit_derivative hg hRoot
  have hB:bivariateEval (bivariateLogDen p) t (g t)=g t*bivariateEval (bivariateDY p) t (g t):=by
    rw [bivariateLogDen,bivariateEval_mul,bivariateEval_X]
  rw [hB]
  field_simp
  nlinarith

/-- Exact second logarithmic derivative numerator for the original
algebraic graph, with a polynomial degree at most 3M+1. -/
theorem bivariate_log_ratio_deriv {p:RealBivariate}{g:ℝ→ℝ}{t dg:ℝ}
    (hg:HasDerivAt g dg t)(hRoot:∀ᶠ x in 𝓝 t,bivariateEval p x (g x)=0)
    (hY:bivariateEval (bivariateDY p) t (g t)≠0)(hg0:g t≠0):
    HasDerivAt (fun t=> -bivariateEval (bivariateDX p) t (g t)/bivariateEval (bivariateLogDen p) t (g t))
      (bivariateEval (bivariateLogNumer p) t (g t)/
        (bivariateEval (bivariateDY p) t (g t)*(bivariateEval (bivariateLogDen p) t (g t))^2)) t:=by
  have hB:bivariateEval (bivariateLogDen p) t (g t)=g t*bivariateEval (bivariateDY p) t (g t):=by
    rw [bivariateLogDen,bivariateEval_mul,bivariateEval_X]
  have hB0:bivariateEval (bivariateLogDen p) t (g t)≠0:=hB ▸ mul_ne_zero hg0 hY
  have hDer:= (bivariateEval_hasDerivAt (bivariateDX p) hg).neg.div
    (bivariateEval_hasDerivAt (bivariateLogDen p) hg) hB0
  apply hDer.congr_deriv
  simp only [Pi.neg_apply]
  have H:=bivariate_implicit_derivative hg hRoot
  unfold bivariateLogNumer
  simp only [bivariateEval_add,bivariateEval_mul,bivariateEval_neg,bivariateEval_sub]
  have hEq:dg= -bivariateEval (bivariateDX p) t (g t)/bivariateEval (bivariateDY p) t (g t):=by
    apply (eq_div_iff hY).mpr;linarith [H]
  rw [hEq]
  field_simp
  <;> ring

end
end R604
