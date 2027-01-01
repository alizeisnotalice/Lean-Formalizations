module
public import R604.ActualCurveChainPrefix

@[expose] public section
namespace R604
open Set
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 2000000

def curvePrefixCoordinate {n:ℕ}{a c:ℝ}(P:CurveChainPrefix n a c)(i:Fin n)(t:ℝ):ℝ:=P.X P.b t i

theorem curvePrefixVector_eq {n:ℕ}{a c:ℝ}(P:CurveChainPrefix n a c):
    curveCoordVector (curvePrefixCoordinate P)=P.X P.b:=by
  funext t
  ext i
  rfl

structure CurvePrefixGraph {n:ℕ}{a c:ℝ}(P:CurveChainPrefix n a c)(D:ℕ) where
  A:Fin n→SAExpr 2
  size_le:∀i,(A i).size≤D
  degree_le:∀i,(A i).degree≤D
  exact_graph:∀i,CurveScalarFormula (Ioo a c) (curvePrefixCoordinate P i) (A i)
  analytic_col:∀i,∀t∈Ioo a c,AnalyticAt ℝ (curvePrefixCoordinate P i) t

def curveDerivativeBudget (D:ℕ):ℕ:=cadQEBudget 2 (cadDerivativeBudget 0 D)

def curveChainStepBudget (D:ℕ):ℕ:=curveRatioBudget (curveDerivativeBudget D)

/-- At every cut-free surviving subinterval, either the actual last
column is constant, or one genuine derivative-weight pivot is
appended. All earlier columns are literally retained. -/
theorem actual_curve_chain_step {n D:ℕ}(hn:0<n){a c:ℝ}(P:CurveChainPrefix n a c)
    (G:CurvePrefixGraph P D):
    ∃T:Finset ℝ,T.card≤curvePivotCutBudget n (curveDerivativeBudget D)∧
      ∀a' c':ℝ,a'<c'→(Ioo a' c'⊆ Ioo a c)→(∀t∈Ioo a' c',t∉T)→
        (∃V:Ambient n,∀t∈Ioo a' c',P.X P.b t=V)∨
        ∃Q:CurveChainPrefix n a' c',Q.b=P.b+1∧
          (∀j≤P.b,Q.X j=P.X j)∧Nonempty (CurvePrefixGraph Q (curveChainStepBudget D)):=by
  let f:=curvePrefixCoordinate P
  let d:=fun i=>deriv (f i)
  obtain ⟨B,hBS,hBD,hB,hDer⟩:=actual_curve_derivative_column f G.A G.size_le G.degree_le G.exact_graph G.analytic_col
  have hDer':∀t∈Ioo a c,HasDerivAt (P.X P.b) (curveCoordVector d t) t:=by
    intro t ht
    simpa only [f,curvePrefixVector_eq] using hDer t ht
  obtain ⟨T,hTC,hT⟩:=actual_curve_pivot_cuts hn d B hBS hBD hB
  refine ⟨T,hTC,fun a' c' hac' hI hNo=>?_⟩
  let t₀:ℝ:=(a'+c')/2
  have ht₀:t₀∈Ioo a' c':=⟨by dsimp [t₀];linarith,by dsimp [t₀];linarith⟩
  obtain ⟨_,hPrep,hPivot⟩:=hT a' c' hac' ⟨t₀,ht₀,hI ht₀⟩ hNo
  rcases hPivot with hZero|⟨i,σ,hσ,hMax⟩
  · left
    apply actual_curve_zero_derivative_constant
    intro t ht
    have hEq:curveCoordVector d t=0:=by
      ext j
      exact hZero t ht j
    simpa only [hEq] using hDer' t (hI ht)
  · right
    have hNZ:∀t∈Ioo a' c',d i t≠0:=by
      intro t ht hZ
      have H:0<σ*d i t:=(hMax t ht).1
      rw [hZ,mul_zero] at H
      exact (lt_irrefl _ H)
    obtain ⟨C,hCS,hCD,hC,hCP,hCB,hCA,hCScale⟩:=
      actual_curve_normalized_column d B hBS hBD hB hI i σ hσ hNZ (fun t ht=>(hMax t ht).2)
        (fun j t ht=>(hPrep j).1 t ht)
    let Y:=curveCoordVector (curveNormalizedColumn d i σ)
    let w:=fun t=>σ*d i t
    have hw:∀t∈Ioo a' c',0<w t:=fun t ht=>(hMax t ht).1
    have hwC:ContinuousOn w (Ioo a' c'):=by
      intro t ht
      exact (((analyticAt_const (v:=σ)).mul ((hPrep i).1 t ht)).continuousAt).continuousWithinAt
    let P':=P.restrict hI
    have hDerivative:∀t∈Ioo a' c',HasDerivAt (P'.X P'.b) (w t • Y t) t:=by
      intro t ht
      change HasDerivAt (P.X P.b) (w t • Y t) t
      rw [←hCScale t ht]
      exact hDer' t (hI ht)
    let R:=P'.extend Y w i σ hσ hCP hCB hw hwC hDerivative
    have hRb:R.b=P.b+1:=rfl
    have hOld:∀j≤P.b,R.X j=P.X j:=by
      intro j hj
      change (if j=P.b+1 then Y else P.X j)=P.X j
      rw [if_neg (by omega)]
    have hLast:curvePrefixCoordinate R=curveNormalizedColumn d i σ:=by
      funext j t
      change (if P.b+1=P.b+1 then Y else P.X (P.b+1)) t j=_
      rw [if_pos rfl]
      rfl
    refine ⟨R,hRb,hOld,⟨?_⟩⟩
    refine ⟨C,hCS,hCD,?_,?_⟩
    · rw [hLast];exact hC
    · rw [hLast];exact hCA

end
end R604
