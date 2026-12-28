module
public import R545.ActualNormalizedGraphDerivatives
public import R545.ActualFoldNormalizedLaw

@[expose] public section
namespace R545.Actual
open MeasureTheory Set Metric R543.Actual R543.GroupedConvolution
open scoped ENNReal NNReal Classical BigOperators Pointwise Topology RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 7000000

def scalarCoordJet {d k:ℕ}(g:EVec d→ℝ)(hd:0 < d)(w:CoordWord d k)(x:EVec d):ℝ:=
  iteratedFDeriv ℝ (w.1.val+1) g x (reverseJetArgs (wordDirections hd w) (w.1.val+1))

def uniformGraphJet {d k:ℕ}(g:EVec d→ℝ)(hd:0 < d)(m:ℝ):Prop:=
  ∀x,∃w:CoordWord d k,2≤w.1.val+1 ∧ m≤|scalarCoordJet g hd w x|

theorem graphAppend_inner {d:ℕ}(θ:EVec (d+1))(x:EVec d)(a:ℝ):
    ⟪θ,graphAppend x a⟫=⟪graphBase θ,x⟫+graphHeight θ*a:=by
  rw[EuclideanSpace.inner_eq_star_dotProduct,EuclideanSpace.inner_eq_star_dotProduct]
  simp only[dotProduct,star_trivial]
  rw[Fin.sum_univ_castSucc]
  simp[graphAppend,graphBase,graphHeight]
  ring

theorem graphBase_basis_inner {d:ℕ}(θ:EVec (d+1))(i:Fin d):
    ⟪graphBase θ,EuclideanSpace.basisFun (Fin d) ℝ i⟫=θ i.castSucc:=by
  rw[EuclideanSpace.inner_basisFun_real]
  rfl

theorem normalizedGraph_coordJet_high {d k:ℕ}(g:EVec d→ℝ)(hg:ContDiff ℝ k g)(hd:0 < d)
    (z x:EVec d)(w:CoordWord d k)(hw:2≤w.1.val+1):
    coordJet (normalizedGraph g z) hd w x=graphAppend 0 (scalarCoordJet g hd w (z+x)):=by
  unfold coordJet scalarCoordJet
  rw[vectorJet_iteratedFDeriv _ (normalizedGraph_contDiff g hg z) _ _ (by omega)]
  beta_reduce
  rw[normalizedGraph_high_deriv g hg z x _ hw (by omega)]
  rfl

theorem normalizedGraph_height_derivative_bound {d k:ℕ}(g:EVec d→ℝ)(hg:ContDiff ℝ k g)(hk:2 ≤ k)
    {B:ℝ}(hB:0 ≤ B)(hDer:∀x,‖iteratedFDeriv ℝ 2 g x‖≤B)
    (z x:EVec d):
    ‖fderiv ℝ (normalizedGraphHeight g z) x‖≤B*‖x‖:=by
  rw[normalizedGraphHeight_derivative g hg (by omega)]
  have hD':Differentiable ℝ (fderiv ℝ g):=by
    have hC:ContDiff ℝ 1 (fderiv ℝ g):=hg.fderiv_right (m:=1) (by exact_mod_cast hk)
    exact hC.differentiable (by norm_num)
  have hBound(v:EVec d):‖fderiv ℝ (fderiv ℝ g) v‖≤B:=by
    have hEq:‖fderiv ℝ (fderiv ℝ g) v‖=‖iteratedFDeriv ℝ 2 g v‖:=by
      rw[←norm_iteratedFDeriv_fderiv,norm_iteratedFDeriv_one]
    rw[hEq];exact hDer v
  have h:= (convex_univ :Convex ℝ (univ:Set (EVec d))).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun v _=>(hD' v).hasFDerivAt.hasFDerivWithinAt) (fun v _=>hBound v) (mem_univ z) (mem_univ (z+x))
  simpa[dist_eq_norm] using h

/-- Actual compact cube normalized graph finite-type spanning,
quantitative uniformly over every lattice translate. -/
theorem actual_normalizedGraph_jet_lower {d k:ℕ}(g:EVec d→ℝ)(hg:ContDiff ℝ k g)
    (hd:0 < d)(hk:2 ≤ k){B m:ℝ}(hB:0 ≤ B)(hm:0 < m)
    (hDer:∀x,‖iteratedFDeriv ℝ 2 g x‖≤B)(hJet:uniformGraphJet (k:=k) g hd m):
    ∃m'>0,∀z x:EVec d,x∈unitCube→∀θ:EVec (d+1),‖θ‖=1→
      ∃w:CoordWord d k,m'≤|⟪θ,coordJet (normalizedGraph g z) hd w x⟫|:=by
  have hdR:0<(d:ℝ):=by exact_mod_cast hd
  have hd1:1≤(d:ℝ):=by exact_mod_cast hd
  let τ:ℝ:=1/(4*(d:ℝ)*(1+B*Real.sqrt d))
  have hτ:0<τ:=by dsimp[τ];positivity
  have hτhalf:τ≤1/2:=by
    dsimp[τ]
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith [mul_nonneg hdR.le (mul_nonneg hB (Real.sqrt_nonneg d))]
  let m':=min (τ*m) (1/(4*(d:ℝ)))
  refine ⟨m',lt_min (by positivity) (by positivity),fun z x hx θ hθ=>?_⟩
  let a:=graphHeight θ
  by_cases ha:τ≤|a|
  · obtain ⟨w,hw,hVal⟩:=hJet (z+x)
    refine ⟨w,(min_le_left _ _).trans ?_⟩
    rw[normalizedGraph_coordJet_high g hg hd z x w hw,graphAppend_inner,inner_zero_right,zero_add,abs_mul]
    exact mul_le_mul ha hVal hm.le (abs_nonneg _)
  · have ha':|a|≤1/2:=(le_of_not_ge ha).trans hτhalf
    have hcoord:∃i:Fin d,1/(2*(d:ℝ))≤|θ i.castSucc|:=by
      by_contra! hh
      have hsq:‖θ‖^2=∑i:Fin d,(θ i.castSucc)^2+a^2:=by
        rw[EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_castSucc];rfl
      have hSum:∑i:Fin d,(θ i.castSucc)^2≤(d:ℝ)*(1/(2*(d:ℝ)))^2:=by
        calc
          _ ≤ ∑_:Fin d,(1/(2*(d:ℝ)))^2:=Finset.sum_le_sum fun i _=>by
            rw[←sq_abs (θ i.castSucc)]
            exact pow_le_pow_left₀ (abs_nonneg _) (hh i).le 2
          _ = _:=by simp
      have hA:a^2≤(1/2:ℝ)^2:=by rw[←sq_abs];exact pow_le_pow_left₀ (abs_nonneg _) ha' 2
      have hsum':(d:ℝ)*(1/(2*(d:ℝ)))^2≤1/4:=by
        field_simp[hdR.ne'] <;> nlinarith [sq_nonneg ((d:ℝ)-1)]
      rw[hθ] at hsq
      linarith
    obtain ⟨i,hi⟩:=hcoord
    let w:CoordWord d k:=⟨⟨0,by omega⟩,fun _=>i⟩
    refine ⟨w,(min_le_right _ _).trans ?_⟩
    rw[coordJet_first _ hd w rfl]
    change 1/(4*(d:ℝ))≤|⟪θ,fderiv ℝ (normalizedGraph g z) x
        (EuclideanSpace.basisFun (Fin d) ℝ i)⟫|
    rw[normalizedGraph,graphMap_derivative _ _ ((normalizedGraphHeight_contDiff g hg z).differentiable (by exact_mod_cast (show k≠0 by omega)) x)]
    change 1/(4*(d:ℝ))≤|⟪θ,graphAppend (EuclideanSpace.basisFun (Fin d) ℝ i) 0+
      graphAppend 0 (fderiv ℝ (normalizedGraphHeight g z) x (EuclideanSpace.basisFun (Fin d) ℝ i))⟫|
    rw[graphAppend_add,add_zero,zero_add,graphAppend_inner,graphBase_basis_inner]
    let q:=fderiv ℝ (normalizedGraphHeight g z) x (EuclideanSpace.basisFun (Fin d) ℝ i)
    have hq:|q|≤B*Real.sqrt d:=by
      calc
        _ ≤ ‖fderiv ℝ (normalizedGraphHeight g z) x‖*‖EuclideanSpace.basisFun (Fin d) ℝ i‖:=by
          exact (fderiv ℝ (normalizedGraphHeight g z) x).le_opNorm _
        _ ≤ _:=by
          rw[(EuclideanSpace.basisFun (Fin d) ℝ).orthonormal.norm_eq_one,mul_one]
          exact (normalizedGraph_height_derivative_bound g hg hk hB hDer z x).trans
            (mul_le_mul_of_nonneg_left (unitCube_norm_bound x hx) hB)
    have hsmall:|a*q|≤1/(4*(d:ℝ)):=by
      rw[abs_mul]
      refine (mul_le_mul (le_of_not_ge ha) hq (abs_nonneg _) hτ.le).trans ?_
      dsimp[τ]
      field_simp[hdR.ne',show 1+B*Real.sqrt d≠0 by positivity] <;> nlinarith
    change 1/(4*(d:ℝ))≤|θ i.castSucc+a*q|
    have htri:=abs_add_le (θ i.castSucc+a*q) (-(a*q))
    rw[show θ i.castSucc+a*q+-(a*q)=θ i.castSucc by ring,abs_neg] at htri
    have hrel:1/(2*(d:ℝ))=2*(1/(4*(d:ℝ))):=by field_simp[hdR.ne'] <;> ring
    rw[hrel] at hi
    linarith

end
end R545.Actual
