module
public import R604.ActualPlaneDirectionFormula
public import R604.ActualGroupChartGraph

@[expose] public section
namespace R604
open Set MvPolynomial
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000

def planeChartDirections {n d:ℕ}(Z:Set (PlaneMatrix n))(e:Fin d↪Fin n)(ω:Ambient d):Set (Ambient n):=
  {v|∃P∈Z,∃J:Matrix (Fin n) (Fin d) ℝ,ActualPlaneGraphChart P e J∧v=actualGraphLinear J ω}

/-- Quantitative image dimension of genuine chart directions:
the finite-fiber graph preserves intrinsic k, and fixed selected
coordinates force codimension n−d. The constants are uniform
in the arbitrary fixed input vector ω. -/
theorem actual_plane_direction_image {n d:ℕ}(e:Fin d↪Fin n):
    ∃C:ℕ,∀{D k:ℕ}{Z:Set (PlaneMatrix n)},PlaneCarrier d k D Z→∀ω:Ambient d,
      SemialgebraicComplexity (cadExistBlockBudget n (n*n+n) (D+C+2*n+2)) (planeChartDirections Z e ω)∧
        realDimensionLE (planeChartDirections Z e ω) (min k (n-d)):=by
  obtain ⟨C,hC⟩:=actual_plane_direction_formula e
  refine ⟨C+2,?_⟩
  intro D k Z hZ ω
  obtain ⟨hP,hS,hDim⟩:=hZ
  obtain ⟨A,hAS,hAD,hA⟩:=hS
  obtain ⟨B,hBS,hBD,hB⟩:=hC ω
  let Q:SAExpr (n*n+n):=.conj B (groupChartRestriction A)
  have hQS:Q.size≤D+C+2:=by
    have H:=groupChartRestriction_bound (d:=n) A hAS hAD
    simp only [Q,SAExpr.size];omega
  have hQD:Q.degree≤D+C+2:=by
    have H:=groupChartRestriction_bound (d:=n) A hAS hAD
    simp only [Q,SAExpr.degree];exact max_le (by omega) (by omega)
  have hQ:∀x:Ambient (n*n),∀v:Ambient n,Q.holds (concatAmbient x v)↔
      x∈flattenPlane '' Z∧∃J:Matrix (Fin n) (Fin d) ℝ,
        ActualPlaneGraphChart (unflattenPlane x) e J∧v=actualGraphLinear J ω:=by
    intro x v
    change B.holds _∧(groupChartRestriction A).holds _↔_
    have hAx:A.holds x↔x∈flattenPlane '' Z:=by rw [←hA];rfl
    rw [hB,groupChartRestriction_exact,hAx]
    tauto
  let H:=Q.denotation
  let f:Fin n↪Fin (n*n+n):=Fin.natAddEmb (n*n)
  have hSuffix:∀x:Ambient (n*n),∀v:Ambient n,coordinateProjection f (concatAmbient x v)=v:=by
    intro x v;ext i
    change concatAmbient x v (Fin.natAdd (n*n) i)=v i
    simp [concatAmbient]
  have hPrefix:∀x:Ambient (n*n),∀v:Ambient n,wallPrefix (concatAmbient x v)=x:=by
    intro x v;ext i;simp [wallPrefix,concatAmbient]
  have hImg:coordinateProjection f '' H=planeChartDirections Z e ω:=by
    ext v
    constructor
    · rintro ⟨z,hz,rfl⟩
      obtain ⟨x,u,rfl⟩:=cadTuplePoint_surj (n:=n*n) (k:=n) z
      let v':Ambient n:=WithLp.toLp 2 u
      obtain ⟨hx,J,hJ,hv⟩:=(hQ x v').mp hz
      obtain ⟨P,hPZ,he⟩:=hx
      have hPX:unflattenPlane x=P:=by rw [←he,unflattenPlane_flatten]
      exact ⟨P,hPZ,J,hPX ▸ hJ,by change coordinateProjection f (concatAmbient x v')=_;rw [hSuffix];exact hv⟩
    · rintro ⟨P,hPZ,J,hJ,rfl⟩
      refine ⟨concatAmbient (flattenPlane P) (actualGraphLinear J ω),?_ ,hSuffix _ _⟩
      apply (hQ _ _).mpr
      refine ⟨⟨P,hPZ,rfl⟩,J,?_ ,rfl⟩
      rw [unflattenPlane_flatten];exact hJ
  obtain ⟨U,hUS,hUD,hU⟩:=actual_cad_coordinate_quantitative_qe Q hQS hQD f
  have hBudget:D+C+2+2*n+2=D+(C+2)+2*n+2:=by omega
  rw [hBudget] at hUS hUD
  refine ⟨⟨U,hUS,hUD,hU.trans hImg⟩,?_⟩
  have hFin:∀y:Ambient (n*n),Set.Finite {z∈H|wallPrefix z=y}:=by
    intro y
    apply Set.Subsingleton.finite
    intro p hp q hq
    obtain ⟨x,u,rfl⟩:=cadTuplePoint_surj (n:=n*n) (k:=n) p
    obtain ⟨x',u',rfl⟩:=cadTuplePoint_surj (n:=n*n) (k:=n) q
    let v:Ambient n:=WithLp.toLp 2 u
    let v':Ambient n:=WithLp.toLp 2 u'
    have hpx:x=y:=(hPrefix x v).symm.trans hp.2
    have hqx:x'=y:=(hPrefix x' v').symm.trans hq.2
    subst x'
    subst x
    obtain ⟨hy,J,hJ,hv⟩:=(hQ y v).mp hp.1
    obtain ⟨_,K,hK,hv'⟩:=(hQ y v').mp hq.1
    have hRank:IsPlaneProjection d (unflattenPlane y):=by
      obtain ⟨P,hPZ,rfl⟩:=hy;rw [unflattenPlane_flatten];exact hP P hPZ
    have hEq:=actualGraphLinear_unique hRank hJ hK
    change concatAmbient y v=concatAmbient y v'
    rw [hv,hv',hEq]
  have hBase:wallPrefix '' H⊆flattenPlane '' Z:=by
    rintro _ ⟨z,hz,rfl⟩
    obtain ⟨x,u,rfl⟩:=cadTuplePoint_surj (n:=n*n) (k:=n) z
    change wallPrefix (concatAmbient x (WithLp.toLp 2 u))∈_
    rw [hPrefix]
    exact ((hQ x (WithLp.toLp 2 u)).mp hz).1
  have hDimK:realDimensionLE (planeChartDirections Z e ω) k:=by
    rw [←hImg]
    exact actual_sa_finite_fiber_suffix_dimension ⟨Q,hQS,hQD,rfl⟩ hFin hBase hDim.2
  have hDimC:realDimensionLE (planeChartDirections Z e ω) (n-d):=by
    have hF:=actual_plane_affine_fiber_dimension e ω
    intro j hj
    rintro ⟨g,hInt⟩
    have hSub:planeChartDirections Z e ω⊆{x|coordinateProjection e x=ω}:=by
      rintro _ ⟨P,hP,J,hJ,rfl⟩
      exact actualGraphLinear_projection hJ ω
    exact hF j hj ⟨g,hInt.mono (interior_mono (Set.image_mono hSub))⟩
  by_cases h:k≤n-d
  · simpa [min_eq_left h] using hDimK
  · simpa [min_eq_right (le_of_not_ge h)] using hDimC

end
end R604
