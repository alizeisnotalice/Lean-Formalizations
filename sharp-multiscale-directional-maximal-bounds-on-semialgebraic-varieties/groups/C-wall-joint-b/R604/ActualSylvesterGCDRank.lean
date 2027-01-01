module
public import R604.ActualSylvesterKernel

@[expose] public section
namespace R604
open Polynomial
open scoped Polynomial Matrix Classical
noncomputable section
set_option maxHeartbeats 1000000

/-- The exact rank deficit for specialized nonzero polynomials equals
the degree of their actual Euclidean gcd. -/
theorem sylvester_gcd_nullity {K : Type*} [Field K] (p q : K[X])
    (hp:p≠0) (hq:q≠0) :
    p.natDegree + q.natDegree - (sylvester p q p.natDegree q.natDegree).rank =
      (EuclideanDomain.gcd p q).natDegree := by
  let g := EuclideanDomain.gcd p q
  obtain ⟨p0,ep⟩ := EuclideanDomain.gcd_dvd_left p q
  obtain ⟨q0,eq⟩ := EuclideanDomain.gcd_dvd_right p q
  change p=g*p0 at ep
  change q=g*q0 at eq
  have hg : g≠0 := fun h=>hp (by rw [ep,h,zero_mul])
  have hp0:p0≠0 := fun h=>hp (by rw [ep,h,mul_zero])
  have hq0:q0≠0 := fun h=>hq (by rw [eq,h,mul_zero])
  have hc : IsCoprime p0 q0 := by
    have hb := EuclideanDomain.gcd_eq_gcd_ab p q
    change g = p * EuclideanDomain.gcdA p q + q * EuclideanDomain.gcdB p q at hb
    refine ⟨EuclideanDomain.gcdA p q,EuclideanDomain.gcdB p q,?_⟩
    apply mul_left_cancel₀ hg
    have h1 := congrArg (fun z : K[X] => z * EuclideanDomain.gcdA p q) ep
    have h2 := congrArg (fun z : K[X] => z * EuclideanDomain.gcdB p q) eq
    linear_combination -hb - h1 - h2
  let L := sylvesterMap p q (le_refl p.natDegree) (le_refl q.natDegree)
  let E := LinearEquiv.ofBijective (sylvesterKernelParam p q g p0 q0 ep eq hp0 hq0 hg)
    (sylvesterKernelParam_bijective p q g p0 q0 ep eq hp0 hq0 hg hc)
  have hk : Module.finrank K (LinearMap.ker L)=g.natDegree := by
    rw [← E.finrank_eq, Module.finrank_eq_card_basis (degreeLT.basis K g.natDegree),Fintype.card_fin]
  have hr : (sylvester p q p.natDegree q.natDegree).rank =
      Module.finrank K (LinearMap.range L) := by
    rw [Matrix.rank_eq_finrank_range_toLin _ (degreeLT.basis K _)
      (degreeLT.basisProd K _ _)]
    rw [← toMatrix_sylvesterMap' p q (le_refl _) (le_refl _)]
    unfold degreeLT.basisProd L
    rw [Matrix.toLin_toMatrix]
  have hd := L.finrank_range_add_finrank_ker
  rw [Module.finrank_eq_card_basis (degreeLT.basisProd K p.natDegree q.natDegree),
    Fintype.card_fin, ← hr,hk] at hd
  change p.natDegree + q.natDegree - (sylvester p q p.natDegree q.natDegree).rank = g.natDegree
  omega

/-- The nullity is available directly from the polynomial Gram coefficients.
Both polynomials may have repeated roots and either may be constant. -/
theorem gram_sylvester_gcd_degree (p q : ℝ[X]) (hp:p≠0) (hq:q≠0) :
    (let S:=sylvester p q p.natDegree q.natDegree
     (Sᵀ*S).charpoly.natTrailingDegree) = (EuclideanDomain.gcd p q).natDegree := by
  rw [gram_charpoly_trailingDegree, Fintype.card_fin]
  exact sylvester_gcd_nullity p q hp hq

end
end R604
