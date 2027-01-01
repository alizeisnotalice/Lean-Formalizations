module
public import R604.ActualGramRankProjection
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import Mathlib.RingTheory.EuclideanDomain

@[expose] public section
namespace R604
open Polynomial
open scoped Polynomial Matrix
noncomputable section

/-- Multiplying by a fixed nonzero factor maps polynomials of degree <d
into the required degree budget, without exceptions at the zero polynomial. -/
theorem bounded_poly_mul {K : Type*} [Field K] {f z : K[X]} {d m:ℕ}
    (hf : f.natDegree + d = m) (hz : z ∈ degreeLT K d) :
    f*z ∈ degreeLT K m := by
  by_cases h : z=0
  · simp [h, mem_degreeLT]
  by_cases h' : f=0
  · simp [h', mem_degreeLT]
  rw [mem_degreeLT] at hz ⊢
  rw [degree_eq_natDegree h] at hz
  rw [degree_eq_natDegree (mul_ne_zero h' h), natDegree_mul h' h]
  have hz' : z.natDegree < d := by exact_mod_cast hz
  exact_mod_cast (show f.natDegree+z.natDegree<m by omega)

/-- If a product lies below the full degree budget, then cancellation of the
nonzero factor recovers the exact free multiplier degree bound. -/
theorem bounded_poly_mul_cancel {K : Type*} [Field K] {f z : K[X]} {d m:ℕ}
    (hf : f.natDegree+d=m) (hf0:f≠0) (hz:f*z ∈ degreeLT K m) :
    z ∈ degreeLT K d := by
  by_cases h:z=0
  · simp [h, mem_degreeLT]
  rw [mem_degreeLT,degree_eq_natDegree (mul_ne_zero hf0 h),natDegree_mul hf0 h] at hz
  rw [mem_degreeLT,degree_eq_natDegree h]
  have hz' : f.natDegree+z.natDegree<m := by exact_mod_cast hz
  exact_mod_cast (show z.natDegree<d by omega)

/-- The exact kernel parametrization by a multiplier of degree below the
common-factor degree. The coprime cofactors are actual inputs, not rank
or dimension assumptions. -/
def sylvesterKernelParam {K : Type*} [Field K]
    (p q g p0 q0 : K[X]) (hp:p=g*p0) (hq:q=g*q0)
    (hp0:p0≠0) (hq0:q0≠0) (hg:g≠0) :
    degreeLT K g.natDegree →ₗ[K]
      LinearMap.ker (sylvesterMap p q (le_refl p.natDegree) (le_refl q.natDegree)) := by
  have hdp : p0.natDegree+g.natDegree=p.natDegree := by
    rw [hp,natDegree_mul hg hp0,add_comm]
  have hdq : q0.natDegree+g.natDegree=q.natDegree := by
    rw [hq,natDegree_mul hg hq0,add_comm]
  refine {
    toFun := fun z => ⟨(⟨p0*z, bounded_poly_mul hdp z.property⟩,
      ⟨-(q0*z), (degreeLT K q.natDegree).neg_mem (bounded_poly_mul hdq z.property)⟩), ?_⟩
    map_add' := ?_
    map_smul' := ?_ }
  · rw [LinearMap.mem_ker]
    apply Subtype.ext
    change p * (-(q0*(z:K[X]))) + q * (p0*(z:K[X])) = 0
    rw [hp,hq]
    ring
  · intro x y
    apply Subtype.ext
    apply Prod.ext <;> apply Subtype.ext
    · simp [mul_add]
    · change -(q0*((x:K[X])+(y:K[X]))) = -(q0*(x:K[X])) + -(q0*(y:K[X]))
      ring
  · intro c x
    apply Subtype.ext
    apply Prod.ext <;> apply Subtype.ext <;> simp [smul_mul_assoc, mul_smul_comm]

theorem sylvesterKernelParam_bijective {K : Type*} [Field K]
    (p q g p0 q0 : K[X]) (hp:p=g*p0) (hq:q=g*q0)
    (hp0:p0≠0) (hq0:q0≠0) (hg:g≠0) (hcop:IsCoprime p0 q0) :
    Function.Bijective (sylvesterKernelParam p q g p0 q0 hp hq hp0 hq0 hg) := by
  constructor
  · intro a b hab
    have h := congrArg (fun v => ((v.1.1 : degreeLT K p.natDegree):K[X])) hab
    apply Subtype.ext
    exact mul_left_cancel₀ hp0 h
  · intro v
    let a : K[X] := v.1.1
    let b : K[X] := v.1.2
    have h : p*b + q*a = 0 := by
      have hv := v.property
      rw [LinearMap.mem_ker] at hv
      exact congrArg Subtype.val hv
    rw [hp,hq] at h
    have he : p0*b + q0*a=0 := by
      have hh : g*(p0*b+q0*a)=0 := by
        linear_combination h
      exact (mul_eq_zero.mp hh).resolve_left hg
    have hd : p0 ∣ q0*a := by
      refine ⟨-b, ?_⟩
      linear_combination he
    obtain ⟨z,hz⟩ := hcop.dvd_of_dvd_mul_left hd
    have hb : b=-(q0*z) := by
      rw [hz] at he
      apply mul_left_cancel₀ hp0
      linear_combination he
    have hdp : p0.natDegree+g.natDegree=p.natDegree := by
      rw [hp,natDegree_mul hg hp0,add_comm]
    have ha : p0*z ∈ degreeLT K p.natDegree := by
      rw [←hz]
      exact v.1.1.property
    refine ⟨⟨z,bounded_poly_mul_cancel hdp hp0 ha⟩, ?_⟩
    apply Subtype.ext
    apply Prod.ext <;> apply Subtype.ext
    · exact hz.symm
    · exact hb.symm

end
end R604
