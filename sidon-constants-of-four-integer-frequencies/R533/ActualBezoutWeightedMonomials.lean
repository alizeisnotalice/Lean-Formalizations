module
public import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
public import Mathlib.FieldTheory.RatFunc.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.Tactic

@[expose] public section
namespace R533.Actual
open MvPolynomial Finsupp Finset Matrix
open scoped BigOperators
noncomputable section

def bezoutWeightCap {ι:Type*}[Fintype ι](w d:ι→ℕ):ℕ:=∑i,w i*(d i-1)

theorem bezout_weight_component {ι:Type*}[Fintype ι](w:ι→ℕ)(a:ι→₀ℕ)(i:ι):
    w i*a i≤Finsupp.weight w a:=by
  rw[Finsupp.weight_eq_sum]
  exact (show w i*a i≤∑j,a j*w j by
    rw[mul_comm]
    exact Finset.single_le_sum (f:=fun j=>a j*w j) (fun _ _=>Nat.zero_le _) (mem_univ i))

theorem bezout_big_weight_has_divisor {ι:Type*}[Fintype ι](w d:ι→ℕ)
    (a:ι→₀ℕ)(ha:bezoutWeightCap w d<Finsupp.weight w a):
    ∃i,d i≤a i:=by
  by_contra! H
  apply (not_le_of_gt ha)
  rw[Finsupp.weight_eq_sum]
  unfold bezoutWeightCap
  simp only [nsmul_eq_mul]
  exact Finset.sum_le_sum fun i _=>by change a i*w i≤_; rw[mul_comm (a i)];exact Nat.mul_le_mul_left _ (by have h:=H i;omega)

theorem bezout_monomial_count {ι:Type*}[Fintype ι][DecidableEq ι](w:ι→ℕ)(hw:∀i,0<w i)(N:ℕ):
    {a:ι→₀ℕ|Finsupp.weight w a≤N}.ncard≤∏i,(N/w i+1):=by
  let S:={a:ι→₀ℕ|Finsupp.weight w a≤N}
  let hs:=Finsupp.finite_of_nat_weight_le w (fun i=>(hw i).ne') N
  haveI:Fintype S:=hs.fintype
  let E:S→((i:ι)→Fin (N/w i+1)):=fun a i=>⟨a.1 i,by
    have H:w i*a.1 i≤N:=(bezout_weight_component w a.1 i).trans a.2
    have hh:a.1 i≤N/w i:=(Nat.le_div_iff_mul_le (hw i)).2 (by rwa[mul_comm])
    omega⟩
  have hinj:Function.Injective E:=by
    intro a b hab
    apply Subtype.ext
    ext i
    exact congrArg Fin.val (congrFun hab i)
  change S.ncard≤_
  rw[Set.ncard_eq_toFinset_card' S,←Fintype.card_coe]
  simpa [Fintype.card_pi] using Fintype.card_le_of_injective E hinj

/-- The generic matrix of the weighted homogeneous relations has nonzero
determinant. Its determinant is the monic characteristic polynomial of
the negative constant matrix, evaluated in the rational function field. -/
theorem bezout_generic_matrix_det {K ι:Type*}[Field K][Fintype ι][DecidableEq ι]
    (A:Matrix ι ι K):
    (A.map (algebraMap K (RatFunc K))+Matrix.scalar ι
      (algebraMap (Polynomial K) (RatFunc K) Polynomial.X)).det≠0:=by
  let F:=RatFunc K
  let t:=algebraMap (Polynomial K) F Polynomial.X
  have hC:(-A).charpoly≠0:=(-A).charpoly_monic.ne_zero
  have hmap:algebraMap (Polynomial K) F (-A).charpoly≠0:=by intro hh;apply hC;exact RatFunc.algebraMap_injective K (hh.trans (map_zero _).symm)
  have hEq:algebraMap (Polynomial K) F (-A).charpoly=
    (A.map (algebraMap K F)+Matrix.scalar ι t).det:=by
    rw[Matrix.charpoly,RingHom.map_det]
    congr 1
    ext i j
    simp [Matrix.charmatrix,Matrix.scalar_apply,Matrix.sub_apply,Matrix.map_apply,Matrix.add_apply,Matrix.neg_apply,
      t,←IsScalarTower.algebraMap_apply K (Polynomial K) F]
    have hconst(a:K):algebraMap (Polynomial K) F (Polynomial.C a)=algebraMap K F a:=by
      change algebraMap (Polynomial K) F (algebraMap K (Polynomial K) a)=_
      exact (IsScalarTower.algebraMap_apply K (Polynomial K) F a).symm
    by_cases h:i=j <;> simp[h,add_comm,hconst]
  rw[←hEq]
  exact hmap

end
end R533.Actual
