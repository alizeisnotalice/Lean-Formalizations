module
public import R572.ActualEqualAffine
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R572
open Set Finset Filter Topology
open scoped BigOperators Classical

theorem monomial_walsh_expansion {n:ℕ} (S:Finset (Fin n)) (x:Cube n) :
    (2:ℝ)^S.card*monomial S x=∑ T∈S.powerset,walsh T x := by
  rw [←prod_one_add_sigma]
  unfold monomial
  have he:(2:ℝ)^S.card=∏ _i∈S,(2:ℝ):=(Finset.prod_const _).symm
  rw [he,←Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  unfold sigma;ring

theorem affine_moment_exact {n:ℕ} (b s:ℝ) (S:Finset (Fin n)) :
    moment (affine b s) S=(2:ℝ)^(n-S.card)*(b+s*(S.card:ℝ)/2) := by
  let L:=affine (n:=n) b s
  have hQ:∀ x:Cube n, (2:ℝ)^S.card*(L x*monomial S x)=∑ T∈S.powerset,L x*walsh T x := by
    intro x
    rw [mul_comm ((2:ℝ)^S.card),mul_assoc, mul_comm (monomial S x),monomial_walsh_expansion,Finset.mul_sum]
  have hMean: (2:ℝ)^S.card*cubeMean (fun x=>L x*monomial S x)=∑ T∈S.powerset,coeff L T := by
    rw [←mean_smul]
    have he:(fun x=> (2:ℝ)^S.card*(L x*monomial S x))=fun x=>∑ T∈S.powerset,L x*walsh T x := funext hQ
    rw [he,mean_sum];rfl
  have hSum:(∑ T∈S.powerset,coeff L T)=b+s*(S.card:ℝ)/2 := by
    unfold L
    simp_rw [affine_walsh,coeff_affineWalsh,Finset.sum_add_distrib]
    rw [Finset.sum_ite_eq',Finset.sum_comm]
    simp only [Finset.empty_mem_powerset,if_true]
    have h (i:Fin n): (∑ T∈S.powerset,if {i}=T then s/2 else 0)=if i∈S then s/2 else 0 := by
      rw [Finset.sum_ite_eq]
      simp
    simp_rw [h]
    rw [←Finset.sum_filter]
    simp [Finset.filter_mem_eq_inter]
    ring
  rw [hSum] at hMean
  change (2:ℝ)^S.card*(moment L S/(2:ℝ)^n)=_ at hMean
  have hCard:S.card≤n:=by simpa using Finset.card_le_univ S
  have hPow:(2:ℝ)^n=(2:ℝ)^(n-S.card)*(2:ℝ)^S.card := by rw [←pow_add];congr 1;omega
  change moment L S=_
  rw [hPow,mul_div_assoc] at hMean
  have he:(2:ℝ)^S.card*(moment L S/((2:ℝ)^(n-S.card)*(2:ℝ)^S.card))=
      moment L S/(2:ℝ)^(n-S.card) := by field_simp
  -- cancel a nonzero common power using the original equality.
  have he' : ((2:ℝ)^S.card*moment L S)/((2:ℝ)^(n-S.card)*(2:ℝ)^S.card)=moment L S/(2:ℝ)^(n-S.card) := by field_simp
  rw [he] at hMean
  exact (div_eq_iff (by positivity : (2:ℝ)^(n-S.card)≠0)).mp hMean |>.trans (by ring)

theorem affine_grid_integer {n d:ℕ} (hd:d+1≤n) (q:ℤ) :
    integerMoments d (affine (1/2:ℝ) ((q:ℝ)/(2:ℝ)^(n-d-1)):Cube n→ℝ) := by
  intro S hS
  rw [affine_moment_exact]
  let k:=S.card
  have hk:k≤d:=hS
  have h1:k+1≤n:=by omega
  refine ⟨(2:ℤ)^(n-k-1)+q*(k:ℤ)*(2:ℤ)^(d-k),?_⟩
  push_cast
  change (2:ℝ)^(n-k)*(1/2+(q:ℝ)/(2:ℝ)^(n-d-1)*(k:ℝ)/2)=_
  have hP:(2:ℝ)^(n-k)=(2:ℝ)^(n-k-1)*2 := by rw [←pow_succ];congr 1;omega
  have hP2:(2:ℝ)^(n-k-1)=(2:ℝ)^(d-k)*(2:ℝ)^(n-d-1):=by rw [←pow_add];congr 1;omega
  rw [hP,hP2]
  field_simp <;> ring

end R572
