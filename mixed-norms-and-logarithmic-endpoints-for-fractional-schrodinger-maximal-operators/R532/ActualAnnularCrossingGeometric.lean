module
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.Order.Field.GeomSum
public import Mathlib.Tactic

@[expose] public section
namespace R532
open scoped BigOperators
noncomputable section

def annularMassWeight (a b x:ℝ):ℝ := min (x^a) (x^(-b))

/-- Explicit two-sided geometric bound at the true crossing of unit mass.
The adjacent ratio here is four because the physical mass scales as h². -/
theorem annularMassWeight_split (a b x:ℝ) (ha:0<a) (hb:0<b) (hx:0<x)
    (n k:ℕ) (hk:k≤n)
    (hsmall:k<n→x/(4:ℝ)^k≤1)
    (hlarge:0<k→1≤x/(4:ℝ)^(k-1)) :
    ∑j∈Finset.range n,annularMassWeight a b (x/(4:ℝ)^j) ≤
      (1-(4:ℝ)^(-b))⁻¹+(1-(4:ℝ)^(-a))⁻¹ := by
  have hA:0<(4:ℝ)^(-a):=Real.rpow_pos_of_pos (by norm_num) _
  have hB:0<(4:ℝ)^(-b):=Real.rpow_pos_of_pos (by norm_num) _
  have hA1:(4:ℝ)^(-a)<1:=Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hB1:(4:ℝ)^(-b)<1:=Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hleft: ∀j<k,annularMassWeight a b (x/(4:ℝ)^j) ≤ ((4:ℝ)^(-b))^(k-1-j):=by
    intro j hj
    have hk0:0<k:=by omega
    have hpow:(4:ℝ)^(k-1)=(4:ℝ)^j*(4:ℝ)^(k-1-j):=by rw [←pow_add,show j+(k-1-j)=k-1 by omega]
    have hratio:(4:ℝ)^(k-1-j)≤x/(4:ℝ)^j:=by
      apply (le_div_iff₀ (by positivity)).mpr
      have H: (4:ℝ)^(k-1)≤x:=by simpa only [one_mul] using (le_div_iff₀ (by positivity)).mp (hlarge hk0)
      rw [hpow] at H
      rwa [mul_comm]
    unfold annularMassWeight
    apply (min_le_right _ _).trans
    calc
      _ ≤ ((4:ℝ)^(k-1-j))^(-b) := Real.rpow_le_rpow_of_nonpos (by positivity) hratio (by linarith)
      _ = _ := by rw [←Real.rpow_natCast_mul (by norm_num : 0≤(4:ℝ)),←Real.rpow_mul_natCast (by norm_num : 0≤(4:ℝ))]; congr 1; ring
  have hright: ∀j<n-k,annularMassWeight a b (x/(4:ℝ)^(k+j)) ≤ ((4:ℝ)^(-a))^j:=by
    intro j hj
    have H:=hsmall (by omega)
    have hratio:x/(4:ℝ)^(k+j)≤((4:ℝ)^j)⁻¹:=by
      rw [pow_add,←div_div]
      exact (div_le_div_of_nonneg_right H (by positivity)).trans_eq (by rw [one_div])
    unfold annularMassWeight
    apply (min_le_left _ _).trans
    calc
      _ ≤ (((4:ℝ)^j)⁻¹)^a:=Real.rpow_le_rpow (by positivity) hratio ha.le
      _ = _ := by
        rw [Real.inv_rpow (by positivity),←Real.rpow_neg (by positivity),
          ←Real.rpow_natCast_mul (by norm_num : 0≤(4:ℝ)),←Real.rpow_mul_natCast (by norm_num : 0≤(4:ℝ))]
        congr 1;ring
  have hsum (q:ℝ) (hq:0≤q) (hq1:q<1) (m:ℕ) :
      ∑j∈Finset.range m,q^j≤(1-q)⁻¹:=by
    have H:0<1-q:=by linarith
    have he: (∑j∈Finset.range m,q^j)*(1-q)=1-q^m:=by
      induction m with
      | zero=>simp
      | succ m ih=>rw [Finset.sum_range_succ,add_mul,ih,pow_succ];ring
    have hbnd:(∑j∈Finset.range m,q^j)≤1/(1-q):=
      (le_div_iff₀ H).mpr (by rw [he];linarith [pow_nonneg hq m])
    simpa only [one_div] using hbnd
  have hn:n=k+(n-k):=by omega
  calc
    _ = (∑j∈Finset.range k,annularMassWeight a b (x/(4:ℝ)^j))+
        ∑j∈Finset.range (n-k),annularMassWeight a b (x/(4:ℝ)^(k+j)):=by
          conv_lhs => rw [hn,Finset.sum_range_add]
    _ ≤ (∑j∈Finset.range k,((4:ℝ)^(-b))^(k-1-j))+
        ∑j∈Finset.range (n-k),((4:ℝ)^(-a))^j:=by
          exact add_le_add (Finset.sum_le_sum fun j hj=>hleft j (Finset.mem_range.mp hj))
            (Finset.sum_le_sum fun j hj=>hright j (Finset.mem_range.mp hj))
    _ ≤ _ := by
      rw [Finset.sum_range_reflect (f:=fun j=>((4:ℝ)^(-b))^j)]
      exact add_le_add (hsum _ hB.le hB1 _) (hsum _ hA.le hA1 _)

end
end R532
