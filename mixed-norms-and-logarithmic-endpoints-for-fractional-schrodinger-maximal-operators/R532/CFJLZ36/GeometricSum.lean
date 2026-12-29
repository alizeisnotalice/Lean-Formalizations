module
public import R532.CFJLZ36.WeightedLayer

@[expose] public section
namespace R532.CFJLZ36
open MeasureTheory Set Filter
open scoped Classical ENNReal Topology
noncomputable section
set_option maxHeartbeats 3000000

theorem finite_geometric_sum {r:ℝ}(hr:0≤r)(hr1:r<1)(I:Finset ℕ):
    (∑j∈I,r^j)≤1/(1-r):=by
  rw [one_div,←tsum_geometric_of_lt_one hr hr1]
  exact (summable_geometric_of_lt_one hr hr1).sum_le_tsum I (fun j _=>pow_nonneg hr _)

theorem increasing_geometric_tail {u:ℕ→ℝ}(hu:∀j,0≤u j){r D:ℝ}(hr:0<r)(hr1:r<1)
    (hD:0≤D)(hStep:∀i j,i≤j→u i≤r^(j-i)*u j)(I:Finset ℕ)
    (hSmall:∀i∈I,u i≤D):
    (∑i∈I,u i)≤D/(1-r):=by
  by_cases hn:I.Nonempty
  · let k:=I.max' hn
    have hk:k∈I:=I.max'_mem hn
    have hle (i:ℕ)(hi:i∈I):i≤k:=Finset.le_max' I i hi
    let J:=I.image (fun i=>k-i)
    have he:(∑i∈I,r^(k-i))=∑j∈J,r^j:=by
      rw [Finset.sum_image]
      intro i hi j hj hh
      have H:=hle i hi
      have H':=hle j hj
      change k-i=k-j at hh
      omega
    calc
      _≤∑i∈I,r^(k-i)*D:=Finset.sum_le_sum (fun i hi=>(hStep i k (hle i hi)).trans (mul_le_mul_of_nonneg_left (hSmall k hk) (pow_nonneg hr.le _)))
      _=(∑i∈I,r^(k-i))*D:=by rw [Finset.sum_mul]
      _≤(1/(1-r))*D:=by rw [he];exact mul_le_mul_of_nonneg_right (finite_geometric_sum hr.le hr1 J) hD
      _=D/(1-r):=by ring
  · have he:I=∅:=Finset.not_nonempty_iff_eq_empty.mp hn
    simp [he,div_nonneg hD (sub_nonneg.mpr hr1.le)]

theorem decreasing_geometric_tail {u:ℕ→ℝ}(hu:∀j,0≤u j){r D:ℝ}(hr:0<r)(hr1:r<1)
    (hD:0≤D)(I:Finset ℕ)(hStep:∀i j,i∈I→j∈I→i≤j→u j≤r^(j-i)*u i)
    (hSmall:∀i∈I,u i≤D):
    (∑i∈I,u i)≤D/(1-r):=by
  by_cases hn:I.Nonempty
  · let k:=I.min' hn
    have hk:k∈I:=I.min'_mem hn
    have hle (i:ℕ)(hi:i∈I):k ≤ i:=Finset.min'_le I i hi
    let J:=I.image (fun i=>i-k)
    have he:(∑i∈I,r^(i-k))=∑j∈J,r^j:=by
      rw [Finset.sum_image]
      intro i hi j hj hh
      have H:=hle i hi
      have H':=hle j hj
      change i-k=j-k at hh
      omega
    calc
      _≤∑i∈I,r^(i-k)*D:=Finset.sum_le_sum (fun i hi=>(hStep k i hk hi (hle i hi)).trans (mul_le_mul_of_nonneg_left (hSmall k hk) (pow_nonneg hr.le _)))
      _=(∑i∈I,r^(i-k))*D:=by rw [Finset.sum_mul]
      _≤(1/(1-r))*D:=by rw [he];exact mul_le_mul_of_nonneg_right (finite_geometric_sum hr.le hr1 J) hD
      _=D/(1-r):=by ring
  · have he:I=∅:=Finset.not_nonempty_iff_eq_empty.mp hn
    simp [he,div_nonneg hD (sub_nonneg.mpr hr1.le)]

end
end R532.CFJLZ36
