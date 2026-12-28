module
public import R529.ActualStepBL
public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.Analysis.MeanInequalitiesPow

@[expose] public section
namespace R529
open MeasureTheory Set Filter Finset
open scoped ENNReal NNReal Topology BigOperators
noncomputable section
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

lemma tsum_rpow_le_tsum_rpow (z:ℕ→ℝ≥0∞){t:ℝ}(ht:1≤t):
    (∑'i,z i^t)≤(∑'i,z i)^t:=by
  rw [ENNReal.tsum_eq_iSup_sum]
  apply iSup_le
  intro s
  exact (ENNReal.sum_rpow_le_rpow_sum s z ht).trans
    (ENNReal.rpow_le_rpow (ENNReal.sum_le_tsum _) (by linarith))

lemma higher_weighted_Holder {m n:ℕ}(hn:0<n)(k:Fin m→ℕ)(hk:∀j,0<k j)
    (hkn:∀j,k j≤n)(p:Fin m→ℝ)(hp:∀j,0≤p j){r:ℝ}(hr:0<r)
    (hbalance:∑j,p j*(k j:ℝ)=(n:ℝ)*r)(z:ℕ→Fin m→ℝ≥0∞):
    (∑'i,∏j,z i j^(p j/r))≤∏j,(∑'i,z i j)^(p j/r):=by
  let t:=fun j:Fin m=>(n:ℝ)/(k j:ℝ)
  let θ:=fun j:Fin m=>p j*(k j:ℝ)/((n:ℝ)*r)
  have hnR:0<(n:ℝ):=by exact_mod_cast hn
  have hkR(j:Fin m):0<(k j:ℝ):=by exact_mod_cast hk j
  have ht(j:Fin m):1≤t j:=by
    apply (le_div_iff₀ (hkR j)).mpr
    simpa using (show (k j:ℝ)≤n by exact_mod_cast hkn j)
  have hθ(j:Fin m):0≤θ j:=div_nonneg (mul_nonneg (hp j) (hkR j).le) (mul_nonneg hnR.le hr.le)
  have hθsum:∑j,θ j=1:=by
    unfold θ
    rw [←Finset.sum_div,hbalance,div_self (mul_ne_zero hnR.ne' hr.ne')]
  have htθ(j:Fin m):t j*θ j=p j/r:=by
    dsimp [t,θ]
    field_simp
    rw [mul_comm ((k j:ℝ)) (p j),mul_div_cancel_right₀ _ (hkR j).ne']
  let f:=fun j:Fin m=>fun i:ℕ=>z i j^(t j)
  have H:=ENNReal.lintegral_prod_norm_pow_le (μ:=(Measure.count:Measure ℕ)) Finset.univ
    (f:=f) (fun j _=>(show Measurable (f j) from measurable_of_countable _).aemeasurable) hθsum (fun j _=>hθ j)
  simp_rw [lintegral_count] at H
  change (∑'i,∏j,(z i j^t j)^θ j)≤∏j,(∑'i,z i j^t j)^θ j at H
  simp_rw [←ENNReal.rpow_mul,htθ] at H
  apply H.trans
  apply Finset.prod_le_prod
  intro j hj
  exact (ENNReal.rpow_le_rpow (tsum_rpow_le_tsum_rpow (fun i=>z i j) (ht j)) (hθ j)).trans_eq
    (by rw [←ENNReal.rpow_mul,htθ])

lemma geometricWeight_le_one (i:ℕ):geometricWeight i≤1:=by
  rw [geometricWeight]
  apply (ENNReal.ofReal_le_ofReal (pow_le_one₀ (by norm_num) (by norm_num))).trans_eq
  norm_num

lemma geometricWeight_power_sum (k:ℕ)(hk:0<k):(∑'i,geometricWeight i^k)≤2:=by
  rw [←geometricWeight_sum]
  apply ENNReal.tsum_le_tsum
  intro i
  rw [←ENNReal.rpow_natCast]
  exact (ENNReal.rpow_le_rpow_of_exponent_ge (geometricWeight_le_one i)
    (show (1:ℝ)≤k by exact_mod_cast hk)).trans_eq (ENNReal.rpow_one _)

/-- The actual pointwise countable assembly inequality with arbitrary
finite scaling-balanced weights. No estimate about the density factors is
assumed beyond the already established per-step pointwise inequality. -/
lemma higher_countable_numeric {n m:ℕ}(hn:0<n)(k:Fin m→ℕ)(hk:∀j,0<k j)
    (hkn:∀j,k j≤n)(p:Fin m→ℝ)(hp:∀j,0≤p j){r:ℝ}(hr:0<r)
    (hbalance:∑j,p j*(k j:ℝ)=(n:ℝ)*r)
    (F B C:ℝ≥0∞)(u:ℕ→ℝ≥0∞)(L:ℕ→Fin m→ℝ≥0∞)
    (hcover:F≤∑'i,geometricWeight i^n*u i)
    (hstep:∀i,u i^r*B≤C*∏j,L i j^(p j)):
    F^r*B≤C*∏j,(∑'i,geometricWeight i^(k j)*L i j)^(p j):=by
  have hri:0≤r⁻¹:=(inv_pos.mpr hr).le
  have H(i:ℕ):u i*B^r⁻¹≤C^r⁻¹ *∏j,L i j^(p j/r):=by
    have h:=ENNReal.rpow_le_rpow (hstep i) hri
    rw [ENNReal.mul_rpow_of_nonneg _ _ hri,←ENNReal.rpow_mul,mul_inv_cancel₀ hr.ne',
       ENNReal.rpow_one,ENNReal.mul_rpow_of_nonneg _ _ hri,←ENNReal.prod_rpow_of_nonneg hri] at h
    simpa only [←ENNReal.rpow_mul,div_eq_mul_inv] using h
  let z:=fun i:ℕ=>fun j:Fin m=>geometricWeight i^(k j)*L i j
  have hz(i:ℕ):geometricWeight i^n*∏j,L i j^(p j/r)=∏j,z i j^(p j/r):=by
    dsimp [z]
    simp_rw [ENNReal.mul_rpow_of_nonneg _ _ (div_nonneg (hp _) hr.le),←ENNReal.rpow_natCast,←ENNReal.rpow_mul]
    rw [Finset.prod_mul_distrib,ennreal_prod_rpow_sum _ _ (fun j=>mul_nonneg (Nat.cast_nonneg _) (div_nonneg (hp j) hr.le))]
    congr 2
    simp_rw [←mul_div_assoc]
    rw [←Finset.sum_div]
    have he:∑j,(k j:ℝ)*p j=(n:ℝ)*r:=by simpa only [mul_comm] using hbalance
    rw [he,mul_div_cancel_right₀ _ hr.ne']
  have hsum:F*B^r⁻¹≤C^r⁻¹*∏j,(∑'i,z i j)^(p j/r):=by
    calc
      _ ≤ (∑'i,geometricWeight i^n*u i)*B^r⁻¹:=mul_le_mul' hcover le_rfl
      _ = (∑'i,geometricWeight i^n*(u i*B^r⁻¹)):=by rw [←ENNReal.tsum_mul_right];simp_rw [mul_assoc]
      _ ≤ (∑'i,geometricWeight i^n*(C^r⁻¹*∏j,L i j^(p j/r))):=
        ENNReal.tsum_le_tsum fun i=>mul_le_mul' le_rfl (H i)
      _ = C^r⁻¹*(∑'i,∏j,z i j^(p j/r)):=by
        rw [←ENNReal.tsum_mul_left]
        apply tsum_congr
        intro i
        rw [←hz,mul_left_comm]
      _ ≤ _:=mul_le_mul' le_rfl (higher_weighted_Holder hn k hk hkn p hp hr hbalance z)
  have h:=ENNReal.rpow_le_rpow hsum hr.le
  rw [ENNReal.mul_rpow_of_nonneg _ _ hr.le,←ENNReal.rpow_mul,inv_mul_cancel₀ hr.ne',
    ENNReal.rpow_one,ENNReal.mul_rpow_of_nonneg _ _ hr.le,←ENNReal.rpow_mul,inv_mul_cancel₀ hr.ne',
    ENNReal.rpow_one,←ENNReal.prod_rpow_of_nonneg hr.le] at h
  simpa only [←ENNReal.rpow_mul,div_mul_cancel₀ _ hr.ne',z] using h

end
end R529
