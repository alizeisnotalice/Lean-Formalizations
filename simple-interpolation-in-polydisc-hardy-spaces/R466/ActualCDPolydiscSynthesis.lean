module

public import R466.ActualCDPolydiscAtoms
public import R466.ActualCDWeightedInterpolation

@[expose] public section

/-! Actual finite bidisc synthesis H^p bounds from the true Gram row
condition. The only hypotheses here are actual numerical rows of the
normalized Szegő Gram matrix, later established for the quilt. -/
namespace R466.CD
noncomputable section
open Classical MeasureTheory Complex
open scoped BigOperators ENNReal ComplexConjugate
local instance : Fact (0<(1:ℝ)) := ⟨zero_lt_one⟩
local instance : IsProbabilityMeasure cdHaar := by unfold cdHaar; infer_instance
variable {ι:Type*} [Fintype ι]

def radialSynth (k:ℕ) (r:ℝ) (z:ι→CDPoint) :
    (ι→ℂ)→ₗ[ℂ](CDTorus→ℂ) where
  toFun c := fun ξ=>∑i,c i*radialCDAtom k r (z i) ξ
  map_add' c b := by funext ξ; simp [add_mul,Finset.sum_add_distrib]
  map_smul' a c := by funext ξ; simp [mul_assoc,Finset.mul_sum]

lemma radialSynth_cont (k:ℕ) {r:ℝ} (hr:0≤r) (hr1:r≤1)
    {z:ι→CDPoint} (hz:∀ i,cdDisk (z i)) (c:ι→ℂ) :
    Continuous (radialSynth k r z c) :=
  continuous_finsetSum _ fun i _=>continuous_const.mul (radialCDAtom_cont k hr hr1 (hz i))

lemma radialSynth_L1 (k:ℕ) (hk:1≤k) {r:ℝ} (hr:0≤r) (hr1:r≤1)
    {z:ι→CDPoint} (hz:∀ i,cdDisk (z i)) (c:ι→ℂ) :
    (∫ξ,‖radialSynth k r z c ξ‖ ∂cdHaar)≤2^(2*(k-1))*∑i,cdWeight (z i)*‖c i‖ := by
  have hC := radialSynth_cont k hr hr1 hz c
  have hint : Integrable (fun ξ=>‖radialSynth k r z c ξ‖) cdHaar :=
    hC.norm.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hi : ∀i:ι,Integrable (fun ξ=>‖c i‖*‖radialCDAtom k r (z i) ξ‖) cdHaar :=
    fun i=>((radialCDAtom_cont k hr hr1 (hz i)).norm.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).const_mul _
  calc
    _ ≤ ∫ξ,∑i,‖c i‖*‖radialCDAtom k r (z i) ξ‖ ∂cdHaar := by
      apply integral_mono hint (integrable_finsetSum _ fun i _=>hi i)
      intro ξ
      change ‖∑i,c i*radialCDAtom k r (z i) ξ‖≤_
      simpa [norm_mul] using norm_sum_le Finset.univ (fun i=>c i*radialCDAtom k r (z i) ξ)
    _ = ∑i,‖c i‖*(∫ξ,‖radialCDAtom k r (z i) ξ‖ ∂cdHaar) := by
      rw [integral_finsetSum _ (fun i _=>hi i)]; simp_rw [integral_const_mul]
    _ ≤ ∑i,‖c i‖*(2^(2*(k-1))*cdWeight (z i)) := by
      exact Finset.sum_le_sum fun i _=>mul_le_mul_of_nonneg_left
        (radialCDAtom_L1_bound k hk hr hr1 (hz i)) (norm_nonneg _)
    _ = _ := by rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i hi; ring

lemma gram_pair_bound_usable (k:ℕ) (hk:1≤k) {r:ℝ} (hr:0≤r) (hr1:r≤1)
    {z w:CDPoint} (hz:cdDisk z) (hw:cdDisk w) :
    ‖∫ξ,radialCDAtom k r z ξ*conj (radialCDAtom k r w ξ) ∂cdHaar‖ ≤
      radialPairConstant k * Real.sqrt (cdWeight z*cdWeight w)*cdGramSq z w := by
  have hW := mul_pos (cdWeight_pos hz) (cdWeight_pos hw)
  have hd := cdDenom_pos hz hw
  have hS := Real.sqrt_pos.2 hW
  have hSsq := Real.sq_sqrt hW.le
  let g:=Real.sqrt (cdWeight z*cdWeight w)/cdDenom z w
  have hg0:0<g:=by unfold g; positivity
  have hgsq : g^2=cdGramSq z w := by
    unfold g cdGramSq; rw [div_pow,hSsq]
  have hg1 : g≤1 := by have h:=cdGramSq_le_one hz hw; rw [←hgsq] at h; nlinarith
  have he : (cdWeight z*cdWeight w)^(k+1)/(cdDenom z w)^(2*k+1)=
      Real.sqrt (cdWeight z*cdWeight w)*g^(2*k+1) := by
    unfold g
    rw [div_pow]
    have he' : (Real.sqrt (cdWeight z*cdWeight w))^(2*k+1+1)=(cdWeight z*cdWeight w)^(k+1) := by
      rw [show 2*k+1+1=2*(k+1) by omega,pow_mul,hSsq]
    rw [←he',pow_succ]
    ring
  apply (radialCDAtom_pair_bound k hr hr1 hz hw).trans
  rw [mul_div_assoc,he,←hgsq]
  have hPow : g^(2*k+1)≤g^2 := by
    by_cases h:g=1
    · simp [h]
    · exact (pow_le_pow_iff_right_of_lt_one₀ hg0 (lt_of_le_of_ne hg1 h)).mpr (by omega)
  have hC:0≤radialPairConstant k*Real.sqrt (cdWeight z*cdWeight w):=by unfold radialPairConstant; positivity
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hPow hC

lemma gram_energy_finite (G:ι→ι→ℝ) (a:ι→ℝ) (Δ:ℝ)
    (hG:∀i j,0≤G i j) (ha:∀i,0≤a i)
    (hRow:∀i,∑j,G i j≤Δ) (hCol:∀j,∑i,G i j≤Δ) :
    (∑i,∑j,a i*a j*G i j)≤Δ*∑i,(a i)^2 := by
  calc
    _ ≤ ∑i,∑j,(((a i)^2+(a j)^2)/2)*G i j := by
      exact Finset.sum_le_sum fun i _=>Finset.sum_le_sum fun j _=>
        mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (a i-a j)]) (hG i j)
    _ = ((∑i,(a i)^2*∑j,G i j)+(∑j,(a j)^2*∑i,G i j))/2 := by
      simp_rw [div_eq_mul_inv,add_mul,Finset.sum_add_distrib,Finset.sum_mul,Finset.mul_sum]
      rw [Finset.sum_comm (f:=fun i j=>a j^2*2⁻¹*G i j)]
      simp_rw [Finset.sum_mul]
      ring
    _ ≤ _ := by
      have h1 : (∑i,(a i)^2*∑j,G i j)≤∑i,(a i)^2*Δ :=
        Finset.sum_le_sum fun i _=>mul_le_mul_of_nonneg_left (hRow i) (sq_nonneg _)
      have h2 : (∑j,(a j)^2*∑i,G i j)≤∑j,(a j)^2*Δ :=
        Finset.sum_le_sum fun j _=>mul_le_mul_of_nonneg_left (hCol j) (sq_nonneg _)
      rw [←Finset.sum_mul] at h1 h2
      nlinarith

theorem radialSynth_L2 (k:ℕ) (hk:1≤k) {r:ℝ} (hr:0≤r) (hr1:r≤1)
    {z:ι→CDPoint} (hz:∀ i,cdDisk (z i)) (c:ι→ℂ) (Δ:ℝ)
    (hGram:∀i,∑j,cdGramSq (z i) (z j)≤Δ) :
    (∫ξ,‖radialSynth k r z c ξ‖^2 ∂cdHaar) ≤
      (radialPairConstant k*Δ)*∑i,cdWeight (z i)*‖c i‖^2 := by
  let A (i j:ι) := ∫ξ,radialCDAtom k r (z i) ξ*conj (radialCDAtom k r (z j) ξ) ∂cdHaar
  have hInt : ∀i j,Integrable (fun ξ=>c i*conj (c j)*
    (radialCDAtom k r (z i) ξ*conj (radialCDAtom k r (z j) ξ))) cdHaar := by
    intro i j
    exact (continuous_const.mul ((radialCDAtom_cont k hr hr1 (hz i)).mul
      (continuous_conj.comp (radialCDAtom_cont k hr hr1 (hz j))))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  have hE : (∫ξ,‖radialSynth k r z c ξ‖^2 ∂cdHaar) =
      (∑i,∑j,c i*conj (c j)*A i j).re := by
    have hEq : (fun ξ=>radialSynth k r z c ξ*conj (radialSynth k r z c ξ)) =
        fun ξ=>∑i,∑j,c i*conj (c j)*
          (radialCDAtom k r (z i) ξ*conj (radialCDAtom k r (z j) ξ)) := by
      funext ξ
      change (∑i,c i*radialCDAtom k r (z i) ξ)*conj (∑j,c j*radialCDAtom k r (z j) ξ)=_
      rw [map_sum,Finset.sum_mul]
      simp_rw [Finset.mul_sum,map_mul]
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j hj
      ring
    have hI : Integrable (fun ξ=>radialSynth k r z c ξ*conj (radialSynth k r z c ξ)) cdHaar := by
      rw [hEq]; exact integrable_finsetSum _ fun i _=>integrable_finsetSum _ fun j _=>hInt i j
    calc
      _ = (∫ξ,radialSynth k r z c ξ*conj (radialSynth k r z c ξ) ∂cdHaar).re := by
        have hh : (∫ξ,(radialSynth k r z c ξ*conj (radialSynth k r z c ξ)).re ∂cdHaar)=
            (∫ξ,radialSynth k r z c ξ*conj (radialSynth k r z c ξ) ∂cdHaar).re := integral_re hI
        rw [←hh]
        simp [Complex.mul_conj,Complex.normSq_eq_norm_sq,←Complex.ofReal_pow]
      _ = _ := by rw [hEq,integral_finsetSum _ (fun i _=>integrable_finsetSum _ fun j _=>hInt i j)];
                  simp_rw [integral_finsetSum _ (fun j _=>hInt _ j),integral_const_mul,A]
  rw [hE]
  let a (i:ι) := Real.sqrt (cdWeight (z i))*‖c i‖
  have hAn : ∀i,0≤a i:=fun i=>by unfold a; positivity
  calc
    _ ≤ ‖∑i,∑j,c i*conj (c j)*A i j‖ := Complex.re_le_norm _
    _ ≤ ∑i,∑j,‖c i‖*‖c j‖*‖A i j‖ := by
      apply (norm_sum_le _ _).trans
      exact Finset.sum_le_sum fun i _=>by simpa [norm_mul] using norm_sum_le Finset.univ (fun j=>c i*conj (c j)*A i j)
    _ ≤ ∑i,∑j,radialPairConstant k*(a i*a j*cdGramSq (z i) (z j)) := by
      apply Finset.sum_le_sum; intro i hi
      apply Finset.sum_le_sum; intro j hj
      have h:‖c i‖*‖c j‖*‖A i j‖ ≤ ‖c i‖*‖c j‖*
          (radialPairConstant k * Real.sqrt (cdWeight (z i)*cdWeight (z j))*cdGramSq (z i) (z j)) :=
        mul_le_mul_of_nonneg_left (gram_pair_bound_usable k hk hr hr1 (hz i) (hz j))
          (mul_nonneg (norm_nonneg (c i)) (norm_nonneg (c j)))
      change ‖c i‖*‖c j‖*‖A i j‖ ≤ _
      apply h.trans_eq
      unfold a
      rw [Real.sqrt_mul (cdWeight_pos (hz i)).le]
      ring
    _ = radialPairConstant k*(∑i,∑j,a i*a j*cdGramSq (z i) (z j)) := by simp_rw [←Finset.mul_sum]
    _ ≤ radialPairConstant k*(Δ*∑i,(a i)^2) := mul_le_mul_of_nonneg_left
      (gram_energy_finite (fun i j=>cdGramSq (z i) (z j)) a Δ
        (fun i j=>cdGramSq_nonneg (hz i) (hz j)) hAn hGram
        (fun j=>by simpa only [cdGramSq_symm] using hGram j))
      (by unfold radialPairConstant; positivity)
    _ = _ := by
      unfold a
      simp_rw [mul_pow,Real.sq_sqrt (cdWeight_pos (hz _)).le]
      ring

theorem actual_radialSynth_intermediate (k:ℕ) (hk:1≤k) {r:ℝ} (hr:0≤r) (hr1:r≤1)
    {z:ι→CDPoint} (hz:∀ i,cdDisk (z i)) (Δ:ℝ) (hΔ:0≤Δ)
    (hGram:∀i,∑j,cdGramSq (z i) (z j)≤Δ) {p:ℝ} (hp:1<p) (hp2:p<2) (c:ι→ℂ) :
    (∫⁻ξ,ENNReal.ofReal (‖radialSynth k r z c ξ‖^p) ∂cdHaar) ≤
      ENNReal.ofReal (2^p*p*(2^(2*(k-1))/(p-1)+(radialPairConstant k*Δ)/(2-p))*
        ∑i,cdWeight (z i)*‖c i‖^p) := by
  apply finite_weighted_interpolation cdHaar (radialSynth k r z) (fun i=>cdWeight (z i))
    (2^(2*(k-1))) (radialPairConstant k*Δ) (by positivity) (by unfold radialPairConstant; positivity)
    (fun i=>(cdWeight_pos (hz i)).le)
  · intro c
    exact (radialSynth_cont k hr hr1 hz c).norm.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  · intro c
    exact ((radialSynth_cont k hr hr1 hz c).norm.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  · exact radialSynth_L1 k hk hr hr1 hz
  · exact fun c=>radialSynth_L2 k hk hr hr1 hz c Δ hGram
  · exact hp
  · exact hp2

end
end R466.CD
