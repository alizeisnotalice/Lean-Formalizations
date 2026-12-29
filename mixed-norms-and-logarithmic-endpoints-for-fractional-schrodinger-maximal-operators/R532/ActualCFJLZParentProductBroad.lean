module
public import R532.ActualCFJLZParentProductTest

@[expose] public section
noncomputable section
namespace R532.CFJLZSelection
open Set Finset Filter MeasureTheory
open scoped Classical BigOperators ENNReal NNReal Topology ContDiff

theorem parentProductBroad_tests (C:ℕ→ℝ)(hC:∀j,0≤C j):
    ∃F:ℕ→ℝ,(∀j,0<F j)∧∀(K k b b':ℝ),1≤k→k≤K→k^(-b')≤K^(-b)→
      ∀(T:BetaFrequencyTree),T.H≤K→∀(P:FrequencyNode),T.validNode P→
      ∀m r,ActualBroadTest k b' C m r→ActualBroadTest K b F m r∧
      ActualBroadTest K b F (fun ξ=>m ξ*(treePartitionMultiplier T P ξ:ℂ)) r:=by
  choose E hE hEb using treePartitionMultiplier_uniform_derivatives
  obtain ⟨F,hF,hProd⟩:=cfjlzDerivativeBudget_product C E hC (fun j=>(hE j).le)
  let G:=fun j=>1+C j+F j
  refine ⟨G,fun j=>by dsimp [G];linarith [hC j,hF j],?_⟩
  intro K k b b' hk hkK hscale T hHK P hP m r hm
  have hK:1≤K:=hk.trans hkK
  let g:=fun ξ=>(treePartitionMultiplier T P ξ:ℂ)
  have hg:ContDiff ℝ ∞ g:=Complex.ofRealCLM.contDiff.comp (treePartitionMultiplier_smooth T P hP)
  have hgD:cfjlzDerivativeBudget T.H E g:=by
    refine ⟨hg,?_,?_⟩
    · intro j ξ
      unfold g
      rw [complex_cast_iterated_deriv _ (treePartitionMultiplier_smooth T P hP),Complex.norm_real,Real.norm_eq_abs]
      exact (hEb j T P hP).1 ξ
    · intro j
      unfold g
      rw [complex_cast_iterated_deriv _ (treePartitionMultiplier_smooth T P hP)]
      exact ⟨Complex.ofRealCLM.integrable_comp (hEb j T P hP).2.1,by
        simpa only [Complex.norm_real,Real.norm_eq_abs] using (hEb j T P hP).2.2⟩
  have hmD:cfjlzDerivativeBudget k C m:=⟨hm.smooth,hm.derivativeSup,hm.derivativeL1⟩
  have hmK:=cfjlzDerivativeBudget_mono (show 0≤k by linarith) hkK C hC m hmD
  have hgK:=cfjlzDerivativeBudget_mono T.H_pos.le hHK E (fun j=>(hE j).le) g hgD
  have hp:=hProd K hK m g hmK hgK
  have hR:K⁻¹≤r:=(show K⁻¹≤k⁻¹ from by simpa [one_div] using one_div_le_one_div_of_le (by linarith:0<k) hkK).trans hm.scaleLower
  have hR':r≤K^(-b):=hm.scaleUpper.trans hscale
  have hM:∀j,C j≤G j:=fun j=>by dsimp [G];linarith [hF j]
  have hP':∀j,F j≤G j:=fun j=>by dsimp [G];linarith [hC j]
  refine ⟨⟨hm.smooth,hm.support,hR,hR',?_,?_⟩,⟨hp.1,?_,hR,hR',?_,?_⟩⟩
  · intro j x
    exact (hmK.2.1 j x).trans (mul_le_mul_of_nonneg_right (hM j) (pow_nonneg (by linarith) _))
  · intro j
    exact ⟨(hmK.2.2 j).1,(hmK.2.2 j).2.trans (mul_le_mul_of_nonneg_right (hM j) (pow_nonneg (by linarith) _))⟩
  · obtain ⟨a,ha⟩:=hm.support
    exact ⟨a,fun ξ hξ=>ha (fun H=>hξ (by simp [H]))⟩
  · intro j x
    exact (hp.2.1 j x).trans (mul_le_mul_of_nonneg_right (hP' j) (pow_nonneg (by linarith) _))
  · intro j
    exact ⟨(hp.2.2 j).1,(hp.2.2 j).2.trans (mul_le_mul_of_nonneg_right (hP' j) (pow_nonneg (by linarith) _))⟩

theorem parentBroad_scale_sqrt (K H b b':ℝ)(hK:1≤K)(hH:1≤H)(hHK:H≤K)
    (hb':0<b')(hb:b≤b'/2):
    let k:=K/Real.sqrt H
    1≤k∧k≤K∧k^(-b')≤K^(-b'/2)∧k^(-b')≤K^(-b):=by
  dsimp only
  have hK0:0<K:=by linarith
  have hH0:0<H:=by linarith
  have hs:0<Real.sqrt H:=Real.sqrt_pos.mpr hH0
  have hS1:1≤Real.sqrt H:=by rw [←Real.sqrt_one];exact Real.sqrt_le_sqrt hH
  have hS2:Real.sqrt H≤Real.sqrt K:=Real.sqrt_le_sqrt hHK
  have hS3:Real.sqrt K≤K:=(Real.sqrt_le_iff).mpr ⟨hK0.le,by nlinarith [mul_le_mul_of_nonneg_right hK hK0.le]⟩
  have hk1:1≤K/Real.sqrt H:=(le_div_iff₀ hs).mpr (by simpa using hS2.trans hS3)
  have hk2:K/Real.sqrt H≤K:=div_le_self hK0.le hS1
  have hk3:Real.sqrt K≤K/Real.sqrt H:=by
    apply (le_div_iff₀ hs).mpr
    calc
      _≤Real.sqrt K*Real.sqrt K:=mul_le_mul_of_nonneg_left hS2 (Real.sqrt_nonneg _)
      _=K:=Real.mul_self_sqrt hK0.le
  have hPow:(K/Real.sqrt H)^(-b')≤K^(-b'/2):=by
    have H:=Real.rpow_le_rpow_of_nonpos (Real.sqrt_pos.mpr hK0) hk3 (show -b'≤0 by linarith)
    have he:(Real.sqrt K)^(-b')=K^(-b'/2):=by rw [Real.sqrt_eq_rpow,←Real.rpow_mul hK0.le];congr 1;ring
    exact H.trans_eq he
  exact ⟨hk1,hk2,hPow,hPow.trans (Real.rpow_le_rpow_of_exponent_le hK (by linarith))⟩

end R532.CFJLZSelection
