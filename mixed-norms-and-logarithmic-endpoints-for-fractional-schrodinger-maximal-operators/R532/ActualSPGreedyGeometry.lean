module
public import R532.ActualSPEffectiveGeometry
@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset Metric
open scoped Classical ENNReal NNReal Topology BigOperators Pointwise
noncomputable section
set_option maxHeartbeats 5000000

theorem spGreedyLayers_actual {T N K B J:ℕ}{b e:ℕ→ℕ}{δ v τ:ℝ}
    (hN:3≤ N)(hK:K≤ T)(hB:100≤ B)(hJ:0<J)
    (hBigK:1000*J*B+6*J+3≤ K)(hBigT:200*J*B≤ T)
    (hv:0<v)(hτ:(J:ℝ)⁻¹≤ τ)(hScale:δ≤ v/(2:ℝ)^(T*N/2)):
    ∀L∈(spGreedyPhysicalList N K B b e (spGoodLevels N K e).card).map (SPPhysicalBlock.layer T b e),
      spAmpLayerGoodEffective δ v τ L:=by
  let t:=(spGoodLevels N K e).card
  let w:=spGoodWeight N K b e
  let Qs:=spGreedyPhysicalList N K B b e t
  have hSpec:=spGreedyPhysicalList_spec N K B b e hB t
  change _∧_∧_∧_∧(∀Q∈Qs,∃j < t,Q=spGreedyPhysicalBlock N K B b e j∧0<spGreedyLen w B t j) at hSpec
  intro L hL
  obtain ⟨Q,hQ,hQL⟩:=List.mem_map.mp hL
  subst L
  obtain ⟨i,hi,he,hr⟩:=hSpec.2.2.2.2 Q hQ
  let r:=spGreedyLen w B t i
  let q:=spDiscard r
  change 0<r at hr
  let s:=K+T*q
  have hS:=spGreedyPhysicalBlock_spec N K B b e i hB hr
  rw [←he] at hS
  have hM:Q.m=B*r/2:=by rw [he];rfl
  have hsPhysical:s≤ e Q.middle+T*(Q.middle-Q.lower):=hS.2.2.2.2.2.2 T
  have hkj:Q.lower≤ Q.middle:=hS.1
  have ht:t≤ N:=(Finset.card_le_card (Finset.filter_subset _ _)).trans_eq (Finset.card_range N)
  have hrT:r≤t:=by have H:=spGreedyStep_le w B t (spGreedyPos w B t i);exact H.trans (Nat.sub_le _ _)
  have hq:100*q≤ N:=(spDiscard_small r).trans (hrT.trans ht)
  have hTwo:2*q+2≤ N:=by omega
  have hsP:s≤ T*N/2:=by
    apply (Nat.le_div_iff_mul_le (by norm_num : 0<2)).2
    change (K+T*q)*2≤T*N
    exact (show (K+T*q)*2≤T*(2*q+2) by nlinarith only [hK]).trans (Nat.mul_le_mul_left T hTwo)
  have hEx:(2*Q.m+6)*J+3≤ s:=by
    have H:2*Q.m≤ B*r:=by rw [hM];omega
    have hM1:=Nat.mul_le_mul_right J H
    by_cases hR:r≤1000
    · have hM2:=Nat.mul_le_mul_left (J*B) hR
      dsimp[s]
      rw [Nat.add_mul] at *
      nlinarith only [hM1,hM2,hBigK]
    · have hR':1000<r:=by omega
      have hQ:=spDiscard_large hR'
      have HH:=Nat.mul_le_mul_left (J*B) hQ
      have HH2:=Nat.mul_le_mul_right q hBigT
      dsimp[s]
      rw [Nat.add_mul]
      nlinarith only [hM1,HH,HH2,hBigK]
  apply spEffectiveLayer_from_porosity _ hv hJ hτ hScale hsP hEx
  · change 1≤ (2^T:ℝ)^Q.lower
    exact one_le_pow₀ (show (1:ℝ)≤2^T from one_le_pow₀ (by norm_num))
  · change (2^T:ℝ)^Q.lower*(2:ℝ)^s≤ (2:ℝ)^(e Q.middle)*(2^T:ℝ)^Q.middle
    rw [←pow_mul,←pow_mul,←pow_add,←pow_add]
    apply pow_le_pow_right₀ (by norm_num)
    have hEq:T*Q.lower+T*(Q.middle-Q.lower)=T*Q.middle:=by rw [←Nat.mul_add,Nat.add_sub_of_le hkj]
    omega

end
end R532
