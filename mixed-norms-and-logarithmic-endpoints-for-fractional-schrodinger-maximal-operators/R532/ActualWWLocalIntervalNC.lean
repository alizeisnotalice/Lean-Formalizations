module
public import R532.ActualWWAllRadiusGamma

@[expose] public section
namespace R532
open Set Finset Filter
open scoped Classical Topology BigOperators
noncomputable section
set_option maxHeartbeats 5500000
open R532.OS29

theorem ww_one_mesh_relative {m N b:ℕ}(hb:b ≤ N):
    delta (m*N)/delta (m*b)=delta (m*(N-b)):=by
  have he:m*b+m*(N-b)=m*N:=by rw [←Nat.mul_add];congr;omega
  rw [←he,delta_add,mul_div_cancel_left₀ _ (delta_pos _).ne']

theorem ww_actual_tail_leaf_exponent {m N:ℕ}(hm:0 < m)(g:wwBranchProfile (2^m) N){b:ℕ}(hb:b < N):
    (wwLeafProduct g (N-b):ℝ)=
      (2:ℝ)^((m:ℝ)*wwDyadicTailSlope N (wwActualOneProfile g) b*((N:ℝ)-b)):=by
  have hEq:=wwDyadicTailSlope_identity (wwActualOneProfile g) hb
  have H:=ww_actual_profile_difference hm g N b
  have h0:wwLeafExponent g (N-N)=0:=by simp [wwLeafExponent]
  rw [h0,Nat.cast_zero,sub_zero] at H
  rw [wwLeafProduct_eq_pow,Nat.cast_pow,←Real.rpow_natCast]
  norm_num only [Nat.cast_ofNat]
  congr 1
  nlinarith only [H,hEq]

/-- True full all-radius relative nonconcentration of each actual
local shade from the selected terminal chord, with exact row size. -/
theorem ww_actual_local_interval_NC {m N:ℕ}(hm:0 < m){S:Finset ℕ}
    {g:wwBranchProfile (2^m) N}(hReg:wwHasProfile (2^m) N S g)
    {b:ℕ}(hb:b < N){η:ℝ}(hη:0 ≤ η)
    (hGood:wwDyadicTailGood N (wwActualOneProfile g) η b)
    {q:ℕ}(hq:q∈wwNodeSet (2^m) S (N-b))
    (x:ℕ → ℝ)(hX:∀i∈S,wwOneCell m N i (x i)):
    let s:=wwDyadicTailSlope N (wwActualOneProfile g) b
    let P:=S.filter (fun i=> i/(2^m)^(N-b)=q)
    let Δ:=delta (m*(N-b))
    (P.card:ℝ)=Δ^(-s)∧
    ∀c r:ℝ,delta (m*N) ≤ r → r ≤ delta (m*b) → 
      ((P.filter (fun i=> |x i-c| ≤ r)).card:ℝ) ≤ 
        5*(2:ℝ)^m*Δ^(-η)*(r/delta (m*b))^s*P.card:=by
  intro s P Δ
  have hS:=wwDyadicTailSlope_bounds (ww_actual_one_profile_steps hm g) hb
  have hPcard:P.card=wwLeafProduct g (N-b):=wwProfileLeafCard hReg _ (Nat.sub_le _ _) q hq
  refine ⟨?_,?_⟩
  · rw [hPcard,ww_actual_tail_leaf_exponent hm g hb]
    dsimp[Δ,s]
    rw [delta_rpow,Nat.cast_mul,Nat.cast_sub hb.le]
    congr 1;ring
  intro c r hr hr1
  let D:=delta (m*b)
  have hD:0 < D:=delta_pos _
  have hΔ:0 < Δ:=delta_pos _
  have hr0:0 < r:=(delta_pos _).trans_le hr
  have hrL:delta (m*(N-b)) ≤ r/D:=by rw [←ww_one_mesh_relative hb.le];exact div_le_div_of_nonneg_right hr hD.le
  have hrU:r/D ≤ 1:=(div_le_iff₀ hD).2 (by simpa using hr1)
  obtain ⟨k,hk,hkr,hkR⟩:=branch_discrete_grid_scale hrL hrU
  let j:=b+k
  have hj:j ≤ N:=by dsimp[j];omega
  let R:=delta (m*j)
  have hR:0 < R:=delta_pos _
  have hjb:b ≤ j:=by dsimp[j];omega
  have hR':R=D*delta (m*k):=by dsimp[R,j,D];rw [Nat.mul_add,delta_add]
  have hrR:r ≤ R:=by rw [hR'];exact ((div_le_iff₀ hD).1 hkr).trans_eq (mul_comm _ _)
  have hRd:R ≤ (2:ℝ)^m*r:=by
    rw [hR']
    have H:=mul_le_mul_of_nonneg_left hkR hD.le
    have He:D*((2:ℝ)^m*(r/D))=(2:ℝ)^m*r:=by field_simp [hD.ne'] <;> ring
    rwa [He] at H
  let K:=Δ^(-η)*(R/D)^s*(P.card:ℝ)
  have hK:0 ≤ K:=by dsimp[K];positivity
  have hX':∀i∈P,wwOneCell m N i (x i):=fun i hi=> hX i (Finset.mem_filter.mp hi).1
  have hFib:∀a∈P.image (fun i=> i/(2^m)^(N-j)),
      ((P.filter (fun i=> i/(2^m)^(N-j)=a)).card:ℝ) ≤ K:=by
    intro a ha
    have H:a∈wwNodeSet (2^m) S (N-j):=Finset.image_subset_image (Finset.filter_subset _ _) ha
    have hF:=ww_actual_relative_leaf_count hm hReg hb hGood hjb hj H
    have he:(2:ℝ)^((m:ℝ)*(η*((N:ℝ)-b)-wwDyadicTailSlope N (wwActualOneProfile g) b*((j:ℝ)-b)))=
        Δ^(-η)*(R/D)^s:=by
      change _=Δ^(-η)*(delta (m*j)/delta (m*b))^s
      rw [ww_one_gamma_scale_ratio m j b s]
      dsimp[Δ,s]
      rw [delta_rpow,Nat.cast_mul,Nat.cast_sub hb.le,←Real.rpow_add (by norm_num : (0:ℝ) < 2)]
      congr 1;ring
    rw [he,←hPcard] at hF
    exact (by exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ (Finset.filter_subset _ _)) :
      ((P.filter (fun i=> i/(2^m)^(N-j)=a)).card:ℝ) ≤ (S.filter (fun i=> i/(2^m)^(N-j)=a)).card).trans hF
  have H:=ww_actual_one_interval_count hj P x hX' c r K hr0.le hrR hK hFib
  have hRatio:(R/D)^s ≤ (2:ℝ)^m*(r/D)^s:=by
    calc
      _ ≤ (((2:ℝ)^m*r)/D)^s:=Real.rpow_le_rpow (div_nonneg hR.le hD.le) (div_le_div_of_nonneg_right hRd hD.le) hS.1
      _=(((2:ℝ)^m)^s)*(r/D)^s:=by rw [show (2:ℝ)^m*r/D=(2:ℝ)^m*(r/D) by ring,Real.mul_rpow (by positivity) (div_nonneg hr0.le hD.le)]
      _ ≤ _:=by
        have hbase:1 ≤ (2:ℝ)^m:=one_le_pow₀ (by norm_num)
        have hp:((2:ℝ)^m)^s ≤ (2:ℝ)^m:=by simpa only [Real.rpow_one] using (Real.rpow_le_rpow_of_exponent_le hbase hS.2)
        exact mul_le_mul_of_nonneg_right hp (Real.rpow_nonneg (div_nonneg hr0.le hD.le) _)
  dsimp only [K] at H
  exact H.trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hRatio (Real.rpow_nonneg hΔ.le _)) (Nat.cast_nonneg _)) (by norm_num : (0:ℝ) ≤ 5)).trans_eq (by ring))

end
end R532
