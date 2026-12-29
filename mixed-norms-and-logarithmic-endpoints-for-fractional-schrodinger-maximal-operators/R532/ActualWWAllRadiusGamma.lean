module
public import R532.ActualWWPhysicalInterval

@[expose] public section
namespace R532
open Set Finset Filter
open scoped Classical Topology BigOperators
noncomputable section
set_option maxHeartbeats 5000000

open R532.OS29

theorem ww_one_ancestor_image {m N a j:ℕ}(hja:j ≤ a)(ha:a ≤ N)(S:Finset ℕ):
    (wwNodeSet (2^m) S (N-a)).image (fun i=> i/(2^m)^(a-j))=wwNodeSet (2^m) S (N-j):=by
  unfold wwNodeSet
  rw [Finset.image_image]
  apply Finset.image_congr
  intro i hi
  rw [Function.comp_apply,Nat.div_div_eq_div_mul,←pow_add,show N-a+(a-j)=N-j by omega]

theorem ww_one_gamma_scale_ratio (m a j:ℕ)(t:ℝ):
    (delta (m*a)/delta (m*j))^t=(2:ℝ)^(-(m:ℝ)*t*((a:ℝ)-j)):=by
  rw [Real.div_rpow (delta_pos _).le (delta_pos _).le,delta_rpow,delta_rpow,
    ←Real.rpow_sub (by norm_num : (0:ℝ) < 2)]
  congr 1
  push_cast
  ring

/-- Exact all-radius physical interval gamma upper estimate of a
coarsened one-dimensional shade. The loss 5*2^m comes only from
physical grid covering and fixed block width; no geometric premise. -/
theorem ww_actual_one_gamma_all_radii {m N a:ℕ}(hm:0 < m)(ha:a ≤ N)
    {S:Finset ℕ}{g:wwBranchProfile (2^m) N}(hReg:wwHasProfile (2^m) N S g)
    {t:ℝ}(ht:0 ≤ t)(ht1:t ≤ 1)
    (x:ℕ → ℝ)(hX:∀i∈wwNodeSet (2^m) S (N-a),wwOneCell m a i (x i))
    (c r:ℝ)(hr:delta (m*a) ≤ r)(hr1:r ≤ 1):
    (( (wwNodeSet (2^m) S (N-a)).filter (fun i=> |x i-c| ≤ r)).card:ℝ) ≤ 
      5*(2:ℝ)^m*wwDyadicGamma g t a*(r/delta (m*a))^t:=by
  obtain ⟨j,hj,hR,hRd⟩:=branch_discrete_grid_scale hr hr1
  let U:=wwNodeSet (2^m) S (N-a)
  let K:=wwDyadicGamma g t a
  let D:=delta (m*a)
  let R:=delta (m*j)
  have hK:0 ≤ K:=zero_le_one.trans (wwDyadicGamma_one g t a)
  have hD:0 < D:=delta_pos _
  have hRP:0 < R:=delta_pos _
  have hrp:0 < r:=hD.trans_le hr
  have hFiber:∀q∈U.image (fun i=> i/(2^m)^(a-j)),
      ((U.filter (fun i=> i/(2^m)^(a-j)=q)).card:ℝ) ≤ K*(R/D)^t:=by
    intro q hq
    have hq':q∈wwNodeSet (2^m) S (N-j):=by rw [←ww_one_ancestor_image hj ha];exact hq
    have H:=wwGammaTerm_le g t hj
    rw [ww_actual_gamma_term_count hm hReg hj ha hq' t,←ww_one_gamma_scale_ratio] at H
    change (D/R)^t*((U.filter (fun i=> i/(2^m)^(a-j)=q)).card:ℝ) ≤ K at H
    apply le_of_mul_le_mul_left _ (Real.rpow_pos_of_pos (div_pos hD hRP) t)
    change (D/R)^t*((U.filter (fun i=>i/(2^m)^(a-j)=q)).card:ℝ) ≤ (D/R)^t*(K*(R/D)^t)
    calc
      _ ≤ K:=H
      _= (D/R)^t*(K*(R/D)^t):=by
        rw [←mul_assoc,mul_comm ((D/R)^t) K,mul_assoc,←Real.mul_rpow (div_nonneg hD.le hRP.le) (div_nonneg hRP.le hD.le)]
        have he:D/R*(R/D)=1:=by field_simp [hD.ne',hRP.ne']
        rw [he,Real.one_rpow,mul_one]
  have H:=ww_actual_one_interval_count hj U x hX c r (K*(R/D)^t) hrp.le hR
    (mul_nonneg hK (Real.rpow_nonneg (div_nonneg hRP.le hD.le) _)) hFiber
  have hRatio:(R/D)^t ≤ (2:ℝ)^m*(r/D)^t:=by
    calc
      _ ≤ (((2:ℝ)^m*r)/D)^t:=Real.rpow_le_rpow (div_nonneg hRP.le hD.le) (div_le_div_of_nonneg_right hRd hD.le) ht
      _=(((2:ℝ)^m)^t)*(r/D)^t:=by
        rw [show (2:ℝ)^m*r/D=(2:ℝ)^m*(r/D) by ring,Real.mul_rpow (by positivity) (div_nonneg hrp.le hD.le)]
      _ ≤ _:=by
        have hbase:1 ≤ (2:ℝ)^m:=one_le_pow₀ (by norm_num)
        have hp:((2:ℝ)^m)^t ≤ (2:ℝ)^m:=by simpa only [Real.rpow_one] using (Real.rpow_le_rpow_of_exponent_le hbase ht1)
        exact mul_le_mul_of_nonneg_right hp (Real.rpow_nonneg (div_nonneg hrp.le hD.le) _)
  exact H.trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hRatio hK) (by norm_num : (0:ℝ) ≤ 5)).trans_eq (by ring))

/-- Conversely any true physical interval gamma bound on a nonempty
original shade controls every normalized dyadic ancestor count. -/
theorem ww_actual_one_gamma_lower {m N a:ℕ}(hm:0 < m)(ha:a ≤ N)
    {S:Finset ℕ}(hS:S.Nonempty){g:wwBranchProfile (2^m) N}
    (hReg:wwHasProfile (2^m) N S g)
    {t K:ℝ}(x:ℕ → ℝ)(hX:∀i∈wwNodeSet (2^m) S (N-a),wwOneCell m a i (x i))
    (hGamma:∀c r:ℝ,delta (m*a) ≤ r → r ≤ 1 → 
      (( (wwNodeSet (2^m) S (N-a)).filter (fun i=> |x i-c| ≤ r)).card:ℝ) ≤ K*(r/delta (m*a))^t):
    wwDyadicGamma g t a ≤ K:=by
  unfold wwDyadicGamma
  apply Finset.sup'_le
  intro j hj
  have hja:j ≤ a:=by simpa using hj
  obtain ⟨q,hq⟩:=hS.image (fun i=> i/(2^m)^(N-j))
  have hq':q∈wwNodeSet (2^m) S (N-j):=hq
  let U:=wwNodeSet (2^m) S (N-a)
  let D:=delta (m*a)
  let R:=delta (m*j)
  let c:=R*(q:ℝ)
  have hD:0 < D:=delta_pos _
  have hR:0 < R:=delta_pos _
  have hDR:D ≤ R:=by
    unfold D R delta
    apply zpow_le_zpow_right₀ (by norm_num : (1:ℝ) ≤ 2)
    have H:=Nat.mul_le_mul_left m hja
    exact neg_le_neg (by exact_mod_cast H)
  have hR1:R ≤ 1:=delta_le_one _
  have hSub:U.filter (fun i=> i/(2^m)^(a-j)=q)⊆U.filter (fun i=> |x i-c| ≤ R):=by
    intro i hi
    obtain ⟨hiU,hiq⟩:=Finset.mem_filter.mp hi
    have H:=wwOneCell_parent hja (hX i hiU)
    rw [hiq] at H
    obtain ⟨hL,hU⟩:=H
    change R*(q:ℝ) ≤ x i at hL
    change x i < R*((q:ℝ)+1) at hU
    exact Finset.mem_filter.mpr ⟨hiU,abs_le.mpr ⟨by dsimp[c];linarith,by dsimp[c];linarith⟩⟩
  have H:((U.filter (fun i=> i/(2^m)^(a-j)=q)).card:ℝ) ≤ K*(R/D)^t:=
    (by exact_mod_cast Finset.card_le_card hSub : (_:ℝ) ≤ _).trans (hGamma c R hDR hR1)
  rw [ww_actual_gamma_term_count hm hReg hja ha hq' t,←ww_one_gamma_scale_ratio]
  change (D/R)^t*((U.filter (fun i=> i/(2^m)^(a-j)=q)).card:ℝ) ≤ K
  calc
    _ ≤ (D/R)^t*(K*(R/D)^t):=mul_le_mul_of_nonneg_left H (Real.rpow_nonneg (div_nonneg hD.le hR.le) _)
    _=K:=by
      rw [←mul_assoc,mul_comm ((D/R)^t) K,mul_assoc,←Real.mul_rpow (div_nonneg hD.le hR.le) (div_nonneg hR.le hD.le)]
      have he:D/R*(R/D)=1:=by field_simp [hD.ne',hR.ne']
      rw [he,Real.one_rpow,mul_one]

end
end R532
