module
public import R604.ActualScalarProductMeasure
public import R604.ActualIdentityLineGroupCarrier
@[expose] public section
namespace R604
open Set MeasureTheory
open scoped Classical ENNReal
noncomputable section
set_option maxHeartbeats 1100000

theorem actual_single_group_line_average {n:ℕ}(v:Ambient n)(r:Fin 1→ℝ)(hr:∀i,0<r i)
    (f:Ambient n→ℂ)(x:Ambient n):
    groupAverage (fun _:Fin 1=>v) r f x=lineAverage v (r 0) f x:=by
  let e:=actualScalarIso
  let S:Set (Ambient 1):={t|∀i:Fin 1,t i∈Icc (-1:ℝ) 1}
  have hS:MeasurableSet S:=groupRadiusBox_measurable (fun _:Fin 1=>1)
  have hPre:e ⁻¹' S=Icc (-1:ℝ) 1:=by
    ext t;change (∀i:Fin 1,(scalarPoint t) i∈Icc (-1:ℝ) 1)↔_
    constructor
    · intro H;exact H 0
    · intro H i;fin_cases i;exact H
  let g:ℝ→ℝ:=fun t=>‖f (x-t•v)‖
  unfold groupAverage
  change ((2:ℝ)^1)⁻¹*(∫t in S,‖f (x-∑i:Fin 1,(r i*t i)•v)‖)=_
  have H:=e.measurePreserving.setIntegral_preimage_emb e.toMeasurableEquiv.measurableEmbedding
    (fun t:Ambient 1=>‖f (x-∑i:Fin 1,(r i*t i)•v)‖) S
  rw [hPre] at H
  have hI:(∫t in S,‖f (x-∑i:Fin 1,(r i*t i)•v)‖)=
      ∫t in Icc (-1:ℝ) 1,g (r 0*t):=by
    rw [←H]
    apply setIntegral_congr_fun measurableSet_Icc
    intro t ht
    change ‖f (x-∑i:Fin 1,(r i*(e t) i)•v)‖=g (r 0*t)
    rw [Fin.sum_univ_one]
    change ‖f (x-(r 0*t)•v)‖=g (r 0*t)
    rfl
  rw [hI,integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le (by norm_num:-1≤(1:ℝ)),
    intervalIntegral.integral_comp_mul_left g (hr 0).ne']
  unfold lineAverage g
  simp only [pow_one,mul_neg,mul_one,smul_eq_mul]
  ring

theorem actual_single_group_line_maximal {n:ℕ}(V:Finset (Ambient n)):
    groupMaximal V (fun v (_:Fin 1)=>v)=lineMaximal V:=by
  funext f x
  unfold groupMaximal lineMaximal
  apply le_antisymm
  · refine iSup₂_le fun v hv=>iSup₂_le fun r hr=>?_
    rw [actual_single_group_line_average v r hr f x]
    exact le_iSup_of_le v (le_iSup_of_le hv (le_iSup_of_le (r 0) (le_iSup_of_le (hr 0) le_rfl)))
  · refine iSup₂_le fun v hv=>iSup₂_le fun r hr=>?_
    have H:=actual_single_group_line_average v (fun _:Fin 1=>r) (fun _=>hr) f x
    rw [←H]
    exact le_iSup_of_le v (le_iSup_of_le hv (le_iSup_of_le (fun _:Fin 1=>r) (le_iSup_of_le (fun _=>hr) le_rfl)))

theorem actual_line_positive_l2_upper (n k:ℕ):
    ∃M:ℕ,1≤M∧∀{D N:ℕ},2≤D→1≤N→∀{Z:Set (Ambient (n+1))},ProjectiveCarrier D k Z→
      worstSubsetNorm Z N lineMaximal 2≤
        (M:ℝ≥0∞)*(D:ℝ≥0∞)^M*ENNReal.ofReal (directionalPhi k N):=by
  obtain ⟨C,hC⟩:=actual_identity_line_group_carrier (n+1)
  obtain ⟨K,hK,hG⟩:=actual_theorem_2_1 (n+1) n 1 k
  let M:=max 1 (max (K*(C+1)^K) K)
  refine ⟨M,le_max_left _ _,?_⟩
  intro D N hD hN Z hZ
  have hGrp:=hC hZ.2.2.1 hZ.2.2.2.2
  unfold worstSubsetNorm
  refine iSup_le fun E=>iSup_le fun hE=>iSup_le fun hCard=>?_
  have H:=hG (D:=D+C) (N:=N) (by omega) hN hGrp E (fun v hv=>hE hv) hCard
  rw [actual_single_group_line_maximal] at H
  apply H.trans
  apply mul_le_mul' ?_ le_rfl
  have hD':D+C≤(C+1)*D:=by nlinarith
  have hNat:K*(D+C)^K≤M*D^M:=by
    calc
      _≤K*((C+1)*D)^K:=Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hD' _)
      _=(K*(C+1)^K)*D^K:=by rw [mul_pow];ring
      _≤_:=Nat.mul_le_mul ((le_max_left _ _).trans (le_max_right _ _))
        (Nat.pow_le_pow_right (by omega) ((le_max_right _ _).trans (le_max_right _ _)))
  exact_mod_cast hNat
end
end R604
