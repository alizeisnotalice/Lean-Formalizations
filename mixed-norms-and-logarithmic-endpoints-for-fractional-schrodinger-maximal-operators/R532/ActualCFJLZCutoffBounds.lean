module
public import R532.ActualCFJLZCutoffTail

@[expose] public section
namespace R532.Decoupling
open MeasureTheory Set Finset FourierTransform
open scoped Classical BigOperators ENNReal NNReal FourierTransform SchwartzMap
noncomputable section
set_option maxHeartbeats 3000000

def cutoffRadiusExponent (κ:ℝ)(N:ℕ):ℝ:=κ/(8*(N:ℝ))

theorem cutoffRadiusExponent_pos {κ:ℝ}(hκ:0 < κ){N:ℕ}(hN:0 < N):
    0 < cutoffRadiusExponent κ N:=by unfold cutoffRadiusExponent; positivity

theorem cutoffRadiusExponent_mul {κ:ℝ}{N:ℕ}(hN:0 < N):
    cutoffRadiusExponent κ N*(N:ℝ)=κ/8:=by
  unfold cutoffRadiusExponent
  field_simp

theorem cutoff_small_neighborhood_factor {C v A H κ:ℝ}{N:ℕ}
    (hC:0 ≤ C)(hA:0 < A)(hH:1 < H)(hAH:A ≤ H)(hκ:0 < κ)(hN:0 < N)
    (hLarge:(1+C)^N ≤ H^(κ/8))(z:Plane)
    (hz:shearDistance v A z ≤ A*H^(cutoffRadiusExponent κ N)):
    (1+C*shearDistance v A z/H)^N ≤ H^(κ/4):=by
  have hHp:0 < H:=zero_lt_one.trans hH
  have hp:0 < cutoffRadiusExponent κ N:=cutoffRadiusExponent_pos hκ hN
  have hR:1 ≤ H^(cutoffRadiusExponent κ N):=Real.one_le_rpow hH.le hp.le
  have h₁:C*shearDistance v A z/H ≤ C*H^(cutoffRadiusExponent κ N):=by
    apply (div_le_iff₀ hHp).2
    have h:=mul_le_mul_of_nonneg_left hz hC
    have hh:=mul_le_mul_of_nonneg_right hAH (mul_nonneg hC (Real.rpow_nonneg hHp.le (cutoffRadiusExponent κ N)))
    nlinarith only [h,hh]
  have h₂:1+C*shearDistance v A z/H ≤ (1+C)*H^(cutoffRadiusExponent κ N):=by nlinarith
  calc
    _ ≤ ((1+C)*H^(cutoffRadiusExponent κ N))^N:=pow_le_pow_left₀
      (by have hh:=shearDistance_nonneg v hA.le z; positivity) h₂ _
    _ = (1+C)^N*H^(κ/8):=by
      rw [mul_pow,←Real.rpow_mul_natCast hHp.le,cutoffRadiusExponent_mul hN]
    _ ≤ H^(κ/8)*H^(κ/8):=mul_le_mul_of_nonneg_right hLarge (Real.rpow_nonneg hHp.le _)
    _ = _:=by rw [←Real.rpow_add hHp]; ring_nf

theorem cutoff_large_scale {C κ:ℝ}(hC:0 ≤ C)(hκ:0 < κ)(N:ℕ):
    ∃H₀:ℝ,1 < H₀ ∧ ∀H≥H₀,(1+C)^N ≤ H^(κ/8):=by
  let K:= (1+C)^N+1
  let H₀:= K^(8/κ)+2
  have hK:1 ≤ K:=by
    unfold K; linarith [show 0 ≤ (1+C)^N by positivity]
  have hKp:0 < K:=zero_lt_one.trans_le hK
  have hH:1 < H₀:=by unfold H₀; linarith [Real.rpow_nonneg hKp.le (8/κ)]
  refine ⟨H₀,hH,fun H hH' =>?_⟩
  have he:K^(8/κ) ≤ H:=by unfold H₀ at hH'; linarith
  have hh:=Real.rpow_le_rpow (Real.rpow_nonneg hKp.le _) he (show 0 ≤ κ/8 by positivity)
  rw [←Real.rpow_mul hKp.le,show 8/κ*(κ/8)=1 by field_simp, Real.rpow_one] at hh
  unfold K at hh
  linarith

def lowMassRegion (P:Plane→ℝ)(H κ cap:ℝ):Set Plane:=
  {z| P z ≤ H^(-κ/2)*cap}

def massCutoff (P:Plane→ℝ)(v A H κ cap:ℝ)(hA:0 < A)(x:Plane):ℂ:=
  actualCutoff v A hA (lowMassRegion P H κ cap) x

theorem lowMassRegion_measurable {P:Plane→ℝ}(hP:Measurable P)(H κ cap:ℝ):
    MeasurableSet (lowMassRegion P H κ cap):=measurableSet_le hP measurable_const

/-- Exact high/low suppression from (2.24), with explicit Schwartz
moments and κ/(8N) normalized tail radius. -/
theorem massCutoff_tail {P:Plane→ℝ}{C v A H κ cap:ℝ}{N:ℕ}
    (hC:0 ≤ C)(hA:0 < A)(hH:1 < H)(hAH:A ≤ H)(hκ:0 < κ)(hN:0 < N)
    (hcap:0 < cap)(hPm:Measurable P)(hP:∀x,0 ≤ P x)
    (hComp:weightComparable P C v A H N)(hLarge:(1+C)^N ≤ H^(κ/8))(k:ℕ)(x:Plane):
    (cap ≤ P x → ‖massCutoff P v A H κ cap hA x‖ ≤ positiveKernelMoment k/(H^(cutoffRadiusExponent κ N))^k) ∧
    (P x ≤ H^(-κ)*cap → ‖1-massCutoff P v A H κ cap hA x‖ ≤ positiveKernelMoment k/(H^(cutoffRadiusExponent κ N))^k):=by
  have hHp:0 < H:=zero_lt_one.trans hH
  let E:=lowMassRegion P H κ cap
  let R:=H^(cutoffRadiusExponent κ N)
  have hR:0 < R:=Real.rpow_pos_of_pos hHp _
  have hE:MeasurableSet E:=lowMassRegion_measurable hPm H κ cap
  have hsmall:H^(κ/4)*H^(-κ/2) < 1:=by
    rw [←Real.rpow_add hHp]
    exact Real.rpow_lt_one_of_one_lt_of_neg hH (by linarith)
  have hsmall':H^(κ/4)*H^(-κ) < H^(-κ/2):=by
    rw [←Real.rpow_add hHp]
    exact Real.rpow_lt_rpow_of_exponent_lt hH (by linarith)
  constructor
  · intro hx
    apply actualCutoff_shear_tail v A hA hE x hR k
    intro y hy
    by_contra! hn
    have hh:=cutoff_small_neighborhood_factor hC hA hH hAH hκ hN hLarge (x-y) hn.le
    have hp: P x ≤ H^(κ/4)*P y:=(hComp y x).trans (mul_le_mul_of_nonneg_right hh (hP y))
    have hy':P y ≤ H^(-κ/2)*cap:=hy
    have hh':P x ≤ H^(κ/4)*(H^(-κ/2)*cap):=hp.trans (mul_le_mul_of_nonneg_left hy' (Real.rpow_nonneg hHp.le _))
    nlinarith only [hh',mul_lt_mul_of_pos_right hsmall hcap,hx]
  · intro hx
    change ‖1-actualCutoff v A hA E x‖ ≤ _
    rw [←actualCutoff_compl v A hA hE]
    apply actualCutoff_shear_tail v A hA hE.compl x hR k
    intro y hy
    by_contra! hn
    have hh:=cutoff_small_neighborhood_factor hC hA hH hAH hκ hN hLarge (x-y) hn.le
    have hh':(1+C*shearDistance v A (y-x)/H)^N ≤ H^(κ/4):=by rw [show y-x=-(x-y) by abel,shearDistance_neg]; exact hh
    have hp:P y ≤ H^(κ/4)*P x:=(hComp x y).trans (mul_le_mul_of_nonneg_right hh' (hP x))
    have hy':H^(-κ/2)*cap < P y:=lt_of_not_ge hy
    have hh'':P y ≤ H^(κ/4)*(H^(-κ)*cap):=hp.trans (mul_le_mul_of_nonneg_left hx (Real.rpow_nonneg hHp.le _))
    nlinarith only [hh'',mul_lt_mul_of_pos_right hsmall' hcap,hy']

/-- Every polynomial power of H is available in (2.24), uniformly in
the physical cell location. -/
theorem massCutoff_rapid {C κ B:ℝ}(hC:0 ≤ C)(hκ:0 < κ)(hB:0 ≤ B){N:ℕ}(hN:0 < N):
    ∃H₀ D:ℝ,1 < H₀ ∧ 0 ≤ D ∧ ∀(P:Plane→ℝ)(v A H cap:ℝ)(hA:0 < A),
      H₀ ≤ H → A ≤ H → 0 < cap → Measurable P → (∀x,0 ≤ P x) →
      weightComparable P C v A H N → ∀x,
      (cap ≤ P x → ‖massCutoff P v A H κ cap hA x‖ ≤ D*H^(-B)) ∧
      (P x ≤ H^(-κ)*cap → ‖1-massCutoff P v A H κ cap hA x‖ ≤ D*H^(-B)):=by
  obtain ⟨H₀,hH₀,hLarge⟩:=cutoff_large_scale hC hκ N
  have hq:=cutoffRadiusExponent_pos hκ hN
  obtain ⟨k,hk⟩:=exists_nat_gt (B/cutoffRadiusExponent κ N)
  have hK:B ≤ cutoffRadiusExponent κ N*(k:ℝ):=by
    have hh: B < (k:ℝ)*cutoffRadiusExponent κ N:=(div_lt_iff₀ hq).1 hk
    linarith
  refine ⟨H₀,positiveKernelMoment k,hH₀,positiveKernelMoment_nonneg k,?_⟩
  intro P v A H cap hA hH hAH hcap hm hP hComp x
  have hH':1 < H:=hH₀.trans_le hH
  have hp:0 < H:=zero_lt_one.trans hH'
  have hh:=massCutoff_tail hC hA hH' hAH hκ hN hcap hm hP hComp (hLarge H hH) k x
  have hdec:positiveKernelMoment k/(H^(cutoffRadiusExponent κ N))^k ≤ positiveKernelMoment k*H^(-B):=by
    rw [←Real.rpow_mul_natCast hp.le,div_eq_mul_inv,←Real.rpow_neg hp.le]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hH'.le (by linarith)) (positiveKernelMoment_nonneg _)
  exact ⟨fun hx=>(hh.1 hx).trans hdec,fun hx=>(hh.2 hx).trans hdec⟩

end
end R532.Decoupling
