module
public import R532.ActualOSWConcentratedAsymptotic
public import R532.ActualOSWConcentratedLowerGeneral

@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset Metric
open scoped Classical ENNReal NNReal Topology BigOperators
noncomputable section
set_option maxHeartbeats 8000000

/-- Complete small-dyadic-scale contradiction for the concentrated
majority alternative in the original OSW self-improvement.
All events are the actual Borel pruned/annular events above, both
original thinness conditions are physical, and the true annular
upper estimate is used. The positive small-scale threshold depends
only on the displayed fixed parameters; no added geometric premise. -/
theorem oswConcentrated_impossible (μ ν:Measure ℂ)[IsProbabilityMeasure μ][IsProbabilityMeasure ν]
    {G:Set (ℂ × ℂ)}(hG:MeasurableSet G)(hBox:G ⊆ oswBox ×ˢ oswBox)
    {K s t C η κ:ℝ}(hK:0<K)(hs:0<s)(hst:s<t)(hC:0<C)
    (hη:0<η)(hηt:14*η<t-s)(hκ:0<κ)
    (hSep:∀x y,(x,y)∈G → κ ≤ max |y.re-x.re| |y.im-x.im|)
    (hThin:oswPhysicalThin ν G K s)(hRev:oswPhysicalThin μ (Prod.swap ⁻¹' G) K s)
    (hFrost:∀y:ℂ,∀r>0,ν.real (ball y r) ≤ C*r^t):
    ∃N:ℕ,∀n ≥ N,∀K':ℝ,∀A:Set ℂ,MeasurableSet A →  A ⊆ oswBox → 
      A ⊆ oswMajorityConcentrated ν G K' (s+η) n ((rwScale 2 n)^(s+3*η))
        ((rwScale 2 n)^(14*η/(t-s))) → 
      (rwScale 2 n)^η/2 ≤ μ.real A → 
      (∀x∈A,(rwScale 2 n)^(2*η) ≤ ν.real {y|(x,y)∈oswPrunedAt ν G K' (s+η) n ((rwScale 2 n)^(s+3*η))}) → False:=by
  let k:=14*η/(t-s)
  let L:ℝ:=14*(24/κ+1)
  let D:ℝ:=12*K*3^s*L
  let E:ℝ:=102*K*8^s*C*2^t*6^(t-s)
  have ht0:0<t-s:=sub_pos.mpr hst
  have hk:0<k:=div_pos (by positivity) ht0
  have hk1:k<1:=(div_lt_iff₀ ht0).2 (by simpa only [one_mul] using hηt)
  have hkEq:k*(t-s)=14*η:=div_mul_cancel₀ _ ht0.ne'
  have hL:0<L:=by dsimp[L];positivity
  have hD:0<D:=by dsimp[D];positivity
  have hE:0<E:=by dsimp[E];positivity
  have hslope:0<t-s-3*η:=by linarith
  have hRlim:=oswScale_rpow_tendsto hk
  have hSmallLim:Tendsto (fun n:ℕ=>C*(rwScale 2 n)^(t-s-3*η)) atTop (𝓝 0):=by
    simpa only [mul_zero] using tendsto_const_nhds.mul (oswScale_rpow_tendsto hslope)
  have hFinalLim:Tendsto (fun n:ℕ=>6*D*E*(((n:ℝ)+3)^2*(rwScale 2 n)^(5*η))) atTop (𝓝 0):=by
    simpa only [mul_zero] using tendsto_const_nhds.mul (oswScale_poly_tendsto (show 0<5*η by positivity))
  obtain ⟨N,hN⟩:=eventually_atTop.mp ((hRlim.eventually (gt_mem_nhds (show (0:ℝ)<1/12 by norm_num))).and
    ((hSmallLim.eventually (gt_mem_nhds (show (0:ℝ)<1/6 by norm_num))).and
      (hFinalLim.eventually (gt_mem_nhds (show (0:ℝ)<1 by norm_num)))))
  refine ⟨N,?_⟩
  intro n hn K' A hA hAb hMajor hAm hY
  let δ:=rwScale 2 n
  let R:ℝ:=δ^k
  let a:ℝ:=δ^(s+3*η)
  let b:ℝ:=δ^(2*η)
  let e:ℝ:=C*δ^t
  have hδ:0<δ:=rwScale_pos (by norm_num) n
  have hδ1:δ ≤ 1:=by simpa only [rwScale_zero] using rwScale_decreasing (Nat.zero_le n)
  have hR:δ ≤ R:=by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hδ hδ1 hk1.le
  have hR0:0<R:=Real.rpow_pos_of_pos hδ _
  have hR1:R ≤ 1/12:=(hN n hn).1.le
  have ha:0<a:=Real.rpow_pos_of_pos hδ _
  have hb:0<b:=Real.rpow_pos_of_pos hδ _
  have he:0 ≤ e:=by dsimp[e];positivity
  have hT1:C*δ^(t-s-3*η)<1/6:=(hN n hn).2.1
  have hT2:6*D*E*(((n:ℝ)+3)^2*δ^(5*η))<1:=(hN n hn).2.2
  have heSmall:e ≤ a/6:=by
    have heq:δ^t=δ^(t-s-3*η)*δ^(s+3*η):=by rw [←Real.rpow_add hδ];congr 1;ring
    dsimp[e,a]
    rw [heq]
    have HH:=mul_le_mul_of_nonneg_right hT1.le (Real.rpow_nonneg hδ.le (s+3*η))
    nlinarith only [HH]
  let H:=oswConcentratedAt ν G K' (s+η) n a R
  have hMass:=oswConcentrated_majority_lower_general μ ν hG hK hThin n ha.le hb.le hκ hSep A hA hAb hMajor hY
  have hCo:0 ≤ a*b/(6*(K*(3*δ)^s)*L):=by positivity
  have hMass1:(a*b/(6*(K*(3*δ)^s)*L))*(δ^η/2) ≤ (μ.prod ν).real H:=
    (mul_le_mul_of_nonneg_left hAm hCo).trans hMass
  have hMassEq:(a*b/(6*(K*(3*δ)^s)*L))*(δ^η/2)=δ^(6*η)/D:=by
    dsimp[a,b,D]
    rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 3) hδ.le]
    have hPow:δ^(s+3*η)*δ^(2*η)*δ^η=δ^s*δ^(6*η):=by
      rw [←Real.rpow_add hδ,←Real.rpow_add hδ,←Real.rpow_add hδ];congr 1;ring
    have hPos:0<δ^s:=Real.rpow_pos_of_pos hδ _
    have h3:0<(3:ℝ)^s:=Real.rpow_pos_of_pos (by norm_num) _
    field_simp [hK.ne',hL.ne',hPos.ne',h3.ne']
    ring_nf at hPow ⊢
    linarith only [hPow]
  have hHlow:δ^(6*η)/D ≤ (μ.prod ν).real H:=hMassEq ▸ hMass1
  obtain ⟨M,hM0,hMN,hMC,hMS⟩:=oswAnnular_schedule n hR hR1
  have hMr:0<(M:ℝ):=by exact_mod_cast hM0
  have hMrN:(M:ℝ) ≤ (n:ℝ)+3:=by exact_mod_cast hMN
  obtain ⟨j,hj,hAnn⟩:=oswConcentrated_global_annulus μ ν G K' (s+η) n a R hδ M hM0 hMC
    (fun y=>hFrost y δ hδ)
  let ξ:ℝ:=(2:ℝ)^j*δ
  let m:ℝ:=(a/3-e)/(M:ℝ)
  let F:=oswAnnularAt ν H n ξ m
  have hξ:0<ξ:=by dsimp[ξ];positivity
  have hξR:ξ<6*R:=hMS j (Finset.mem_range.mp hj)
  have hξ1:ξ ≤ 1:=by linarith only [hξR,hR1]
  have hm:0 ≤ m:=div_nonneg (by linarith only [heSmall,ha]) hMr.le
  have hmLow:a/(6*(M:ℝ)) ≤ m:=by
    dsimp[m]
    rw [←div_div]
    apply div_le_div_of_nonneg_right _ hMr.le
    linarith only [heSmall]
  have hFlow:δ^(6*η)/(D*(M:ℝ)) ≤ (μ.prod ν).real F:=by
    rw [←div_div]
    exact (div_le_div_of_nonneg_right hHlow hMr.le).trans hAnn
  have hUpper:=oswAnnularGlobal_bound μ ν hBox
    (fun p hp=>(oswPrunedAt_subset ν G K' (s+η) n a (oswConcentratedAt_subset ν G K' (s+η) n a R hp)).1)
    (oswConcentratedAt_measurable ν hG K' (s+η) n a R) hK.le hC.le hRev hFrost n hξ hξ1 hm
  have hProd: (a/(6*(M:ℝ)))*(δ^(6*η)/(D*(M:ℝ))) ≤ m*(μ.prod ν).real F:=
    mul_le_mul hmLow hFlow (by positivity) hm
  have hUpperEq:102*K*(8*(δ/ξ))^s*C*(2*ξ)^t=
      (102*K*8^s*C*2^t)*δ^s*ξ^(t-s):=by
    rw [Real.mul_rpow (by norm_num :(0:ℝ) ≤ 8) (div_nonneg hδ.le hξ.le),
      Real.div_rpow hδ.le hξ.le,Real.mul_rpow (by norm_num :(0:ℝ) ≤ 2) hξ.le,Real.rpow_sub hξ]
    have hP:0<ξ^s:=Real.rpow_pos_of_pos hξ _
    field_simp [hP.ne'] <;> ring
  have hUpperR:102*K*(8*(δ/ξ))^s*C*(2*ξ)^t ≤ E*(δ^s*δ^(14*η)):=by
    rw [hUpperEq]
    have hp:ξ^(t-s) ≤ (6*R)^(t-s):=Real.rpow_le_rpow hξ.le hξR.le ht0.le
    have heq:(6*R)^(t-s)=6^(t-s)*δ^(14*η):=by
      dsimp[R];rw [Real.mul_rpow (by norm_num :(0:ℝ) ≤ 6) (Real.rpow_nonneg hδ.le _),←Real.rpow_mul hδ.le,hkEq]
    rw [heq] at hp
    exact (mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ (102*K*8^s*C*2^t)*δ^s)).trans_eq (by dsimp[E];ring)
  have hProdEq:(a/(6*(M:ℝ)))*(δ^(6*η)/(D*(M:ℝ)))=
      (δ^s*δ^(9*η))/(6*D*(M:ℝ)^2):=by
    dsimp[a]
    rw [div_mul_div_comm,←Real.rpow_add hδ,←Real.rpow_add hδ]
    congr 1 <;> ring
  have hAll:(δ^s*δ^(9*η))/(6*D*(M:ℝ)^2) ≤ E*(δ^s*δ^(14*η)):=
    hProdEq ▸ (hProd.trans (hUpper.trans hUpperR))
  have hDen:0<6*D*(M:ℝ)^2:=by positivity
  have hPos:0<δ^s*δ^(9*η):=mul_pos (Real.rpow_pos_of_pos hδ _) (Real.rpow_pos_of_pos hδ _)
  have hEq:δ^(14*η)=δ^(9*η)*δ^(5*η):=by rw [←Real.rpow_add hδ];congr 1;ring
  have hI:= (div_le_iff₀ hDen).1 hAll
  rw [hEq] at hI
  have hI':1*(δ^s*δ^(9*η)) ≤ (6*D*E*((M:ℝ)^2*δ^(5*η)))*(δ^s*δ^(9*η)):=by nlinarith only [hI]
  have hOne:=le_of_mul_le_mul_right hI' hPos
  have hMpow:(M:ℝ)^2 ≤ ((n:ℝ)+3)^2:=pow_le_pow_left₀ hMr.le hMrN 2
  have hIneq:6*D*E*((M:ℝ)^2*δ^(5*η)) ≤ 6*D*E*(((n:ℝ)+3)^2*δ^(5*η)):=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hMpow (Real.rpow_nonneg hδ.le _)) (by positivity)
  linarith only [hOne,hIneq,hT2]

end
end R532
