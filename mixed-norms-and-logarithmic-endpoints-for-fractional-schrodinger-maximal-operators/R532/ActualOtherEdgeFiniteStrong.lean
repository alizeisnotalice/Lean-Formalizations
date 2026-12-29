module
public import R532.ActualOtherEdgeFinitePair
public import R532.ActualDiagonalFiniteStrong
@[expose] public section
namespace R532
open Set MeasureTheory Filter Function FourierTransform R532.CFJLZSelection
open scoped Classical ENNReal NNReal Topology BigOperators FourierTransform SchwartzMap ComplexConjugate
noncomputable section
set_option maxHeartbeats 3000000

theorem otherEdge_finiteStrong_actual {α v D:ℝ}(hα:0<α)(hα1:α<1)(hv:1/4<v)(hv1:v<1/2)(hD:0≤D)(hEnergy:OtherEdgeRestrictedEnergy α D):
    ∃C>0,∀J:Finset ℤ,(∀j∈J,0≤j)→∀T:ℝ→ℝ,Measurable T→(∀y,|T y|≤1)→
      ∀f:ℤ→LinePacket,
      (∫⁻x,‖otherEdgeForwardSum α v J T f x‖ₑ^(1/v:ℝ))≤
        ENNReal.ofReal C*(∫⁻x,ENNReal.ofReal (otherEdgeInputMagnitude J f x)^(1/(2*v):ℝ))^2:=by
  let Q:=1/v
  let q:=1/(1-v)
  have hQ:2<Q:=by unfold Q;exact (lt_div_iff₀ (by linarith : 0<v)).2 (by linarith)
  have hq:0<q:=one_div_pos.mpr (by linarith)
  have hCon:Q.HolderConjugate q:=Real.holderConjugate_one_div (by linarith) (by linarith) (by ring)
  have hRel:(Q-1)*q=Q:=by unfold Q q;field_simp[show v≠0 by linarith,show 1-v≠0 by linarith] <;> ring
  obtain ⟨C,hC,hPair⟩:=otherEdge_finitePair_actual hα hα1 hv hv1 hD hEnergy
  refine ⟨(C+1)^Q,Real.rpow_pos_of_pos (by linarith) _,?_⟩
  intro J hJ T hT ht f
  let F:=otherEdgeForwardSum α v J T f
  let U:=∫⁻x,ENNReal.ofReal (otherEdgeInputMagnitude J f x)^(1/(2*v):ℝ)
  have hF:Measurable F:=otherEdgeForwardSum_measurable α v J T hT f
  change (∫⁻x,‖F x‖ₑ^Q)≤ENNReal.ofReal ((C+1)^Q)*U^2
  by_cases hU:U=⊤
  · rw[hU,ENNReal.top_pow,ENNReal.mul_top]
    all_goals first | exact le_top | exact ne_of_gt (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos (by linarith : 0<C+1) Q)) | norm_num
  let S:=fun n:ℕ=>{x:ℝ| |x|≤n ∧ ‖F x‖≤n}
  have hS:∀n,MeasurableSet (S n):=fun n=>(measurableSet_le continuous_abs.measurable measurable_const).inter (measurableSet_le hF.norm measurable_const)
  have hMono:Monotone S:=by
    intro n m hnm x hx
    exact ⟨hx.1.trans (by exact_mod_cast hnm),hx.2.trans (by exact_mod_cast hnm)⟩
  have hEx:∀x,∃n,x∈S n:=by
    intro x
    obtain ⟨n,hn⟩:=exists_nat_gt (max |x| ‖F x‖)
    exact ⟨n,(le_max_left ..).trans hn.le,(le_max_right ..).trans hn.le⟩
  have hPart:∀n,(∫⁻x in S n,‖F x‖ₑ^Q)≤ENNReal.ofReal ((C+1)^Q)*U^2:=by
    intro n
    let g:ℝ→ℂ:=(S n).indicator (fun x=>‖F x‖^(Q-2) • F x)
    have hg:Measurable g:=((hF.norm.pow_const _).smul hF).indicator (hS n)
    have hfin:volume (S n)≠⊤:=ne_top_of_le_ne_top (measure_Icc_lt_top.ne) (measure_mono (fun x hx=>abs_le.mp hx.1))
    have hgNorm:∀x,‖g x‖=(S n).indicator (fun x=>‖F x‖^(Q-1)) x:=by
      intro x
      by_cases hx:x∈S n
      · rw[show g x=‖F x‖^(Q-2) • F x by exact indicator_of_mem hx _,indicator_of_mem hx,norm_smul,Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
        by_cases H:F x=0
        · simp[H,Real.zero_rpow (show Q-1≠0 by linarith)]
        · conv_lhs => arg 2; rw[←Real.rpow_one ‖F x‖]
          rw[←Real.rpow_add (norm_pos_iff.mpr H)]
          congr 1 <;> ring
      · simp[g,indicator_of_notMem hx]
    have hgPow:∀x,‖g x‖^q=(S n).indicator (fun x=>‖F x‖^Q) x:=by
      intro x
      rw[hgNorm]
      by_cases hx:x∈S n
      · rw[indicator_of_mem hx,indicator_of_mem hx,←Real.rpow_mul (norm_nonneg _),hRel]
      · simp[indicator_of_notMem hx,Real.zero_rpow hq.ne']
    letI : IsFiniteMeasure (volume.restrict (S n)) := ⟨by simpa [Measure.restrict_apply_univ] using lt_top_iff_ne_top.mpr hfin⟩
    have hnInt:∀a:ℝ,0≤a→Integrable (fun x=>‖F x‖^a) (volume.restrict (S n)):=by
      intro a ha
      apply Integrable.mono' (integrable_const ((n:ℝ)^a)) (hF.norm.pow_const _).aestronglyMeasurable
      filter_upwards [ae_restrict_mem (hS n)] with x hx
      rw[Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
      exact Real.rpow_le_rpow (norm_nonneg _) hx.2 ha
    have hgI:Integrable g:=by
      apply (integrable_indicator_iff (hS n)).2
      apply Integrable.mono' (hnInt (Q-1) (by linarith)) ((hF.norm.pow_const _).smul hF).aestronglyMeasurable
      filter_upwards [ae_restrict_mem (hS n)] with x hx
      have H:=hgNorm x
      rw[indicator_of_mem hx] at H
      change ‖(S n).indicator (fun x=>‖F x‖^(Q-2) • F x) x‖=_ at H
      rw[indicator_of_mem hx] at H
      exact H.le
    have hgIq:Integrable (fun x=>‖g x‖^(1/(1-v):ℝ)):=by
      change Integrable (fun x=>‖g x‖^q)
      simp_rw[hgPow]
      exact (integrable_indicator_iff (hS n)).2 (hnInt Q (by linarith))
    let A:=∫x in S n,‖F x‖^Q
    have hA:0≤A:=integral_nonneg fun _=>Real.rpow_nonneg (norm_nonneg _) _
    have hEval:(∫⁻x,‖g x‖ₑ^q)=ENNReal.ofReal A:=by
      simp_rw[←ofReal_norm,ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq.le,hgPow]
      rw[←ofReal_integral_eq_lintegral_ofReal ((integrable_indicator_iff (hS n)).2 (hnInt Q (by linarith))) (ae_of_all _ fun x=>by
        by_cases H:x∈S n <;> simp[H,Real.rpow_nonneg (norm_nonneg _) _]),integral_indicator (hS n)]
    have hEval2:‖∫x,conj (g x)*F x‖ₑ=ENNReal.ofReal A:=by
      have H:∀x,conj (g x)*F x=((S n).indicator (fun x=>‖F x‖^Q) x:ℝ):=by
        intro x
        by_cases hx:x∈S n
        · change conj ((S n).indicator (fun x=>‖F x‖^(Q-2) • F x) x)*F x=_
          rw[indicator_of_mem hx,indicator_of_mem hx,Complex.real_smul,map_mul,Complex.conj_ofReal,mul_assoc,mul_comm (conj (F x)) (F x),Complex.mul_conj]
          rw[←Complex.ofReal_mul,Complex.normSq_eq_norm_sq,←Real.rpow_natCast]
          by_cases hz:F x=0
          · simp[hz,Real.zero_rpow (show Q≠0 by linarith)]
          · rw[←Real.rpow_add (norm_pos_iff.mpr hz),show Q-2+((2:ℕ):ℝ)=Q by norm_num]
        · simp[g,indicator_of_notMem hx]
      simp_rw[H]
      rw[show (∫x,(((S n).indicator (fun x=>‖F x‖^Q) x:ℝ):ℂ))=((∫x,(S n).indicator (fun x=>‖F x‖^Q) x:ℝ):ℂ) by exact integral_ofReal,integral_indicator (hS n),←ofReal_norm,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hA]
    have HH:=hPair J hJ T hT ht f g hg hgI hgIq
    change ‖∫x,conj (g x)*F x‖ₑ≤ENNReal.ofReal C*U^(2*v)*(∫⁻x,‖g x‖ₑ^q)^(1-v) at HH
    rw[hEval,hEval2] at HH
    have H: A≤C*U.toReal^(2*v)*A^(1-v):=by
      have Hfin:ENNReal.ofReal C*U^(2*v)*ENNReal.ofReal A^(1-v)≠⊤:=
        ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.rpow_ne_top_of_nonneg (by linarith) hU)) (ENNReal.rpow_ne_top_of_nonneg (by linarith) ENNReal.ofReal_ne_top)
      have HH' := ENNReal.toReal_mono Hfin HH
      rw[ENNReal.toReal_mul,ENNReal.toReal_mul,←ENNReal.toReal_rpow,←ENNReal.toReal_rpow,ENNReal.toReal_ofReal hC,ENNReal.toReal_ofReal hA] at HH'
      exact HH'
    have H':A≤(C+1)*A^(1/q)*(U.toReal^2)^(1/Q):=by
      rw[show 1/q=1-v by unfold q;field_simp,←Real.rpow_natCast,←Real.rpow_mul ENNReal.toReal_nonneg,show ((2:ℕ):ℝ)*(1/Q)=2*v by unfold Q;field_simp <;> norm_num]
      calc
        A≤C*U.toReal^(2*v)*A^(1-v):=H
        _≤(C+1)*U.toReal^(2*v)*A^(1-v):=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg ENNReal.toReal_nonneg _)) (Real.rpow_nonneg hA _)
        _=_:=by ring
    have HC:=diagonalDualPower_cancel hCon hA (by linarith : 0≤C+1) (by positivity : 0≤U.toReal^2) H'
    have HE:(∫⁻x in S n,‖F x‖ₑ^Q)=ENNReal.ofReal A:=by
      unfold A
      rw[ofReal_integral_eq_lintegral_ofReal (hnInt Q (by linarith)) (ae_of_all _ fun x=>Real.rpow_nonneg (norm_nonneg _) _)]
      apply lintegral_congr
      intro x
      rw[←ofReal_norm,ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by linarith)]
    rw[HE]
    have HCC:=ENNReal.ofReal_le_ofReal HC
    rw[ENNReal.ofReal_mul (Real.rpow_nonneg (by linarith : 0≤C+1) _),ENNReal.ofReal_pow ENNReal.toReal_nonneg,ENNReal.ofReal_toReal hU] at HCC
    exact HCC
  let f0:=fun x=>‖F x‖ₑ^Q
  have he:∀x,f0 x=⨆n,(S n).indicator f0 x:=by
    intro x
    obtain ⟨n,hn⟩:=hEx x
    apply le_antisymm
    · exact (show f0 x=(S n).indicator f0 x by rw[indicator_of_mem hn]).le.trans (le_iSup (fun n=>(S n).indicator f0 x) n)
    · exact iSup_le fun n=>indicator_le_self' (fun _ _=>zero_le) _
  change ∫⁻x,f0 x≤_
  simp_rw[he]
  rw[lintegral_iSup (fun n=>(hF.eNorm.pow_const Q).indicator (hS n)) (fun n m hnm=>indicator_le_indicator_of_subset (hMono hnm) (fun _=>zero_le))]
  apply iSup_le
  intro n
  rw[lintegral_indicator (hS n)]
  exact hPart n
end
end R532
