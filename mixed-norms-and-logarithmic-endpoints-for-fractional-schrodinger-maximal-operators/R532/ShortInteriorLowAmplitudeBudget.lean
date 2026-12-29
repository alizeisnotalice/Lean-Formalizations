module
public import R532.ShortInteriorLowAmplitude

@[expose] public section
namespace R532
open MeasureTheory Set Filter
open scoped Classical ENNReal Topology ContDiff Interval
noncomputable section
set_option maxHeartbeats 4000000

theorem shortInteriorLowAmplitude_budget {α:ℝ}(hα:0<α)(s γ:ℝ):∃C>0,∀ᶠ A:ℝ in atTop,1≤A ∧
    (∀u∈Ioo 0 (2*A+1),u≤2*A→shortInteriorLowAmplitude α s γ u≤C*shortInteriorLowBudget (α-s) γ A) ∧
    (∀u>0,u* |deriv (shortInteriorLowAmplitude α s γ) u|≤C*shortInteriorLowAmplitude α s γ u) ∧
    IntegrableOn (fun u=>u* |deriv (deriv (shortInteriorLowAmplitude α s γ)) u|) (Ioc 0 (2*A)) ∧
    (∫u in Ioc 0 (2*A),u* |deriv (deriv (shortInteriorLowAmplitude α s γ)) u|)≤C*shortInteriorLowBudget (α-s) γ A:=by
  obtain ⟨K,hK,hJets⟩:=shortInteriorLowAmplitude_jets α s γ
  obtain ⟨B,hB,hBnd⟩:=shortInteriorBesselCorrection_bounds s 0
  obtain ⟨V,hV,hVnd⟩:=shortInteriorLowPower_variation (α-s) γ
  let f:=shortInteriorLowAmplitude α s γ
  let v:=shortInteriorLowPower (α-s) γ
  let b:=shortInteriorBesselCorrection s 0 1
  have hfs:=shortInteriorLowAmplitude_smooth α s γ
  have hv:=shortInteriorLowPower_smooth (α-s) γ
  have hb:=shortInteriorBesselCorrection_smooth s 0 1
  have hfd:ContDiffOn ℝ ∞ (deriv f) (Ioi 0):=hfs.deriv_of_isOpen isOpen_Ioi (by simp)
  have hfdd:ContDiffOn ℝ ∞ (deriv (deriv f)) (Ioi 0):=hfd.deriv_of_isOpen isOpen_Ioi (by simp)
  have hDD:=hfdd.continuousOn
  obtain ⟨M,hM⟩:=isCompact_Icc.bddAbove_image (K:=Icc 0 1) (f:=shortInteriorWeight s γ) (shortInteriorWeight_smooth s γ).continuous.continuousOn
  let L:=max 1 M
  have hL:0<L:=zero_lt_one.trans_le (le_max_left _ _)
  let C:=1+K+L+B*V+K*L/α+6*B*V
  have hC:0<C:=by unfold C;positivity
  refine ⟨C,hC,?_⟩
  filter_upwards [hVnd] with A hA
  obtain ⟨hA1,hSup,hV1,hV2⟩:=hA
  let P:=shortInteriorLowBudget (α-s) γ A
  have hP:1≤P:=le_max_left _ _
  have hP0:0≤P:=zero_le_one.trans hP
  have hA0:0<A:=by linarith
  have hSmall:∀u∈Ioc (0:ℝ) 1,f u≤L*u^α:=by
    intro u hu
    have H:shortInteriorWeight s γ u≤L:=(hM (mem_image_of_mem _ (show u∈Icc 0 1 from ⟨hu.1.le,hu.2⟩))).trans (le_max_right _ _)
    unfold f shortInteriorLowAmplitude
    exact (mul_le_mul_of_nonneg_left H (Real.rpow_nonneg hu.1.le _)).trans_eq (mul_comm _ _)
  have hSmallI:IntegrableOn (fun u:ℝ=>K*L*u^(α-1)) (Ioc 0 1):=by
    rw [←intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num:0≤(1:ℝ))]
    exact (intervalIntegral.intervalIntegrable_rpow' (by linarith: -1<α-1)).const_mul _
  have hIntSmall:(∫u in Ioc 0 1,K*L*u^(α-1))=K*L/α:=by
    rw [integral_const_mul,←intervalIntegral.integral_of_le (by norm_num:0≤(1:ℝ)),integral_rpow (Or.inl (by linarith : -1<α-1)),show α-1+1=α by ring,Real.one_rpow,Real.zero_rpow hα.ne',sub_zero,div_eq_mul_inv]
    ring
  have hSmallPoint:∀u∈Ioc (0:ℝ) 1,u* |deriv (deriv f) u|≤K*L*u^(α-1):=by
    intro u hu
    have H: u^2* |deriv (deriv f) u|≤K*(L*u^α):=(hJets u hu.1).2.trans (mul_le_mul_of_nonneg_left (hSmall u hu) hK.le)
    rw [Real.rpow_sub hu.1,Real.rpow_one,←mul_div_assoc]
    exact (le_div_iff₀ hu.1).2 (by nlinarith)
  have hMeas: AEStronglyMeasurable (fun u:ℝ=>u* |deriv (deriv f) u|) (volume.restrict (Ioc 0 1)):=by
    have H:ContinuousOn (fun u=>u* |deriv (deriv f) u|) (Ioc 0 1):=continuous_id.continuousOn.mul ((hDD.mono (fun u (hu:u∈Ioc (0:ℝ) 1)=>hu.1)).abs)
    exact H.aestronglyMeasurable measurableSet_Ioc
  have hSI:IntegrableOn (fun u=>u* |deriv (deriv f) u|) (Ioc 0 1):=by
    refine hSmallI.mono' hMeas ?_
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioc] with u hu
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hu.1.le (abs_nonneg _))];exact hSmallPoint u hu
  have hSInt:(∫u in Ioc 0 1,u* |deriv (deriv f) u|)≤K*L/α:=by
    refine (integral_mono_of_nonneg (μ:=volume.restrict (Ioc 0 1)) (by filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioc] with u hu;exact mul_nonneg hu.1.le (abs_nonneg _)) hSmallI (by filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioc] with u hu;exact hSmallPoint u hu)).trans_eq hIntSmall
  have hBigPoint:∀u∈Icc 1 (2*A),u* |deriv (deriv f) u|≤B*(u* |deriv (deriv v) u|)+2*B* |deriv v u|+3*B*V*P*u^(-2:ℝ):=by
    intro u hu
    have hu0:0<u:=by linarith [hu.1]
    have H:f=ᶠ[𝓝 u] fun u=>b u*v u:=(eventually_gt_nhds hu0).mono (fun u hu=>shortInteriorLowAmplitude_eq α s γ hu)
    rw [H.deriv.deriv_eq,shortInterior_product_deriv2 hb hv hu0]
    have hB0:=hBnd 1 le_rfl u hu.1
    have hInv:u⁻¹≤1:=(inv_le_one₀ hu0).2 hu.1
    have hB1:u* |deriv b u|≤B:=by
      refine (mul_le_mul_of_nonneg_left hB0.2.1 hu0.le).trans ?_
      rw [show u*(B*u⁻¹^2)=B*u⁻¹ by field_simp]
      exact mul_le_of_le_one_right hB.le hInv
    have hB2:u* |deriv (deriv b) u|≤3*B*u^(-2:ℝ):=by
      refine (mul_le_mul_of_nonneg_left hB0.2.2 hu0.le).trans_eq ?_
      rw [Real.rpow_neg hu0.le,Real.rpow_two];field_simp
    have hV0:0<v u:=shortInteriorLowPower_pos hu0 _ _
    have hVU:v u≤V*P:=hSup u hu
    refine (mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)) hu0.le).trans ?_
    rw [abs_mul,abs_mul,abs_mul,abs_mul,abs_of_pos hV0,abs_of_nonneg (by norm_num:0≤(2:ℝ))]
    calc
      _=(u* |deriv (deriv b) u|)*v u+2*(u* |deriv b u|)* |deriv v u|+|b u| *(u* |deriv (deriv v) u|):=by ring
      _≤(3*B*u^(-2:ℝ))*(V*P)+2*B* |deriv v u|+B*(u* |deriv (deriv v) u|):=by gcongr;exact hB0.1
      _=_:=by ring
  have hBigI:IntegrableOn (fun u=>u* |deriv (deriv f) u|) (Icc 1 (2*A)):=
    ((continuous_id.continuousOn.mul (hDD.mono (fun u (hu:u∈Icc (1:ℝ) (2*A))=>show 0<u from zero_lt_one.trans_le hu.1)).abs)).integrableOn_compact isCompact_Icc
  have hVd:ContDiffOn ℝ ∞ (deriv v) (Ioi 0):=hv.deriv_of_isOpen isOpen_Ioi (by simp)
  have hVdd:ContDiffOn ℝ ∞ (deriv (deriv v)) (Ioi 0):=hVd.deriv_of_isOpen isOpen_Ioi (by simp)
  have hBInt:(∫u in Icc 1 (2*A),u* |deriv (deriv f) u|)≤6*B*V*P:=by
    let J:=Icc (1:ℝ) (2*A)
    have h1:IntegrableOn (fun u=>u* |deriv (deriv v) u|) J:= (continuous_id.continuousOn.mul ((hVdd.continuousOn.mono (fun u (hu:u∈Icc (1:ℝ) (2*A))=>show 0<u from zero_lt_one.trans_le hu.1)).abs)).integrableOn_compact isCompact_Icc
    have h2:IntegrableOn (fun u=>|deriv v u|) J:=(hVd.continuousOn.mono (fun u (hu:u∈Icc (1:ℝ) (2*A))=>show 0<u from zero_lt_one.trans_le hu.1)).abs.integrableOn_compact isCompact_Icc
    have h3:IntegrableOn (fun u:ℝ=>u^(-2:ℝ)) J:= (integrableOn_Ioi_rpow_of_lt (by norm_num:-2<(-1:ℝ)) (by norm_num:0<(1/2:ℝ))).mono_set (fun u (hu:u∈J)=>show (1/2:ℝ)<u from lt_of_lt_of_le (by norm_num) hu.1)
    have hI:IntegrableOn (fun u=>B*(u* |deriv (deriv v) u|)+2*B* |deriv v u|+3*B*V*P*u^(-2:ℝ)) J:=((h1.const_mul _).add (h2.const_mul _)).add (h3.const_mul _)
    have H:=integral_mono_of_nonneg (μ:=volume.restrict J) (f:=fun u=>u* |deriv (deriv f) u|) (g:=fun u=>B*(u* |deriv (deriv v) u|)+2*B* |deriv v u|+3*B*V*P*u^(-2:ℝ))
      (by filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Icc] with u hu;exact mul_nonneg (zero_le_one.trans hu.1) (abs_nonneg _)) hI (by filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Icc] with u hu;exact hBigPoint u hu)
    have E1:=integral_add' ((h1.const_mul B).add (h2.const_mul (2*B))) (h3.const_mul (3*B*V*P))
    change (∫u in J,B*(u* |deriv (deriv v) u|)+2*B* |deriv v u|+3*B*V*P*u^(-2:ℝ))=
      (∫u in J,B*(u* |deriv (deriv v) u|)+2*B* |deriv v u|)+(∫u in J,3*B*V*P*u^(-2:ℝ)) at E1
    have E2:=integral_add' (h1.const_mul B) (h2.const_mul (2*B))
    change (∫u in J,B*(u* |deriv (deriv v) u|)+2*B* |deriv v u|)=(∫u in J,B*(u* |deriv (deriv v) u|))+(∫u in J,2*B* |deriv v u|) at E2
    rw [E1,E2,integral_const_mul,integral_const_mul,integral_const_mul] at H
    have h3I:(∫u in J,u^(-2:ℝ))≤1:=by
      rw [show J=Icc 1 (2*A) from rfl,integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le (by linarith:1≤2*A),integral_rpow (Or.inr ⟨by norm_num,by rw [uIcc_of_le (by linarith:1≤2*A)];simp⟩)]
      norm_num
      linarith [Real.rpow_nonneg (show 0≤2*A by positivity) (-1)]
    refine H.trans ?_
    calc
      _≤B*(V*P)+2*B*(V*P)+3*B*V*P*1:=by gcongr
      _=_:=by ring
  have hBoth:Ioc 0 (2*A)=Ioc 0 1∪Ioc 1 (2*A):=by
    ext u;simp only [mem_Ioc,mem_union];constructor
    · intro h;rcases le_or_gt u 1 with hu|hu;exact Or.inl ⟨h.1,hu⟩;exact Or.inr ⟨hu,h.2⟩
    · rintro (⟨h1,h2⟩|⟨h1,h2⟩);exact ⟨h1,h2.trans (by linarith)⟩;exact ⟨zero_lt_one.trans h1,h2⟩
  have hBI':IntegrableOn (fun u=>u* |deriv (deriv f) u|) (Ioc 1 (2*A)):=hBigI.mono_set Ioc_subset_Icc_self
  have hDisj:Disjoint (Ioc (0:ℝ) 1) (Ioc 1 (2*A)):=by rw [Set.disjoint_left];intro u h1 h2;exact (not_lt_of_ge h1.2) h2.1
  have hTotal:IntegrableOn (fun u=>u* |deriv (deriv f) u|) (Ioc 0 (2*A)):=hBoth ▸ (hSI.union hBI')
  have hInt:(∫u in Ioc 0 (2*A),u* |deriv (deriv f) u|)≤K*L/α+6*B*V*P:=by
    rw [hBoth,setIntegral_union hDisj measurableSet_Ioc hSI hBI']
    refine add_le_add hSInt ?_
    rw [←integral_Icc_eq_integral_Ioc]
    exact hBInt
  change 1≤A ∧ (∀u∈Ioo 0 (2*A+1),u≤2*A→f u≤C*P) ∧ (∀u>0,u* |deriv f u|≤C*f u) ∧ _
  have hCV:B*V≤C:=by unfold C;linarith [show 0≤K*L/α by positivity,show 0≤6*B*V by positivity]
  have hCL:L≤C:=by unfold C;linarith [show 0≤K*L/α by positivity,show 0≤B*V by positivity,show 0≤6*B*V by positivity]
  have hCK:K≤C:=by unfold C;linarith [show 0≤K*L/α by positivity,show 0≤B*V by positivity,show 0≤6*B*V by positivity]
  refine ⟨hA1,?_,?_,hTotal,hInt.trans ?_⟩
  · intro u hu huA
    rcases le_total u 1 with hh|hh
    · exact (hSmall u ⟨hu.1,hh⟩).trans ((mul_le_of_le_one_right hL.le (Real.rpow_le_one hu.1.le hh hα.le)).trans (by nlinarith))
    · change shortInteriorLowAmplitude α s γ u≤C*P
      rw [shortInteriorLowAmplitude_eq α s γ hu.1]
      exact (mul_le_mul ((le_abs_self _).trans (hBnd 1 le_rfl u hh).1) (hSup u ⟨hh,huA⟩) (shortInteriorLowPower_pos hu.1 _ _).le hB.le).trans (by rw [←mul_assoc];exact mul_le_mul_of_nonneg_right hCV hP0)
  · intro u hu;exact (hJets u hu).1.trans (mul_le_mul_of_nonneg_right hCK (shortInteriorLowAmplitude_pos hu _ _ _).le)
  · unfold C
    nlinarith [mul_nonneg (show 0≤K*L/α by positivity) (show 0≤P-1 by linarith),mul_nonneg (show 0≤B*V by positivity) hP0]

end
end R532
