module
public import R532.ActualCFJLZBroadTimeShift

@[expose] public section
noncomputable section
namespace R532.CFJLZSelection
open Set Finset Filter MeasureTheory
open scoped Classical BigOperators ENNReal NNReal Topology

def ActualCenteredLevelBound (a Eexp γ b:ℝ)(Cphase Ctest:ℕ→ℝ)(c:ℝ):Prop:=
  ∀ᶠK:ℝ in atTop,∀o:Plane,o.2=0→∀(μ:Measure Plane)[IsFiniteMeasure μ],
    (∀x s,1≤s→μ.real (closedSquare x s)≤s)→
    ∀(φ:ℝ→ℝ)(h:ℝ→ℂ),Measurable φ→ActualCFJLZPhaseClass Cphase c φ→
    Measurable h→MemLp h 2 volume→(∫ξ,‖h ξ‖^2)≤1→(∀ᵐ ξ∂volume,ξ∈Icc (-a) a∨h ξ=0)→
    ∀(A:Set Plane),MeasurableSet A→A⊆actualBroadSet φ h (halfOpenSquare o (K^2)) K b γ Ctest→
    ∀lam:ℝ,K^(-5:ℝ)≤lam→K^(-5:ℝ)≤μ.real A→
    (∀z∈A,lam≤‖actualPhaseEvolution φ h (fun _=>1) z‖∧‖actualPhaseEvolution φ h (fun _=>1) z‖≤2*lam)→
    lam^2*(μ.real A)^(2/3:ℝ)≤K^Eexp

theorem cube_from_level {lam M K D:ℝ}(hK:0<K)(hlam:0≤lam)(hM:0≤M)
    (h:lam^2*M^(2/3:ℝ)≤K^D):lam^3*M≤K^(3*D/2):=by
  have H:=Real.rpow_le_rpow (mul_nonneg (sq_nonneg lam) (Real.rpow_nonneg hM _)) h (by norm_num:(0:ℝ)≤3/2)
  rw [Real.mul_rpow (sq_nonneg lam) (Real.rpow_nonneg hM _),←Real.rpow_natCast_mul hlam,←Real.rpow_mul hM,
    ←Real.rpow_mul hK.le,show D*(3/2)=3*D/2 by ring] at H
  norm_num at H
  exact H

theorem broadLevel_sum (a D c₀ γ b:ℝ)(ha:a<5/4)(hD:2*c₀≤D)(hc₀:0<c₀)
    (Cphase Ctest:ℕ→ℝ)(c:ℝ)(hCT:∀j,0≤Ctest j)
    (hLevel:ActualCenteredLevelBound a (D-2*c₀) γ b Cphase Ctest c):
    ∃Cb>0,ActualCenteredUnitBroadBound a (D-c₀) γ b Cb Cphase Ctest c:=by
  have hEvt:∀ᶠK:ℝ in atTop,
      (2+8*(1+5*Real.log K/Real.log 2))≤K^(3*c₀/2):=by
    have hLog:=eventual_log_power_lt_rpow (10+40/Real.log 2) 1 (3*c₀/2) (by positivity)
    filter_upwards [hLog,eventually_ge_atTop (Real.exp 1)] with K hLog hK
    have hLK:1≤Real.log K:=by rw [←Real.log_exp 1];exact Real.log_le_log (Real.exp_pos _) hK
    rw [Real.rpow_one] at hLog
    have H:(2+8*(1+5*Real.log K/Real.log 2))≤(10+40/Real.log 2)*Real.log K:=by
      ring_nf
      linarith
    exact H.trans hLog.le
  obtain ⟨K₀,hK₀⟩:=eventually_atTop.1 (hLevel.and hEvt)
  let Cb:=max 1 ((max 2 K₀)^2)
  have hCb:0<Cb:=(by norm_num:0<(1:ℝ)).trans_le (le_max_left _ _)
  refine ⟨Cb,hCb,?_⟩
  intro K hK o ho μ _ hMu φ h hφM hφ hh hLp hEn hSupp
  let Ω:=actualBroadSet φ h (halfOpenSquare o (K^2)) K b γ Ctest
  let amp:=fun z=>‖actualPhaseEvolution φ h (fun _=>1) z‖
  let F:=fun z=>amp z^3
  have hAmp:∀z,amp z≤1:=actualPhaseEvolution_unit_bound φ h hφM hh hLp hEn a ha hSupp
  have hAmp0:∀z,0≤amp z:=fun z=>norm_nonneg _
  have hF0:∀z,0≤F z:=fun z=>pow_nonneg (norm_nonneg _) _
  have hInt:=compact_frequency_integrable h hLp hSupp
  have hCon:=actualPhaseEvolution_continuous φ h hφM hh hInt (fun _=>1) measurable_const (D:=1) (by norm_num) (by simp)
  have hΩ:MeasurableSet Ω:=actualBroadSet_measurable φ h hφM hh hInt _ (halfOpenSquare_measurable o (K^2)) _ _ _ _ hCT
  have hI:Integrable F μ:=actualPhaseEvolution_cube_integrable φ h hφM hh hInt μ
  have hK0':0<K:=by linarith
  have hMass:=closedSquare_measure_bound μ hMu Ω o K (by linarith) (fun _ hz=>hz.1)
  by_cases hSmall:K<K₀
  · have hBase:=actual_unit_broad_base a γ b ha Cphase Ctest c hCT K hK o μ hMu φ h hφM hφ hh hLp hEn hSupp
    change _≤1*K^2 at hBase
    apply hBase.trans
    have H:K^2≤(max 2 K₀)^2:=pow_le_pow_left₀ hK0'.le (hSmall.le.trans (le_max_right _ _)) _
    have hC:1≤K^(D-c₀):=Real.one_le_rpow (by linarith) (by linarith)
    calc
      _≤Cb:=by rw [one_mul,Real.rpow_two];exact H.trans (le_max_right 1 _)
      _≤_:=le_mul_of_one_le_right hCb.le hC
  · have hAll:=hK₀ K (le_of_not_gt hSmall)
    let q:=K^(-5:ℝ)
    have hq:0<q:=Real.rpow_pos_of_pos hK0' _
    have hK5:2≤K^5:=by nlinarith [pow_le_pow_left₀ (by norm_num:0≤(2:ℝ)) hK 5]
    obtain ⟨n,hn,hn'⟩:=exists_selection_depth (K^5) hK5 2 (by norm_num)
    let J:=n+1
    let lam:=fun j:ℕ=>q*(2:ℝ)^j
    let U:=Ω∩{z|amp z<q}
    let A:=fun j:ℕ=>Ω∩{z|lam j≤amp z∧amp z<2*lam j}
    have hU:MeasurableSet U:=hΩ.inter (measurableSet_lt hCon.norm.measurable measurable_const)
    have hA:∀j,MeasurableSet (A j):=fun j=>hΩ.inter ((measurableSet_le measurable_const hCon.norm.measurable).inter (measurableSet_lt hCon.norm.measurable measurable_const))
    have hUpper:∀z,amp z<q*2^J:=by
      intro z
      have h:=mul_lt_mul_of_pos_left hn' hq
      have he:q*K^5=1:=by unfold q;rw [←Real.rpow_natCast,←Real.rpow_add hK0'];norm_num
      rw [he] at h
      exact (hAmp z).trans_lt h
    have hCover:∀z∈Ω,z∈U∨∃j∈Finset.range J,z∈A j:=by
      intro z hz
      by_cases hlt:amp z<q
      · exact Or.inl ⟨hz,hlt⟩
      · obtain ⟨j,hj,hlo,hhi⟩:=dyadic_bin_exists hq (le_of_not_gt hlt) J (hUpper z)
        exact Or.inr ⟨j,Finset.mem_range.mpr hj,hz,hlo,by unfold lam;rw [pow_succ] at hhi; linarith⟩
    have hIntPoint:∀z, Ω.indicator F z≤U.indicator F z+∑j∈Finset.range J,(A j).indicator F z:=by
      intro z
      by_cases hz:z∈Ω
      · rw [indicator_of_mem hz]
        rcases hCover z hz with hu|⟨j,hj,hj'⟩
        · rw [indicator_of_mem hu]
          exact le_add_of_nonneg_right (Finset.sum_nonneg (fun i _=>indicator_nonneg (fun x _=>hF0 x) _))
        · have H:F z≤∑i∈Finset.range J,(A i).indicator F z:=by
            rw [←indicator_of_mem hj' F]
            exact Finset.single_le_sum (fun i _=>indicator_nonneg (fun x _=>hF0 x) _) hj
          exact H.trans (le_add_of_nonneg_left (indicator_nonneg (fun x _=>hF0 x) _))
      · rw [indicator_of_notMem hz]
        exact add_nonneg (indicator_nonneg (fun x _=>hF0 x) _) (Finset.sum_nonneg (fun i _=>indicator_nonneg (fun x _=>hF0 x) _))
    have hSum:(∫z in Ω,F z∂μ)≤(∫z in U,F z∂μ)+∑j∈Finset.range J,∫z in A j,F z∂μ:=by
      rw [←integral_indicator hΩ,←integral_indicator hU]
      simp_rw [←integral_indicator (hA _)]
      rw [←integral_finsetSum _ (fun i _=>hI.indicator (hA i)),←integral_add (hI.indicator hU) (integrable_finsetSum _ (fun i _=>hI.indicator (hA i)))]
      exact integral_mono (hI.indicator hΩ) ((hI.indicator hU).add (integrable_finsetSum _ (fun i _=>hI.indicator (hA i)))) hIntPoint
    have hUbound:(∫z in U,F z∂μ)≤1:=by
      have h1: (∫z in U,F z∂μ)≤q^3*μ.real U:=by
        calc
          _≤∫z in U,q^3∂μ:=setIntegral_mono_on hI.integrableOn (integrable_const _) hU
            (fun z hz=>pow_le_pow_left₀ (hAmp0 z) hz.2.le _)
          _=_:=by simp [Measure.real,smul_eq_mul,mul_comm]
      have hMassU:= (measureReal_mono (show U⊆Ω from inter_subset_left)).trans hMass
      calc
        _≤q^3*K^2:=h1.trans (mul_le_mul_of_nonneg_left hMassU (pow_nonneg hq.le _))
        _=K^(-13:ℝ):=by unfold q;rw [←Real.rpow_mul_natCast hK0'.le,←Real.rpow_natCast,←Real.rpow_add hK0'];norm_num
        _≤1:=Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
    have hRow:∀j∈Finset.range J,(∫z in A j,F z∂μ)≤8*K^(3*(D-2*c₀)/2):=by
      intro j hj
      have hL:0≤lam j:=by unfold lam;positivity
      have hL':q≤lam j:=by unfold lam;exact le_mul_of_one_le_right hq.le (one_le_pow₀ (by norm_num))
      by_cases hM:μ.real (A j)<q
      · have H:(∫z in A j,F z∂μ)≤μ.real (A j):=by
          calc
            _≤∫z in A j,(1:ℝ)∂μ:=integral_mono hI.integrableOn (integrable_const _) (fun z=>by simpa using pow_le_pow_left₀ (hAmp0 z) (hAmp z) 3)
            _=_:=by simp [Measure.real]
        have hQ:q≤1:=Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
        have hPow:1≤K^(3*(D-2*c₀)/2):=Real.one_le_rpow (by linarith) (by linarith)
        exact H.trans (hM.le.trans (hQ.trans (by linarith)))
      · have H:=hAll.1 o ho μ hMu φ h hφM hφ hh hLp hEn hSupp (A j) (hA j) inter_subset_left (lam j) hL' (le_of_not_gt hM)
          (fun z hz=>⟨hz.2.1,hz.2.2.le⟩)
        have hCube:=cube_from_level hK0' hL measureReal_nonneg H
        calc
          _≤∫z in A j,(2*lam j)^3∂μ:=setIntegral_mono_on hI.integrableOn (integrable_const _) (hA j)
            (fun z hz=>pow_le_pow_left₀ (hAmp0 z) hz.2.2.le _)
          _=8*(lam j^3*μ.real (A j)):=by simp [Measure.real,smul_eq_mul];ring
          _≤_:=mul_le_mul_of_nonneg_left hCube (by norm_num)
    have hJ:(J:ℝ)≤1+5*Real.log K/Real.log 2:=by
      have H:=Real.log_le_log (by positivity:(0:ℝ)<(2:ℝ)^n) (show (2:ℝ)^n≤K^5 from hn)
      rw [Real.log_pow,Real.log_pow] at H
      norm_num at H
      have H':(n:ℝ)≤5*Real.log K/Real.log 2:=(le_div_iff₀ (Real.log_pos (by norm_num))).mpr (by linarith)
      unfold J;push_cast;linarith
    have hP:1≤K^(3*(D-2*c₀)/2):=Real.one_le_rpow (by linarith) (by linarith)
    have hTot: (∫z in Ω,F z∂μ)≤K^(3*(D-c₀)/2):=by
      calc
        _≤1+∑j∈Finset.range J,8*K^(3*(D-2*c₀)/2):=hSum.trans (add_le_add hUbound (Finset.sum_le_sum hRow))
        _=1+(J:ℝ)*(8*K^(3*(D-2*c₀)/2)):=by simp
        _≤(2+8*(1+5*Real.log K/Real.log 2))*K^(3*(D-2*c₀)/2):=by nlinarith only [hP,mul_le_mul_of_nonneg_right hJ (show 0≤8*K^(3*(D-2*c₀)/2) by positivity)]
        _≤K^(3*c₀/2)*K^(3*(D-2*c₀)/2):=mul_le_mul_of_nonneg_right hAll.2 (Real.rpow_nonneg hK0'.le _)
        _=_:=by rw [←Real.rpow_add hK0'];congr 1;ring
    have H:=Real.rpow_le_rpow (integral_nonneg hF0) hTot (by norm_num:(0:ℝ)≤2/3)
    rw [←Real.rpow_mul hK0'.le,show 3*(D-c₀)/2*(2/3)=D-c₀ by ring] at H
    exact H.trans (le_mul_of_one_le_left (Real.rpow_nonneg hK0'.le _) (le_max_left _ _))

end R532.CFJLZSelection
