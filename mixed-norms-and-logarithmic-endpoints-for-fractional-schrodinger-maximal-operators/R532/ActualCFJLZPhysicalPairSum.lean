module
public import R532.ActualCFJLZPhysicalProjectionHalf
public import R532.ActualCFJLZProp26EnergyClose

@[expose] public section
noncomputable section
namespace R532.CFJLZSelection
open Set Finset Filter MeasureTheory
open scoped Classical BigOperators ENNReal NNReal Topology

theorem physicalIntervalAmplitude_measurable (φ:ℝ→ℝ)(h:ℝ→ℂ)(hφ:Measurable φ)(hh:Measurable h)(p q:ℝ):
    Measurable (fun z=>physicalIntervalAmplitude φ h z p q):=
  (measurable_frequencyIntegral _ (physicalPhaseDensity_measurable φ h hφ hh) _).norm

/-- Actual integral lower and upper on precisely the selected and
retained common-length pairs, with the original global frequency
energy sum. The two scale constants are independent of K. -/
theorem actual_selected_pairs_energy_sum (a D γ b e Cd Cb:ℝ)
    (ha:1<a)(hD:0≤D)(hγ:0<γ)(hγ':γ<79)(hb:0<b)(he:0<e)(he1:e≤1)(hCd:0≤Cd)(hCb:0≤Cb)
    (Cphase Ctest:ℕ→ℝ)(c:ℝ)(hCphase:∀j,0≤Cphase j)(hCtest:∀j,0≤Ctest j)
    (hC₀:9*Cphase 2/2≤Cphase 0)(hC₁:3*Cphase 2≤Cphase 1)
    (hBroad:ActualBroadBound a D γ b Cb Cphase Ctest c):
    ∃C:ℝ,0≤C∧∀ᶠK:ℝ in atTop,∀(T:BetaFrequencyTree)
      (μ:Measure Plane)[IsFiniteMeasure μ](F:Finset FrequencyNode)(g:GroupIndex)
      (hF:∀I∈F,I.1=g.1∧I.2%25=g.2.2)(n:ℕ)
      (P:Finset (FrequencyNode×ℕ))(hP:P⊆selectedPairRoster F n)
      (B:Set Plane)(G:Plane→Finset FrequencyNode)(code:FrequencyNode→Plane→ℕ)
      (hB:MeasurableSet B)(hGM:∀I,MeasurableSet {z|I∈G z})(hCode:∀I,Measurable (code I))
      (φ:ℝ→ℝ)(hφM:Measurable φ)(hφ:ActualCFJLZPhaseClass Cphase c φ)
      (h:ℝ→ℂ)(hh:Measurable h)(hLp:MemLp h 2 volume)(hEn:(∫ξ,‖h ξ‖^2)≤1)
      (S B₁ B₂ a₁ R₀:ℝ)(hS:S=min (1/(12/(T.scale g.1*(2:ℝ)^n))) K)(hS8:8≤S)
      (hB₁:0<B₁)(hB₂:0≤B₂)(ha₁:K^(-20:ℝ)≤a₁)(hR₀:0≤R₀)
      (hν:∀i∈P,|T.plusMidpoint n i|≤2)
      (hBound:∀z∈B,|z.1|≤R₀∧|z.2|≤K^2)
      (hLow:∀i∈P,∀z∈selectedPairSets B G code n i,
        a₁*K^(-e)≤physicalIntervalAmplitude φ h z (T.plusCellLo i.1 n i.2) (T.plusCellHi i.1 n i.2))
      (hMax:∀i∈P,∀z∈selectedPairSets B G code n i,∀p' q',
         T.plusCellLo i.1 n i.2≤p'→p'≤q'→q'≤T.plusCellHi i.1 n i.2→
          physicalIntervalAmplitude φ h z p' q'≤Cd*(q'-p')^(4*γ)*
            physicalIntervalAmplitude φ h z (T.plusCellLo i.1 n i.2) (T.plusCellHi i.1 n i.2)/
              (T.plusCellHi i.1 n i.2-T.plusCellLo i.1 n i.2)^(4*γ))
      (N:ℕ)(hN:2*(K/S)^2≤(2:ℝ)^N),
      let E:=selectedPairSets B G code n
      let R:=fun i=>projectionRetained (μ.restrict (E i)) (deriv φ (T.plusMidpoint n i)) S (2*(K/S)^2) B₁ B₂ N (E i)
      (∑i∈P,μ.real (R i))*(a₁*K^(-e))^2 ≤
        C*K^e*(K/S)^D*B₁^(2/3:ℝ)*B₂^(1/3:ℝ)*S⁻¹:=by
  obtain ⟨C,hC,hEvent⟩:=actual_dyadic_pair_energy a D γ b e Cd Cb ha hD hγ hγ' hb he hCd hCb Cphase Ctest c hCphase hCtest hC₀ hC₁ hBroad
  refine ⟨C,hC,?_⟩
  filter_upwards [hEvent,eventually_ge_atTop (1:ℝ)] with K hEvent hK T μ _ F g hF n P hP B G code hB hGM hCode φ hφM hφ h hh hLp hEn S B₁ B₂ a₁ R₀ hS hS8 hB₁ hB₂ ha₁ hR₀ hν hBound hLow hMax N hN
  dsimp
  let E:=selectedPairSets B G code n
  let R:=fun i=>projectionRetained (μ.restrict (E i)) (deriv φ (T.plusMidpoint n i)) S (2*(K/S)^2) B₁ B₂ N (E i)
  let A:=fun (i:FrequencyNode×ℕ) (z:Plane)=>physicalIntervalAmplitude φ h z (T.plusCellLo i.1 n i.2) (T.plusCellHi i.1 n i.2)
  let C':=C*K^e*(K/S)^D*B₁^(2/3:ℝ)*B₂^(1/3:ℝ)*S⁻¹
  have hS0:0<S:=by linarith
  have hK0:0<K:=by linarith
  have ha₁0:0<a₁:=(Real.rpow_pos_of_pos hK0 _).trans_le ha₁
  have hSK:S≤K:=by rw [hS];exact min_le_right _ _
  have hk:1≤K/S:=(le_div_iff₀ hS0).mpr (by simpa using hSK)
  have hR:1≤2*(K/S)^2:=by nlinarith
  have hEM:∀i,MeasurableSet (E i):=fun i=>selectedPairSets_measurable B hB G hGM code hCode n i
  have hRM:∀i,MeasurableSet (R i):=fun i=>projectionRetained_measurable _ _ _ _ _ _ _ _ (hEM i)
  have hRE:∀i,R i⊆E i:=fun i=>inter_subset_left
  have hMin:K^(-21:ℝ)≤a₁*K^(-e):=by
    rw [show (-21:ℝ)=-20+(-1) by norm_num,Real.rpow_add hK0]
    exact mul_le_mul ha₁ (Real.rpow_le_rpow_of_exponent_le hK (by linarith)) (Real.rpow_nonneg hK0.le _) ha₁0.le
  have hEnds (i)(hi:i∈P):
      T.plusCellLo i.1 n i.2<T.plusCellHi i.1 n i.2:=
    (T.plusCell_endpoints i.1 n i.2 (Finset.mem_range.mp (Finset.mem_product.mp (hP hi)).2)).2.1
  have hEnP:∀i∈P, (∫ξ in T.plusCell i.1 n i.2,‖h ξ‖^2)≥0:=fun i _=>integral_nonneg (fun _=>sq_nonneg _)
  have hSumEn:∑i∈P,∫ξ in T.plusCell i.1 n i.2,‖h ξ‖^2≤1:=
    (Finset.sum_le_sum_of_subset_of_nonneg hP (fun _ _ _=>integral_nonneg (fun _=>sq_nonneg _))).trans
      (selected_common_length_energy T F g hF n h hLp hEn)
  have hUpper:∀i∈P,(∫z in R i,(A i z)^2 ∂μ)≤C'*(∫ξ in T.plusCell i.1 n i.2,‖h ξ‖^2):=by
    intro i hi
    let p:=T.plusCellLo i.1 n i.2
    let q:=T.plusCellHi i.1 n i.2
    let v:=deriv φ (T.plusMidpoint n i)
    have hpq:p<q:=hEnds i hi
    have hW:q-p=12/(T.scale g.1*(2:ℝ)^n):=by
      unfold p q
      rw [T.plusCell_width,(hF _ (Finset.mem_product.mp (hP hi)).1).1]
    have hS':S=min (1/(q-p)) K:=by rw [hW];exact hS
    have hV:|v|≤Cphase 1:=phase_class_slope_upper hφ (hν i hi)
    let Rb:=(R₀+Cphase 1*K^2)/S
    have hBound':∀z∈R i,|(projectionMap v S z).1|≤Rb∧|(projectionMap v S z).2|≤(K/S)^2:=by
      intro z hz
      have H:=hBound z (hRE _ hz).1
      constructor
      · unfold Rb projectionMap
        dsimp
        rw [abs_div,abs_of_pos hS0]
        apply div_le_div_of_nonneg_right _ hS0.le
        exact (abs_add_le _ _).trans (by rw [abs_mul];nlinarith only [H.1,H.2,hV,abs_nonneg v,mul_le_mul hV H.2 (abs_nonneg _) (hCphase 1)])
      · unfold projectionMap
        dsimp
        rw [abs_div,abs_of_nonneg (sq_nonneg S),div_pow]
        exact div_le_div_of_nonneg_right H.2 (sq_nonneg _)
    have H:=hEvent μ (E i) (R i) (hEM i) (hRM i) (hRE i) φ hφM hφ h hh hLp hEn p q hpq
      (T.plusMidpoint n i) rfl (hν i hi) S (K/S) Rb B₁ B₂ hS' hS8 rfl hB₁ hB₂
      (fun z hz=>projectionRetained_all_radii (μ.restrict (E i)) v hS0.le hR hB₁.le N hN (E i) hz)
      hBound' (fun z hz=>hMin.trans (hLow i hi z (hRE i hz))) (fun z hz=>hMax i hi z (hRE i hz))
    exact H
  have hLower:∀i∈P,μ.real (R i)*(a₁*K^(-e))^2≤∫z in R i,(A i z)^2∂μ:=by
    intro i hi
    have hMeas:Measurable (fun z=>(A i z)^2):=(physicalIntervalAmplitude_measurable φ h hφM hh _ _).pow_const 2
    have hAmp (z:Plane):A i z≤12:=by
      have hh':=T.plusCell_endpoints i.1 n i.2 (Finset.mem_range.mp (Finset.mem_product.mp (hP hi)).2)
      exact (actualIntervalSup_ge φ h hφM hh hLp (by norm_num:0≤(1:ℝ)) (by simpa using hEn)
        (T.plus_lt i.1).le hh'.1 hh'.2.1.le hh'.2.2 z).trans (T.intervalScore_upper φ h hφM hh hLp hEn i.1 z).2
    have hInt:Integrable (fun z=>(A i z)^2) μ:=(integrable_const (144:ℝ)).mono' hMeas.aestronglyMeasurable
      (ae_of_all _ fun z=>by rw [Real.norm_of_nonneg (sq_nonneg _)];exact (pow_le_pow_left₀ (norm_nonneg _) (hAmp z) 2).trans_eq (by norm_num))
    have H:=setIntegral_mono_on (integrable_const ((a₁*K^(-e))^2)).integrableOn hInt.integrableOn (hRM i)
      (fun z hz=>pow_le_pow_left₀ (by positivity) (hLow i hi z (hRE i hz)) 2)
    simpa [Measure.real,mul_comm] using H
  have hC':0≤C':=by unfold C';positivity
  calc
    _=∑i∈P,μ.real (R i)*(a₁*K^(-e))^2:=by rw [Finset.sum_mul]
    _≤∑i∈P,∫z in R i,(A i z)^2∂μ:=Finset.sum_le_sum hLower
    _≤∑i∈P,C'*(∫ξ in T.plusCell i.1 n i.2,‖h ξ‖^2):=Finset.sum_le_sum hUpper
    _=C'*(∑i∈P,∫ξ in T.plusCell i.1 n i.2,‖h ξ‖^2):=by rw [Finset.mul_sum]
    _≤C'*1:=mul_le_mul_of_nonneg_left hSumEn hC'
    _=_:=by unfold C';ring

end R532.CFJLZSelection
