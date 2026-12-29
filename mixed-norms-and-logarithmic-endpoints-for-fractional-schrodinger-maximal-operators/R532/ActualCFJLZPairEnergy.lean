module
public import R532.ActualCFJLZLocalValueComparison

@[expose] public section
noncomputable section
namespace R532.CFJLZSelection
open MeasureTheory Set Finset Filter
open scoped Classical BigOperators ENNReal NNReal Topology ContDiff FourierTransform
set_option maxHeartbeats 1000000

theorem projectionMeasure_ae_original (μ:Measure Plane)(E:Set Plane)(hE:MeasurableSet E)
    (v:ℝ){S:ℝ}(hS:0<S)(k:ℝ)(Q:GridIndex):
    ∀ᵐ z∂actualProjectionMeasure μ E v S k Q,
      z ∈ gridSquare (0,0) (k^2) Q∧projectionInverse v S z ∈ E:=by
  let U:=gridSquare (0,0) (k^2) Q∩projectionInverse v S ⁻¹' E
  have hU:MeasurableSet U:=(gridSquare_measurable _ _ _).inter ((projectionInverse_measurable _ _) hE)
  have h:∀ᵐ z∂actualProjectionMeasure μ E v S k Q,z ∈ U:=by
    rw [ae_iff]
    change actualProjectionMeasure μ E v S k Q Uᶜ=0
    rw [actualProjectionMeasure_apply μ E hE _ _ _ _ _ hU.compl]
    have H:E∩projectionMap v S ⁻¹' (gridSquare (0,0) (k^2) Q∩Uᶜ)=∅:=by
      ext x
      simp only [Set.mem_inter_iff,Set.mem_preimage,Set.mem_compl_iff,Set.mem_empty_iff_false]
      constructor
      · rintro ⟨hx,hQ,hn⟩
        exact hn ⟨hQ,by change projectionInverse v S (projectionMap v S x)∈E; rwa [(projectionMap_inverse v hS x).2]⟩
      · simp
    rw [H,measure_empty]
  exact h

theorem projectionMeasure_total_growth {μ:Measure Plane}[IsFiniteMeasure μ]
    (E:Set Plane)(hE:MeasurableSet E)(v S:ℝ){k A B:ℝ}(hk:1 ≤ k)(Q:GridIndex)
    (hGrowth:∀x r,1 ≤ r → (actualProjectionMeasure μ E v S k Q).real (closedSquare x r) ≤ A*min r (k^2))
    (hMass:(actualProjectionMeasure μ E v S k Q).real univ ≤ B):
    (actualProjectionMeasure μ E v S k Q).real univ ≤ min (A*k^2) B:=by
  apply le_min _ hMass
  have hQ:gridSquare (0,0) (k^2) Q⊆closedSquare (gridOrigin (0,0) (k^2) Q) (k^2):=fun z hz=>
    ⟨⟨hz.1.1,hz.1.2.le⟩,⟨hz.2.1,hz.2.2.le⟩⟩
  have hEq:(actualProjectionMeasure μ E v S k Q).real univ=
      (actualProjectionMeasure μ E v S k Q).real (closedSquare (gridOrigin (0,0) (k^2) Q) (k^2)):=by
    unfold Measure.real
    rw [actualProjectionMeasure_apply μ E hE _ _ _ _ _ MeasurableSet.univ,
      actualProjectionMeasure_apply μ E hE _ _ _ _ _ (closedSquare_measurable _ _),
      Set.inter_univ,inter_eq_self_of_subset_left hQ]
  rw [hEq]
  simpa only [min_self] using hGrowth (gridOrigin (0,0) (k^2) Q) (k^2) (one_le_pow₀ hk)

/-- One full physical selected pair, summed over the actual spatial tile
roster, with true B(D) on large k and the real compact-energy bound on
small k. The dyadic comparison is the previously proved r^(4γ) bound;
all localization, growth, overlap, measure partition and energy are exact. -/
theorem actual_selected_pair_energy (a D γ b e Craw Cb:ℝ)
    (ha:1<a)(hD:0 ≤ D)(hγ:0<γ)(hγ':γ<79)(hb:0<b)(he:0<e)(hRawC:0 ≤ Craw)(hCb:0 ≤ Cb)
    (Cphase Ctest:ℕ → ℝ)(c:ℝ)(hCphase:∀j,0 ≤ Cphase j)(hCtest:∀j,0 ≤ Ctest j)
    (hBroad:ActualBroadBound a D γ b Cb Cphase Ctest c):
    ∃C:ℝ,0 ≤ C∧∀ᶠK:ℝ in atTop,∀(μ:Measure Plane)[IsFiniteMeasure μ]
      (E R:Set Plane)(hE:MeasurableSet E)(hR:MeasurableSet R)(hRE:R⊆E)
      (v:ℝ)(S k R₀ B₁ B₂:ℝ)(hS:0<S)(hk:1 ≤ k)(hkK:k ≤ K)(hB₁:0<B₁)(hB₂:0 ≤ B₂)
      (hRet:∀z ∈ R,(∀r,1 ≤ r → r ≤ 2*k^2 → (μ.restrict E).real (projectionBox v S r z) ≤ 2*B₁*r)∧
         (μ.restrict E).real (projectionBox v S (2*k^2) z) ≤ B₂)
      (hBound:∀z ∈ R,|(projectionMap v S z).1| ≤ R₀∧|(projectionMap v S z).2| ≤ k^2)
      (φ:ℝ → ℝ)(hφ:ContDiff ℝ ∞ φ),ActualCFJLZPhaseClass Cphase c φ → 
      ∀(h:FrequencyL2),‖h‖ ≤ 1 → (∀ᵐ ξ∂volume,ξ ∈ Icc (-(1/2):ℝ) (1/2)∨h ξ=0) → 
      (∀z ∈ R,K^(-21:ℝ) ≤ ‖actualPhaseEvolution φ h (fun _=>1) (projectionMap v S z)‖) → 
      (∀z ∈ R,∀m r,ActualBroadTest k b Ctest m r → 
        ‖actualPhaseEvolution φ h m (projectionMap v S z)‖ ≤ 
          Craw*r^(4*γ)*‖actualPhaseEvolution φ h (fun _=>1) (projectionMap v S z)‖) → 
      (∫z in R,‖actualPhaseEvolution φ h (fun _=>1) (projectionMap v S z)‖^2 ∂μ) ≤ 
        C*K^e*k^D*B₁^(2/3:ℝ)*B₂^(1/3:ℝ)*‖h‖^2:=by
  obtain ⟨k₀,hk₀,hLarge⟩:=actual_localized_broad_from_dyadic γ b e Craw hγ hγ' hb he hRawC Cphase Ctest hCphase hCtest
  have hAll:=actual_localization_value_comparison e he Cphase hCphase
  let C₀:=max (4*Cb) (4*(2*a)/(2*Real.pi)^2*(k₀^2)^(2/3:ℝ))
  have hC₀:0 ≤ C₀:=(by positivity:0 ≤ 4*Cb).trans (le_max_left _ _)
  refine ⟨21*(2:ℝ)^(2/3:ℝ)*C₀,by positivity,?_⟩
  filter_upwards [hLarge,hAll,eventually_ge_atTop (1:ℝ)] with K hLarge hAll hK μ _ E R hE hR hRE v S k R₀ B₁ B₂ hS hk hkK hB₁ hB₂ hRet hBound φ hφ hClass h hh hSup hLow hRaw
  let Qs:=projectedTileRoster k R₀
  let L:=2*K^e*k^2
  let F:=fun z=>‖actualPhaseEvolution φ h (fun _=>1) z‖^2
  have hHsup:∀ᵐ ξ∂volume,ξ ∈ Icc (-a) a∨h ξ=0:=hSup.mono (fun ξ hh=>hh.imp_left (fun H=>⟨by linarith [H.1],by linarith [H.2]⟩))
  have hInt:=compact_frequency_integrable (h:ℝ → ℂ) (Lp.memLp h) hHsup
  have hMeas:Measurable F:=((actualPhaseEvolution_continuous φ h hφ.continuous.measurable (Lp.stronglyMeasurable h).measurable hInt
    (fun _=>1) measurable_const (D:=1) (by norm_num) (by simp)).norm.measurable.pow_const 2)
  have hFInt:IntegrableOn (fun z=>F (projectionMap v S z)) R μ:=by
    apply (MemLp.of_bound (p:=1) ((hMeas.comp (projectionMap_measurable _ _)).aestronglyMeasurable)
      (((∫ξ,‖h ξ‖)/(2*Real.pi))^2) (ae_of_all _ (fun z=>?_))).integrable (by norm_num)
    change ‖F (projectionMap v S z)‖≤_
    unfold F
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (actualPhaseEvolution_bound φ h _) _
  have hPer:∀Q ∈ Qs,(∫z,F z∂actualProjectionMeasure μ R v S k Q) ≤ 
      C₀*k^D*(2*B₁)^(2/3:ℝ)*B₂^(1/3:ℝ)*(∫ξ,‖actualLocalizedFrequency h (spatialTileCenter k Q) L ξ‖^2):=by
    intro Q hQ
    let σ:=actualProjectionMeasure μ R v S k Q
    letI : IsFiniteMeasure σ := by unfold σ actualProjectionMeasure; infer_instance
    let X₀:=spatialTileCenter k Q
    let g:=actualLocalizedFrequency h X₀ L
    have hσ:∀ᵐ z∂σ,z ∈ gridSquare (0,0) (k^2) Q∧projectionInverse v S z ∈ R:=projectionMeasure_ae_original μ R hR v hS k Q
    have hgM:=actualLocalizedFrequency_measurable h X₀ L
    have hgLp:=actualLocalizedFrequency_memLp h X₀ L
    have hgSup:∀ᵐ ξ∂volume,ξ ∈ Icc (-a) a∨g ξ=0:=ae_of_all _ (fun ξ=>by
      by_cases H:ξ ∈ Icc (-a) a
      · exact Or.inl H
      · exact Or.inr (by by_contra! hh;have H':=actualLocalizedFrequency_support h X₀ L hh;exact H ⟨by linarith [H'.1],by linarith [H'.2]⟩))
    have hgEnergy:0 ≤ ∫ξ,‖g ξ‖^2:=integral_nonneg (fun _=>sq_nonneg _)
    have hGrowth:=actualProjectionMeasure_growth μ E R hE hR hRE v hS hk hB₁.le hB₂ hRet Q
    have hMass:=projectionMeasure_total_growth (μ:=μ) R hR v S hk Q hGrowth.1 hGrowth.2
    have hGood:∀ᵐ z∂σ,‖actualPhaseEvolution φ h (fun _=>1) z‖ ≤ 2*‖actualPhaseEvolution φ g (fun _=>1) z‖:=by
      filter_upwards [hσ] with z hz
      have hzEq:= (projectionMap_inverse v hS z).1
      have hTime:= (hBound _ hz.2).2
      rw [hzEq] at hTime
      have hL:=hLow _ hz.2
      rw [hzEq] at hL
      exact hAll φ hφ c hClass k hk hkK z X₀ hTime (projectedTile_spatial_local (by linarith) Q z hz.1) h hh hSup hL
    by_cases hkLarge:k₀ ≤ k
    · have hGoodBroad:∀ᵐ z∂σ,z ∈ actualBroadSet φ g (halfOpenSquare (gridOrigin (0,0) (k^2) Q) (k^2)) k b γ Ctest∧
          ‖actualPhaseEvolution φ h (fun _=>1) z‖ ≤ 2*‖actualPhaseEvolution φ g (fun _=>1) z‖:=by
        filter_upwards [hσ,hGood] with z hz hComp
        have hzEq:= (projectionMap_inverse v hS z).1
        have hTime:= (hBound _ hz.2).2
        rw [hzEq] at hTime
        have hL:=hLow _ hz.2
        rw [hzEq] at hL
        have hR' (m:ℝ → ℂ)(r:ℝ)(hm:ActualBroadTest k b Ctest m r):=
          hRaw _ hz.2 m r hm
        have H:=hLarge φ hφ c hClass k hkLarge hkK z X₀ (halfOpenSquare (gridOrigin (0,0) (k^2) Q) (k^2)) hz.1
          hTime (projectedTile_spatial_local (by linarith) Q z hz.1) h hh hSup _ hL rfl
          (fun m r hm=>by simpa only [hzEq] using hR' m r hm)
        exact ⟨H.1,hComp⟩
      have H:=broad_energy_normalized Cphase Ctest c hBroad hCtest (hk₀.trans hkLarge) (by positivity:0<2*B₁) hB₂ _
        σ (fun x r hr=>(hGrowth.1 x r hr).trans (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)))
        hGrowth.2 φ hφ.continuous.measurable hClass (h:ℝ → ℂ) g (Lp.stronglyMeasurable h).measurable hgM (Lp.memLp h) hgLp hHsup hgSup hGoodBroad
      exact H.trans (by
        have hConst:4*Cb ≤ C₀:=le_max_left _ _
        gcongr)
    · have H:=local_small_scale_energy (by linarith:0<a) hk (le_of_not_ge hkLarge) (by positivity:0 ≤ 2*B₁) hB₂
        σ hMass φ hφ.continuous.measurable (h:ℝ → ℂ) g hgM hgLp hgSup hGood
      apply H.trans
      have hConst:4*(2*a)/(2*Real.pi)^2*(k₀^2)^(2/3:ℝ) ≤ C₀:=le_max_right _ _
      have hPow:1 ≤ k^D:=Real.one_le_rpow hk hD
      have hCpow:C₀ ≤ C₀*k^D:=by simpa using mul_le_mul_of_nonneg_left hPow hC₀
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hConst.trans hCpow)
        (Real.rpow_nonneg (by positivity:0 ≤ 2*B₁) _)) (Real.rpow_nonneg hB₂ _)) hgEnergy
  have hSum:=actualProjectionMeasure_integral_sum μ R hR v S k R₀ (by linarith:0<k) hBound F hMeas hFInt
  have hEnergy:=actualSpatialLocal_energy_sum hK hk he.le Qs (projectedTileRoster_rows _ _) h
  change (∫z in R,F (projectionMap v S z)∂μ) ≤ _
  rw [hSum]
  let B:=C₀*k^D*(2*B₁)^(2/3:ℝ)*B₂^(1/3:ℝ)
  have hB:0 ≤ B:=by unfold B;positivity
  calc
    _ ≤ ∑Q ∈ Qs,B*(∫ξ,‖actualLocalizedFrequency h (spatialTileCenter k Q) L ξ‖^2):=Finset.sum_le_sum hPer
    _=B*(∑Q ∈ Qs,‖(actualLocalizedFrequency_memLp h (spatialTileCenter k Q) L).toLp
      (actualLocalizedFrequency h (spatialTileCenter k Q) L)‖^2):=by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro Q hQ
        rw [frequencyL2_toLp_energy]
    _ ≤ B*(21*K^e*‖h‖^2):=mul_le_mul_of_nonneg_left hEnergy hB
    _=_:=by unfold B;rw [Real.mul_rpow (by norm_num:0 ≤ (2:ℝ)) hB₁.le];ring

end R532.CFJLZSelection
