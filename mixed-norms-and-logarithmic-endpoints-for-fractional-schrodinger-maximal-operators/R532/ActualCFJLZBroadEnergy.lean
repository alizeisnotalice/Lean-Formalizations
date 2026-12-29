module
public import R532.ActualCFJLZLocalizedBroad

@[expose] public section
noncomputable section
namespace R532.CFJLZSelection
open MeasureTheory Set Finset Filter
open scoped Classical BigOperators ENNReal NNReal Topology ContDiff
set_option maxHeartbeats 1000000

theorem actualPhaseEvolution_bound (φ:ℝ → ℝ)(h:ℝ → ℂ)(z:Plane):
    ‖actualPhaseEvolution φ h (fun _=>1) z‖ ≤ (∫ξ,‖h ξ‖)/(2*Real.pi):=by
  unfold actualPhaseEvolution
  simp only [one_mul]
  exact (norm_integral_le_integral_norm _).trans_eq (by simp_rw [physicalPhaseDensity_norm];rw [integral_div])

theorem real_L2_L3_finite (μ:Measure Plane)[IsFiniteMeasure μ]
    (f:Plane → ℝ)(hf:Measurable f)(hPos:∀z,0 ≤ f z)
    {D:ℝ}(hD:0 ≤ D)(hUp:∀z,f z ≤ D):
    ∫z,(f z)^2∂μ  ≤  (∫z,(f z)^3∂μ)^(2/3:ℝ)*(μ.real univ)^(1/3:ℝ):=by
  have hmem:MemLp (fun z=>(f z)^2) (ENNReal.ofReal (3/2:ℝ)) μ:=
    MemLp.of_bound (hf.pow_const 2).aestronglyMeasurable (D^2) (ae_of_all _ (fun z=>by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (hPos z) (hUp z) _))
  have hp:(3/2:ℝ).HolderConjugate 3:=by
    apply Real.holderConjugate_iff.mpr
    norm_num
  have H:=integral_mul_le_Lp_mul_Lq_of_nonneg hp
    (ae_of_all _ (fun z=>sq_nonneg (f z))) (ae_of_all _ (fun _=>zero_le_one : ∀z:Plane,0 ≤ (1:ℝ)))
    hmem (memLp_const (1:ℝ))
  simp only [mul_one,Real.one_rpow,integral_const,Measure.real,smul_eq_mul,mul_one] at H
  have he:∀z,((f z)^2)^(3/2:ℝ)=(f z)^3:=by
    intro z
    rw [←Real.rpow_natCast_mul (hPos z),Nat.cast_ofNat,show (2:ℝ)*(3/2)=((3:ℕ):ℝ) by norm_num,Real.rpow_natCast]
  simp_rw [he] at H
  unfold Measure.real
  convert H using 2 <;> norm_num

/-- Actual smaller-scale broad induction receiver. The measure is
normalized explicitly before B(D), with exact conversion back. -/
theorem broad_energy_normalized {a D γ b Cb:ℝ}(Cphase Ctest:ℕ → ℝ)(c:ℝ)
    (hBroad:ActualBroadBound a D γ b Cb Cphase Ctest c)
    (hCT:∀j,0 ≤ Ctest j)
    {k A B:ℝ}(hk:2 ≤ k)(hA:0<A)(hB:0 ≤ B)
    (o:Plane)(σ:Measure Plane)[IsFiniteMeasure σ]
    (hGrowth:∀x r,1 ≤ r → σ.real (closedSquare x r) ≤ A*r)(hMass:σ.real univ ≤ B)
    (φ:ℝ → ℝ)(hφM:Measurable φ)(hPhase:ActualCFJLZPhaseClass Cphase c φ)
    (h g:ℝ → ℂ)(hh:Measurable h)(hg:Measurable g)(hLp:MemLp h 2 volume)(hgLp:MemLp g 2 volume)
    (hSup:∀ᵐ ξ∂volume,ξ ∈ Icc (-a) a∨h ξ=0)
    (hgSup:∀ᵐ ξ∂volume,ξ ∈ Icc (-a) a∨g ξ=0)
    (hGood:∀ᵐ z∂σ,z ∈ actualBroadSet φ g (halfOpenSquare o (k^2)) k b γ Ctest∧
      ‖actualPhaseEvolution φ h (fun _=>1) z‖ ≤ 2*‖actualPhaseEvolution φ g (fun _=>1) z‖):
    (∫z,‖actualPhaseEvolution φ h (fun _=>1) z‖^2 ∂σ) ≤ 
      4*Cb*k^D*A^(2/3:ℝ)*B^(1/3:ℝ)*(∫ξ,‖g ξ‖^2):=by
  let τ:=ENNReal.ofReal (1/A)•σ
  have hτfin:IsFiniteMeasure τ:=by
    constructor
    unfold τ
    rw [smul_apply,smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top σ _)
  letI:=hτfin
  have hA':0<1/A:=by positivity
  have hτreal (E:Set Plane):τ.real E=(1/A)*σ.real E:=by
    unfold τ Measure.real
    rw [Measure.smul_apply,smul_eq_mul,ENNReal.toReal_mul,ENNReal.toReal_ofReal hA'.le]
  have hτGrowth:∀x r,1 ≤ r → τ.real (closedSquare x r) ≤ r:=by
    intro x r hr
    rw [hτreal]
    exact (mul_le_mul_of_nonneg_left (hGrowth x r hr) hA'.le).trans_eq (by field_simp [hA.ne'])
  have hInt:=compact_frequency_integrable h hLp hSup
  have hgInt:=compact_frequency_integrable g hgLp hgSup
  let E:=actualBroadSet φ g (halfOpenSquare o (k^2)) k b γ Ctest
  have hE:MeasurableSet E:=actualBroadSet_measurable φ g hφM hg hgInt _ (halfOpenSquare_measurable _ _) _ _ _ _ hCT
  have hLim:=hBroad k hk o τ hτGrowth φ g hφM hPhase hg hgLp hgSup
  let f:=fun z=>‖actualPhaseEvolution φ h (fun _=>1) z‖
  let G:=fun z=>‖actualPhaseEvolution φ g (fun _=>1) z‖
  have hgM:Measurable G:=(actualPhaseEvolution_continuous φ g hφM hg hgInt _ measurable_const (D:=1) (by norm_num) (by simp)).norm.measurable
  have hfM:Measurable f:=(actualPhaseEvolution_continuous φ h hφM hh hInt _ measurable_const (D:=1) (by norm_num) (by simp)).norm.measurable
  have hGbound:∀z,G z ≤ (∫ξ,‖g ξ‖)/(2*Real.pi):=actualPhaseEvolution_bound φ g
  have hG0:0 ≤ (∫ξ,‖g ξ‖)/(2*Real.pi):=div_nonneg (integral_nonneg (fun ξ:ℝ=>norm_nonneg (g ξ))) (by positivity)
  have hGI:Integrable (fun z=>G z^2) σ:=(MemLp.of_bound (p:=1) (hgM.pow_const 2).aestronglyMeasurable
    (((∫ξ,‖g ξ‖)/(2*Real.pi))^2) (ae_of_all _ fun z=>by rw [Real.norm_of_nonneg (sq_nonneg _)];exact pow_le_pow_left₀ (norm_nonneg _) (hGbound z) _)).integrable (by norm_num)
  have hL2:(∫z,f z^2∂σ) ≤ 4*(∫z,G z^2∂σ):=by
    rw [←integral_const_mul]
    exact integral_mono_of_nonneg (ae_of_all _ (fun z=>sq_nonneg _)) (hGI.const_mul 4) (hGood.mono fun z hz=>by
      have H:=pow_le_pow_left₀ (norm_nonneg _) hz.2 2
      change f z^2 ≤ 4*G z^2
      nlinarith only [H])
  have hL3:(∫z,G z^3∂σ)^(2/3:ℝ) ≤ Cb*k^D*A^(2/3:ℝ)*(∫ξ,‖g ξ‖^2):=by
    have hEq:(∫z in E,G z^3∂τ)=(1/A)*(∫z,G z^3∂σ):=by
      unfold τ
      rw [Measure.restrict_smul,integral_smul_measure,ENNReal.toReal_ofReal hA'.le,smul_eq_mul]
      congr 1
      rw [←integral_indicator hE]
      apply integral_congr_ae
      filter_upwards [hGood] with z hz
      have hzE:z∈E:=hz.1
      simp [hzE]
    change (∫z in E,G z^3∂τ)^(2/3:ℝ) ≤ _ at hLim
    rw [hEq,Real.mul_rpow hA'.le (integral_nonneg (fun z=>by positivity [show 0 ≤ G z from norm_nonneg _]))] at hLim
    have hpos:0<(1/A)^(2/3:ℝ):=Real.rpow_pos_of_pos hA' _
    have HH: (∫z,G z^3∂σ)^(2/3:ℝ) ≤ Cb*k^D*(∫ξ,‖g ξ‖^2)/(1/A)^(2/3:ℝ):=
      (le_div_iff₀ hpos).mpr (by simpa only [mul_comm] using hLim)
    convert HH using 1
    rw [one_div,Real.inv_rpow hA.le]
    simp only [div_eq_mul_inv,inv_inv]
    ring
  have H:=real_L2_L3_finite σ G hgM (fun _=>norm_nonneg _) hG0 hGbound
  have hPow: (σ.real univ)^(1/3:ℝ) ≤ B^(1/3:ℝ):=Real.rpow_le_rpow measureReal_nonneg hMass (by norm_num)
  have hG3:0≤∫z,G z^3∂σ:=integral_nonneg (fun z:Plane=>pow_nonneg (norm_nonneg _) _)
  calc
    _ ≤ 4*(∫z,G z^2∂σ):=hL2
    _ ≤ 4*((∫z,G z^3∂σ)^(2/3:ℝ)*(σ.real univ)^(1/3:ℝ)):=mul_le_mul_of_nonneg_left H (by norm_num)
    _ ≤ 4*((Cb*k^D*A^(2/3:ℝ)*(∫ξ,‖g ξ‖^2))*B^(1/3:ℝ)):=mul_le_mul_of_nonneg_left
      (mul_le_mul hL3 hPow (Real.rpow_nonneg measureReal_nonneg _) ((Real.rpow_nonneg hG3 _).trans hL3)) (by norm_num)
    _=_:=by ring

end R532.CFJLZSelection
