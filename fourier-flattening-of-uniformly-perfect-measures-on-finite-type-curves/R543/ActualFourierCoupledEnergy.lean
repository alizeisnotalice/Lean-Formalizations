module

public import R543.ActualGaussianGridRow

@[expose] public section

namespace R543.Actual

open R339.Actual R339.CSWZ R543.GroupedConvolution MeasureTheory Set Metric Finset
open scoped ENNReal Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 7000000

def coordLiftAdd (d:ℕ): Param d  →+ EVec d where
  toFun := WithLp.toLp 2
  map_zero' := rfl
  map_add' := by intros; rfl

theorem coordLiftAdd_measurable (d:ℕ): Measurable (coordLiftAdd d) :=
  (PiLp.volume_preserving_toLp (Fin d)).measurable

def firstCoordAdd (d:ℕ) : (Param d×Param d)  →+ Param d :=
  AddMonoidHom.fst _ _

def secondCoordAdd (d:ℕ) : (Param d×Param d)  →+ Param d :=
  AddMonoidHom.snd _ _

def physicalGridLift {d:ℕ}(μ:Measure (Param d)):Measure (EVec d) :=
  μ.map (coordLiftAdd d)

instance physicalGridLift_probability {d:ℕ}(μ:Measure (Param d))[IsProbabilityMeasure μ] :
    IsProbabilityMeasure (physicalGridLift μ) := inferInstanceAs (IsProbabilityMeasure (μ.map (coordLiftAdd d)))

theorem gridCoupling_power_physical {d:ℕ}(μ:Measure (Param d))[IsProbabilityMeasure μ](j m:ℕ) :
    (measurePower (gridCoupling μ j) m).map (fun p=>coordLiftAdd d p.1) =
      measurePower (physicalGridLift μ) m := by
  let f := (coordLiftAdd d).comp (firstCoordAdd d)
  have hf : Measurable f := (coordLiftAdd_measurable d).comp measurable_fst
  change (measurePower (gridCoupling μ j) m).map f=_
  rw [measurePower_map_addHom (gridCoupling μ j) f hf]
  have he : (gridCoupling μ j).map f=physicalGridLift μ := by
    change (gridCoupling μ j).map ((coordLiftAdd d) ∘ Prod.fst)=_
    rw [←Measure.map_map (coordLiftAdd_measurable d) measurable_fst,gridCoupling_fst]
    rfl
  rw [he]

theorem gridCoupling_power_atomic {d:ℕ}(μ:Measure (Param d))[IsProbabilityMeasure μ]
    (j m:ℕ)(B:Finset (Param d))(hBg:GridPoints (dyScale j) B)(hMass:μ (gridCarrier j B)=1):
    (measurePower (gridCoupling μ j) m).map Prod.snd =
      atomLaw (powerCarrier B m) (powerWeight B (gridWeight μ j) m) := by
  change (measurePower (gridCoupling μ j) m).map (secondCoordAdd d) = _
  rw [measurePower_map_addHom (gridCoupling μ j) (secondCoordAdd d) measurable_snd]
  change measurePower ((gridCoupling μ j).map Prod.snd) m=_
  rw [gridCoupling_snd,map_snap_atomLaw μ j B hBg hMass]
  exact measurePower_atomLaw _ _ (fun x _=>ENNReal.toReal_nonneg) m

theorem atomLaw_integral {G:Type*}[MeasurableSpace G][MeasurableSingletonClass G]
    (P:Finset G)(w:G → ℝ)(hw:∀x∈P,0 ≤ w x)(f:G → ℝ):
    ∫x,f x ∂atomLaw P w = ∑p∈P,w p*f p := by
  unfold atomLaw
  rw [integral_finsetSum_measure]
  · apply Finset.sum_congr rfl
    intro p hp
    rw [integral_smul_measure,integral_dirac,ENNReal.toReal_ofReal (hw p hp),smul_eq_mul]
  · intro p hp
    exact (integrable_dirac (f:=f) (a:=p) (by simp)).smul_measure ENNReal.ofReal_ne_top

theorem atomLaw_pair_kernel {d:ℕ}(P:Finset (Param d))(w:Param d → ℝ)(hw:∀x∈P,0 ≤ w x)
    {δ:ℝ}(hδ:0 < δ) :
    (∫p:Param d×Param d,gridExpKernel δ p.1 p.2 ∂(atomLaw P w).prod (atomLaw P w)) =
      ∑p∈P,∑q∈P,w p*w q*gridExpKernel δ p q := by
  have hint : Integrable (fun p:Param d×Param d=>gridExpKernel δ p.1 p.2)
      ((atomLaw P w).prod (atomLaw P w)) := by
    apply (integrable_const (1:ℝ)).mono
    · unfold gridExpKernel;fun_prop
    · exact Filter.Eventually.of_forall fun p=>by
        change |gridExpKernel δ p.1 p.2| ≤ |(1:ℝ)|
        rw [gridExpKernel,abs_of_pos (Real.exp_pos _),abs_one]
        exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (div_nonneg dist_nonneg hδ.le))
  rw [integral_prod _ hint]
  simp_rw [atomLaw_integral P w hw]
  apply Finset.sum_congr rfl
  intro p hp
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro q hq
  ring

/-- True Gaussian-weighted Fourier energy of the physical convolution
power is controlled by the actual rounded finite convolution power. -/
theorem physical_power_weighted_energy {d:ℕ}(μ:Measure (Param d))[IsProbabilityMeasure μ]
    (j m:ℕ)(B:Finset (Param d))(hBg:GridPoints (dyScale j) B)(hMass:μ (gridCarrier j B)=1):
    weightedFourierEnergy (frequencyGaussian d (dyScale j)⁻¹) (fun _=>1)
      (measurePower (physicalGridLift μ) m)  ≤ 
      Real.exp (2*(m:ℝ)+1)*gridRowConstant d*
        finiteL2Square (powerCarrier B m) (powerWeight B (gridWeight μ j) m) := by
  let δ:=dyScale j
  let ω:=frequencyGaussian d δ⁻¹
  let σ:=measurePower (gridCoupling μ j) m
  let f : Param d×Param d → EVec d := fun p=>coordLiftAdd d p.1
  let g : Param d×Param d → Param d := Prod.snd
  let P := powerCarrier B m
  let w := powerWeight B (gridWeight μ j) m
  have hδ:0 < δ:=dyScale_pos _
  have hf:Measurable f:= (coordLiftAdd_measurable d).comp measurable_fst
  have hg:Measurable g:=measurable_snd
  have hphys:σ.map f=measurePower (physicalGridLift μ) m := gridCoupling_power_physical μ j m
  have hatom:σ.map g=atomLaw P w := gridCoupling_power_atomic μ j m B hBg hMass
  let ψ (p:(Param d×Param d)×(Param d×Param d)) :=
    Real.exp (-((δ⁻¹)^2*(2*Real.pi)^2*‖f p.1-f p.2‖^2)/2)
  let K (p:(Param d×Param d)×(Param d×Param d)) :=
    Real.exp (2*(m:ℝ)+1)*gridExpKernel δ (g p.1) (g p.2)
  have hf1:Measurable (fun p : (Param d×Param d)×(Param d×Param d) => f p.1):=hf.comp measurable_fst
  have hf2:Measurable (fun p : (Param d×Param d)×(Param d×Param d) => f p.2):=hf.comp measurable_snd
  have hψM:Measurable ψ:=by unfold ψ;fun_prop
  have hKM:Measurable K:=by unfold K gridExpKernel g;fun_prop
  have hψI:Integrable ψ (σ.prod σ) := by
    apply (integrable_const (1:ℝ)).mono hψM.aestronglyMeasurable
    exact Filter.Eventually.of_forall fun p=>by
      dsimp [ψ]
      rw [abs_of_pos (Real.exp_pos _),abs_one]
      exact Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (by norm_num))
  have hKI:Integrable K (σ.prod σ) := by
    apply (integrable_const (Real.exp (2*(m:ℝ)+1))).mono hKM.aestronglyMeasurable
    exact Filter.Eventually.of_forall fun p=>by
      dsimp [K,gridExpKernel]
      rw [abs_of_nonneg (by positivity),abs_of_pos (Real.exp_pos _)]
      apply mul_le_of_le_one_right (Real.exp_nonneg _)
      exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (div_nonneg dist_nonneg hδ.le))
  have herr : ∀ᵐp∂σ,dist p.1 p.2 ≤ (m:ℝ)*δ:=gridCoupling_power_err μ j m
  have hpair : ∀ᵐp∂σ.prod σ,dist p.1.1 p.1.2 ≤ (m:ℝ)*δ ∧ dist p.2.1 p.2.2 ≤ (m:ℝ)*δ := by
    have hset : MeasurableSet {p : (Param d×Param d)×(Param d×Param d) |
        dist p.1.1 p.1.2 ≤ (m:ℝ)*δ ∧ dist p.2.1 p.2.2 ≤ (m:ℝ)*δ} := by
      have h₁ : Measurable (fun p : (Param d×Param d)×(Param d×Param d) => dist p.1.1 p.1.2) := by fun_prop
      have h₂ : Measurable (fun p : (Param d×Param d)×(Param d×Param d) => dist p.2.1 p.2.2) := by fun_prop
      exact (measurableSet_le h₁ measurable_const).inter (measurableSet_le h₂ measurable_const)
    rw [Measure.ae_prod_iff_ae_ae hset]
    filter_upwards [herr] with p hp
    filter_upwards [herr] with q hq
    exact ⟨hp,hq⟩
  have hcomp : ψ ≤ᵐ[σ.prod σ] K := by
    filter_upwards [hpair] with p hp
    have h := Gaussian_rounding_point_bound hδ m p.1.1 p.2.1 p.1.2 p.2.2 hp.1 hp.2
    exact h
  change weightedFourierEnergy ω (fun _=>1) (measurePower (physicalGridLift μ) m) ≤ _
  rw [weighted_fourier_energy_eq_integral_kernel ω _ (integrable_const _) _,←hphys,
      Measure.map_prod_map σ σ hf hf]
  rw [integral_map (by fun_prop) (by
      simp_rw [show ω=frequencyGaussian d δ⁻¹ from rfl,frequencyGaussian_inverseKernel];fun_prop)]
  have he : (fun p : (Param d×Param d)×(Param d×Param d) =>
      inverseKernel ω (fun _=>1) ((Prod.map f f p).1-(Prod.map f f p).2))=ψ := by
    funext p
    exact frequencyGaussian_inverseKernel d δ⁻¹ (f p.1-f p.2)
  rw [he]
  refine (integral_mono_ae hψI hKI hcomp).trans ?_
  have hK : (∫p,K p ∂σ.prod σ)=
      Real.exp (2*(m:ℝ)+1)*(∫p:Param d×Param d,gridExpKernel δ p.1 p.2 ∂(atomLaw P w).prod (atomLaw P w)) := by
    unfold K
    rw [integral_const_mul,←hatom,Measure.map_prod_map σ σ hg hg,integral_map (by fun_prop) (by unfold gridExpKernel;fun_prop)]
    rfl
  rw [hK,atomLaw_pair_kernel P w (fun x _=>powerWeight_nonneg B (gridWeight μ j)
      (fun _ _=>ENNReal.toReal_nonneg) _ x) hδ]
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
  exact gridExpKernel_quadratic hδ P (powerCarrier_grid B j hBg m) w

end
end R543.Actual
