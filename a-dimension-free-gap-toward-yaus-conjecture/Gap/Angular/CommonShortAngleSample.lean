module

public import Gap.Geometry.CommonKeptAngleFubini
public import Gap.Angular.CommonMixedAngleFiniteness

open MeasureTheory Filter Set Function InnerProductSpace TensorProduct
open scoped ContDiff InnerProductSpace Topology TensorProduct ENNReal

@[expose] public noncomputable section

namespace YauGap.Geometry

open YauGap.Moving YauGap.Endpoint YauGap.Selection YauGap.Recovery YauGap.Comparison YauGap.Heat

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n} {s : ℝ}
  {hn : 0 < n} {p : RoundDensityBounds ρ} {pair : SmoothPair ρ A} {ι κ : Type*} [Fintype κ]

set_option maxHeartbeats 1600000 in
/-- The actual bivector angle before the time average agrees with the
same sampled lines used in the projected short-time score. -/
theorem common_short_angle_sample (Q : CommonPhysicalSources hn p pair s ι)
    {l : ℝ} (hl : 0 < l) {W F : Amb n → ℝ} (hW : Charge W)
    (hWL : W =ᵐ[weighted ρ] Q.weight) (hF : Charge F)
    (r : PhysicalSphere n → κ → ℝ) (ν : PhysicalSphere n → κ → Amb n)
    (hrm : ∀ i, Measurable (r · i)) (hνm : ∀ i, Measurable (ν · i))
    (hr : ∀ x, ∑ i,r x i = 1)
    (hB : ∀ x, ∑ i,r x i • rankOne ℝ (ν x i) (ν x i) = complement A x.val) :
    let σ := Q.law.comap (Subtype.val : PhysicalSphere n → Amb n)
    (∫ x : PhysicalSphere n,F x.val*(∑ i,r x i*weakMovingHeatedAngle n (weighted ρ) A Q.weight l x.val
      (sphereBivector n x.val (ν x i))) ∂σ) =
      RoundNormal.angularIHat n hn ρ A l ((W*F) ∘ radial n) (W ∘ radial n) := by
  intro σ
  let S := PhysicalSphere n
  let τ := weighted ρ
  let J x := sampledMovingAngle τ A W r ν l x
  let j := sampledWeakBivectorAngle τ A W r ν l
  have hm : MeasurableSet ({x : Amb n | ‖x‖ = Real.sqrt n}) :=
    (isClosed_eq continuous_norm continuous_const).measurableSet
  let : MeasurableSpace (Amb n ⊗[ℝ] Amb n) := movingTensorMeasurableSpace n
  let : BorelSpace (Amb n ⊗[ℝ] Amb n) := movingTensorBorelSpace n
  have hMap : σ.map (Subtype.val : S → Amb n) = Q.law :=
    (map_comap_subtypeVal hm Q.law).trans
      (Measure.restrict_eq_self_of_ae_mem ((withDensity_absolutelyContinuous _ _).ae_le pair.2.2.1.2.1))
  have hborel (i : κ) : Measurable (fun x : S ↦ sphereBivector n x.val (ν x i)) := by
    have hc : Continuous (fun y : Amb n×Amb n ↦ sphereBivector n y.1 y.2) :=
      sphereBivector_continuous continuous_fst continuous_snd
    have harg : Measurable (fun x : S ↦ (x.val,ν x i)) := measurable_subtypeVal.prodMk (hνm i)
    have hcm : Measurable (fun y : Amb n×Amb n ↦ sphereBivector n y.1 y.2) := hc.measurable
    change Measurable ((fun y : Amb n×Amb n ↦ sphereBivector n y.1 y.2) ∘
      (fun x : S ↦ (x.val,ν x i)))
    exact hcm.comp harg
  obtain ⟨hmS,_,_,_⟩ := weak_moving_scores_measurable hn pair hW.meas.aemeasurable
  have hJm : Measurable J := by
    apply Finset.measurable_sum
    intro i _
    have hI : Measurable (fun x : S ↦ (l,x.val,sphereBivector n x.val (ν x i))) :=
      measurable_const.prodMk (measurable_subtypeVal.prodMk (hborel i))
    have hh : Measurable (fun x : S ↦ weakMovingHeatedAngle n τ A W l x.val
        (sphereBivector n x.val (ν x i))) := by
      change Measurable ((fun z : ℝ×Amb n×(Amb n ⊗[ℝ] Amb n) ↦
        weakMovingHeatedAngle n τ A W z.1 z.2.1 z.2.2) ∘
        (fun x : S ↦ (l,x.val,sphereBivector n x.val (ν x i))))
      exact hmS.comp hI
    exact (hrm i).mul hh
  have hE (x : S) : j x.val = J x := by
    unfold j sampledWeakBivectorAngle
    have hx : ‖x.val‖ = Real.sqrt n := x.2
    rw [dite_eq_left hx]
    rfl
  have hj : Measurable j := by
    have he := (MeasurableEmbedding.subtypeVal hm).measurable_extend hJm (measurable_const (a := (0:ℝ)))
    convert he using 1
    funext x
    by_cases hx : x ∈ S
    · rw [Subtype.val_injective.extend_apply J (fun _ => 0) ⟨x,hx⟩]
      exact hE ⟨x,hx⟩
    · rw [extend_apply' _ _ _ (by rintro ⟨z,hz⟩; exact hx (hz ▸ z.2))]
      unfold j sampledWeakBivectorAngle
      exact dite_eq_right hx
  have hSF : Measurable (fun x : Amb n ↦ F x*j x) := hF.meas.mul hj
  have hLaw : Q.law = τ.withDensity (fun x ↦ ENNReal.ofReal (W x)) :=
    (withDensity_congr_ae (hWL.mono fun x hx ↦ congrArg ENNReal.ofReal hx)).symm
  have hh : (∫ x : S,F x.val*J x ∂σ) = ∫ x,F x*j x ∂Q.law := by
    rw [← hMap,integral_map measurable_subtypeVal.aemeasurable hSF.aestronglyMeasurable]
    exact integral_congr_ae (ae_of_all _ fun x ↦ by change _ = F x.val*j x.val; rw [hE])
  calc
    _ = ∫ x : S,F x.val*J x ∂σ := by
      apply integral_congr_ae
      refine ae_of_all _ fun x ↦ congrArg (F x.val * ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
      change r x i*weakMovingHeatedAngle n τ A Q.weight l x.val (sphereBivector n x.val (ν x i)) =
        r x i*weakMovingHeatedAngle n τ A W l x.val (sphereBivector n x.val (ν x i))
      rw [weakMovingHeatedAngle_congr_ae hWL]
    _ = _ := by
      rw [hh,hLaw,integral_withDensity_eq_integral_toReal_smul hW.meas.ennreal_ofReal
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top),
        actual_bivector_angle_eq_sampled hn p pair hl (hW.mul hF) hW r ν (fun x ↦ ⟨hr x,hB x⟩)]
      apply integral_congr_ae
      filter_upwards [pair.2.2.1.2.1] with x hx
      rw [ENNReal.toReal_ofReal (hW.pos _ hx),smul_eq_mul]
      change W x*(F x*j x) = (W x*F x)*j x
      exact (mul_assoc _ _ _).symm

end YauGap.Geometry
