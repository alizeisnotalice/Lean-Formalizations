module

public import Gap.Angular.CommonShortProjectedScore
public import Gap.Angular.CommonShortAngleSample

open MeasureTheory Filter Set Function InnerProductSpace TensorProduct
open scoped ContDiff InnerProductSpace Topology TensorProduct ENNReal

@[expose] public noncomputable section

namespace YauGap.Geometry

open YauGap.Moving YauGap.Endpoint YauGap.Selection YauGap.Recovery YauGap.Comparison YauGap.Heat

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n} {s : ℝ}
  {hn : 0 < n} {p : RoundDensityBounds ρ} {pair : SmoothPair ρ A} {ι κ : Type*} [Fintype κ]

set_option maxHeartbeats 2800000 in
/-- The actual normal M14 cost on an arbitrary short dyadic interval.
The average over fractions uses the same unrestricted exterior angle
and the same physical first endpoint as M13. -/
theorem common_short_normal_time_bound (Q : CommonPhysicalSources hn p pair s ι)
    {c C T : ℝ} (B : Transport.Range Q c C T) {F : ℝ → Amb n → ℝ} (m : CommonMask Q c C T 1 F)
    {W : Amb n → ℝ} (hW : Charge W) (hWL : W =ᵐ[weighted ρ] Q.weight) (hLaw : raw (ρ*W) = Q.law)
    (r : PhysicalSphere n → κ → ℝ) (ν : PhysicalSphere n → κ → Amb n)
    (hrm : ∀ i, Measurable (r · i)) (hνm : ∀ i, Measurable (ν · i))
    (hr : ∀ x, (∀ i, 0 ≤ r x i) ∧ ∑ i,r x i = 1)
    (hν : ∀ x i, ‖ν x i‖ = 1 ∧ ⟪x.val,ν x i⟫_ℝ = 0)
    (hB : ∀ x, ∑ i,r x i • rankOne ℝ (ν x i) (ν x i) = complement A x.val)
    {M η : ℝ} (hM : 0 ≤ M) (hη : η ∈ Ioc 0 1)
    (hAngle : ∀ β ∈ Ioc (0:ℝ) 1, mixedTime T β (RoundNormal.angularIHat n hn ρ A) W W F ≤ ENNReal.ofReal M) :
    let σ := Q.law.comap (Subtype.val : PhysicalSphere n → Amb n)
    let N t x i := ∫ l in Ioc (η*t/2) (η*t),
      lineComplement (sphereBivector n x.val (ν x i)) (normalScoreVector n (weighted ρ) A Q.weight l x.val)
    (∫⁻ t,∫⁻ x : PhysicalSphere n,ENNReal.ofReal (F t x.val*(∑ i,r x i*‖N t x i‖^2)) ∂σ ∂logTime T) ≤
      ENNReal.ofReal ((3/2)*C*s*η^(199/400 : ℝ)*M) := by
  intro σ N
  let S := PhysicalSphere n
  let τ := weighted ρ
  let U := Ioc (η/2) η
  let ζ := volume.restrict U
  let P := 3*C*s*η^(199/400:ℝ)/η
  have hC := B.hc.trans_le B.hcc
  have hs := B.hs
  have hP : 0 ≤ P := by unfold P; have := hη.1; positivity
  let : IsProbabilityMeasure τ := pair.2.2.1.1
  let : IsFiniteMeasure Q.law := ⟨(Q.law_mass_sq_budget hs.le).trans_lt ENNReal.ofReal_lt_top⟩
  have hm : MeasurableSet ({x : Amb n | ‖x‖ = Real.sqrt n}) :=
    (isClosed_eq continuous_norm continuous_const).measurableSet
  have hMap : σ.map (Subtype.val : S → Amb n) = Q.law :=
    (map_comap_subtypeVal hm Q.law).trans
      (Measure.restrict_eq_self_of_ae_mem ((withDensity_absolutelyContinuous _ _).ae_le pair.2.2.1.2.1))
  let : IsFiniteMeasure σ := ⟨by
    rw [← show σ.map (Subtype.val : S → Amb n) univ = σ univ from by
      rw [Measure.map_apply measurable_subtypeVal MeasurableSet.univ,preimage_univ],hMap]
    exact measure_lt_top _ _⟩
  let : MeasurableSpace (Amb n ⊗[ℝ] Amb n) := movingTensorMeasurableSpace n
  let : BorelSpace (Amb n ⊗[ℝ] Amb n) := movingTensorBorelSpace n
  let e (x : S) (i : κ) := sphereBivector n x.val (ν x i)
  let a (l : ℝ) (x : S) (i : κ) := weakMovingHeatedAngle n τ A W l x.val (e x i)
  let Z (q : (ℝ×ℝ)×S) := ENNReal.ofReal (F q.1.1 q.2.val*(∑ i,r q.2 i*a (q.1.2*q.1.1) q.2 i))
  have hem (i : κ) : Measurable (fun x : S ↦ e x i) := by
    have hBv : Continuous (fun z : Amb n×Amb n ↦ sphereBivector n z.1 z.2) :=
      sphereBivector_continuous continuous_fst continuous_snd
    have harg : Measurable (fun x : S ↦ (x.val,ν x i)) := measurable_subtypeVal.prodMk (hνm i)
    have hBvm : Measurable (fun z : Amb n×Amb n ↦ sphereBivector n z.1 z.2) := hBv.measurable
    change Measurable ((fun z : Amb n×Amb n ↦ sphereBivector n z.1 z.2) ∘ (fun x : S ↦ (x.val,ν x i)))
    exact hBvm.comp harg
  obtain ⟨ham,_,_,_⟩ := weak_moving_scores_measurable hn pair hW.meas.aemeasurable
  have hA (i : κ) : Measurable (fun q : (ℝ×ℝ)×S ↦ a (q.1.2*q.1.1) q.2 i) := by
    let j (q : (ℝ×ℝ)×S) := (q.1.2*q.1.1,q.2.val,e q.2 i)
    have hj : Measurable j := (measurable_fst.snd.mul measurable_fst.fst).prodMk
      ((measurable_subtypeVal.comp measurable_snd).prodMk ((hem i).comp measurable_snd))
    change Measurable ((fun z : ℝ×Amb n×(Amb n ⊗[ℝ] Amb n) ↦ weakMovingHeatedAngle n τ A W z.1 z.2.1 z.2.2) ∘ j)
    exact ham.comp hj
  have hFm : Measurable (fun q : (ℝ×ℝ)×S ↦ F q.1.1 q.2.val) :=
    m.meas.comp (measurable_fst.fst.prodMk (measurable_subtypeVal.comp measurable_snd))
  have hZm : Measurable Z := (hFm.mul (Finset.measurable_sum _ fun i _ ↦
    ((hrm i).comp measurable_snd).mul (hA i))).ennreal_ofReal
  have hPos (l : ℝ) (hl : 0 < l) (x : S) (i : κ) : 0 ≤ a l x i := by
    have he : ‖e x i‖ = 1 := norm_sphereBivector hn x.2 (hν x i).1 (hν x i).2
    apply integral_nonneg_of_ae
    filter_upwards [pair.2.2.1.2.1] with y hy
    exact mul_nonneg (mul_nonneg (kernel_positive hn hl x.2 hy).le (hW.pos y hy))
      (projectedLineGap_and_normal_CS hn pair hy he (gradS (kernel n l x.val) y)).1
  have hBound (t : ℝ) (ht : t ∈ Ioc 0 T) (x : S) :
      ENNReal.ofReal (F t x.val*(∑ i,r x i*‖N t x i‖^2)) ≤
        ENNReal.ofReal P * (∫⁻ β in U,Z ((t,β),x)) := by
    have hF₀ := (m.mask t ht).pos x.val x.2
    by_cases hXt : x.val ∈ centralBand c C s Q.scale t
    · let l₀ := η*t/2
      let u := η*t
      have hl₀ : 0 < l₀ := half_pos (mul_pos hη.1 ht.1)
      have hLU : l₀ ≤ u := by dsimp [l₀,u] at hl₀ ⊢; linarith only [hl₀]
      have ht' := (B.time ht).1
      have hs' := (B.time ht).2
      obtain ⟨M,hM⟩ := hW.bdd
      obtain ⟨M₀,hM₀,hA₀⟩ := weak_scores_uniform_bound hn pair (T:=u) hl₀ hW.meas.aemeasurable (le_max_left 0 M)
        (pair.2.2.1.2.1.mono fun x hx ↦ (hM x hx).trans (le_max_right _ _))
      have hInt (i : κ) : IntegrableOn (fun b ↦ a (b*t) x i) U := by
        have hm₀ : Measurable (fun b : ℝ ↦ ((b*t),x.val,e x i)) := (measurable_id.mul_const _).prodMk measurable_const
        have ha₀ : Measurable (fun b ↦ a (b*t) x i) := ham.comp hm₀
        let : IsFiniteMeasure ζ := ⟨by simp only [ζ,Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
        refine Integrable.of_bound ha₀.aestronglyMeasurable M₀ ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with b hb
        have hb₀ : l₀ ≤ b*t := by
          change η*t/2 ≤ b*t
          rw [show η*t/2 = (η/2)*t by ring]
          exact mul_le_mul_of_nonneg_right hb.1.le ht.1.le
        exact (hA₀ (b*t) ⟨hb₀,mul_le_mul_of_nonneg_right hb.2 ht.1.le⟩ x.val x.2).1 _
          (norm_sphereBivector hn x.2 (hν x i).1 (hν x i).2)
      have hscale (i : κ) : (∫ l in Ioc l₀ u,a l x i) = t*(∫ β in U,a (β*t) x i) := by
        have he := intervalIntegral.smul_integral_comp_mul_right (f := fun l ↦ a l x i)
          (a := η/2) (b := η) t
        rw [intervalIntegral.integral_of_le (by linarith only [hη.1] : η/2 ≤ η),
          intervalIntegral.integral_of_le (mul_le_mul_of_nonneg_right (by linarith only [hη.1] : η/2 ≤ η) ht.1.le),
          smul_eq_mul,show (η/2)*t = l₀ by unfold l₀; ring] at he
        exact he.symm
      have hScore (i : κ) : ‖N t x i‖^2 ≤ P*(∫ β in U,a (β*t) x i) := by
        have he : ‖e x i‖ = 1 := norm_sphereBivector hn x.2 (hν x i).1 (hν x i).2
        have hh := (common_short_projected_score Q hs hC ht.1 hη ht' hs' x.2 hXt.2 he).1
        change ‖N t x i‖^2 ≤ (3*C*s*η^(199/400:ℝ)/(η*t))*
          (∫ l in Ioc l₀ u,weakMovingHeatedAngle n τ A Q.weight l x.val (e x i)) at hh
        have heq : (∫ l in Ioc l₀ u,weakMovingHeatedAngle n τ A Q.weight l x.val (e x i)) =
            ∫ l in Ioc l₀ u,a l x i := by
          apply integral_congr_ae
          exact ae_of_all _ fun l ↦ (weakMovingHeatedAngle_congr_ae (A:=A) hWL l x.val (e x i)).symm
        rw [heq,hscale i] at hh
        exact hh.trans_eq (by unfold P; field_simp [ht.1.ne'])
      have hI : IntegrableOn (fun b ↦ F t x.val*(∑ i,r x i*a (b*t) x i)) U :=
        (integrable_finsetSum _ fun i _ ↦ (hInt i).const_mul (r x i)).const_mul _
      have hI₀ : ∀ᵐ b ∂ζ, 0 ≤ F t x.val*(∑ i,r x i*a (b*t) x i) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with b hb
        exact mul_nonneg hF₀ (Finset.sum_nonneg fun i _ ↦
          mul_nonneg ((hr x).1 i) (hPos _ (mul_pos ((half_pos hη.1).trans hb.1) ht.1) x i))
      have hDe : F t x.val*(∑ i,r x i*‖N t x i‖^2) ≤ P*
          (∫ b in U,F t x.val*(∑ i,r x i*a (b*t) x i)) := by
        rw [integral_const_mul,integral_finsetSum _ (fun i _ ↦ (hInt i).const_mul _)]
        simp_rw [integral_const_mul]
        rw [mul_left_comm P,Finset.mul_sum]
        have hSum : (∑ i,r x i*‖N t x i‖^2) ≤ ∑ i,P*(r x i*(∫ b in U,a (b*t) x i)) := by
          apply Finset.sum_le_sum
          intro i hi
          rw [mul_left_comm P]
          exact mul_le_mul_of_nonneg_left (hScore i) ((hr x).1 i)
        rw [←Finset.mul_sum] at hSum
        rw [←Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left hSum hF₀
      refine (ENNReal.ofReal_le_ofReal hDe).trans_eq ?_
      rw [ENNReal.ofReal_mul hP,ofReal_integral_eq_lintegral_ofReal hI hI₀]
    · rw [(m.mask t ht).van _ x.2 hXt,zero_mul,ENNReal.ofReal_zero]
      exact bot_le
  have hI (t β : ℝ) (ht : t ∈ Ioc 0 T) (hb : β ∈ U) :
      (∫⁻ x,Z ((t,β),x) ∂σ) =
        ENNReal.ofReal (RoundNormal.angularIHat n hn ρ A (β*t) (W ∘ radial n) ((W*F t) ∘ radial n)) := by
    let R x := F t x.val*(∑ i,r x i*a (β*t) x i)
    have hβ : 0 < β := (half_pos hη.1).trans hb.1
    have hl : 0 < β*t := mul_pos hβ ht.1
    obtain ⟨M,hM⟩ := hW.bdd
    obtain ⟨M₀,hM₀,hBounds⟩ := weak_scores_uniform_bound hn pair (T:=β*t) hl hW.meas.aemeasurable (le_max_left 0 M)
      (pair.2.2.1.2.1.mono fun x hx ↦ (hM x hx).trans (le_max_right _ _))
    have hj : Measurable (fun x : S => ((t,β),x)) := measurable_const.prodMk measurable_id
    have hmR : Measurable R := by
      unfold R
      exact (hFm.comp hj).mul (Finset.measurable_sum _ (fun i _ => (hrm i).mul ((hA i).comp hj)))
    have hRI : Integrable R σ := by
      refine Integrable.of_bound hmR.aestronglyMeasurable M₀ (ae_of_all _ fun x ↦ ?_)
      unfold R
      rw [norm_mul,Real.norm_of_nonneg ((m.mask t ht).pos x.val x.2)]
      refine (mul_le_of_le_one_left (norm_nonneg _) ((m.mask t ht).sup x.val x.2)).trans ?_
      calc
        _ ≤ ∑ i,‖r x i*a (β*t) x i‖ := norm_sum_le _ _
        _ ≤ ∑ i,r x i*M₀ := Finset.sum_le_sum fun i _ ↦ by
          rw [norm_mul,Real.norm_of_nonneg ((hr x).1 i)]
          exact mul_le_mul_of_nonneg_left ((hBounds (β*t) ⟨le_rfl,le_rfl⟩ x.val x.2).1 _
            (norm_sphereBivector hn x.2 (hν x i).1 (hν x i).2)) ((hr x).1 i)
        _ = _ := by rw [← Finset.sum_mul,(hr x).2,one_mul]
    have hRp : ∀ᵐ x ∂σ, 0 ≤ R x := ae_of_all _ fun x ↦
      mul_nonneg ((m.mask t ht).pos x.val x.2) (Finset.sum_nonneg fun i _ ↦ mul_nonneg ((hr x).1 i) (hPos _ hl x i))
    have he : (∫ x,R x ∂σ) = RoundNormal.angularIHat n hn ρ A (β*t) ((W*F t) ∘ radial n) (W ∘ radial n) := by
      have hh := common_short_angle_sample Q hl hW hWL (m.mask t ht).charge r ν hrm hνm (fun x ↦ (hr x).2) hB
      change (∫ x : S,F t x.val*(∑ i,r x i*weakMovingHeatedAngle n τ A Q.weight (β*t) x.val (e x i)) ∂σ) = _ at hh
      refine (integral_congr_ae (ae_of_all _ fun x ↦ ?_)).trans hh
      change F t x.val*(∑ i,r x i*a (β*t) x i) = _
      apply congrArg (F t x.val * ·)
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change r x i*weakMovingHeatedAngle n τ A W (β*t) x.val (e x i) =
        r x i*weakMovingHeatedAngle n τ A Q.weight (β*t) x.val (e x i)
      rw [weakMovingHeatedAngle_congr_ae hWL]
    change (∫⁻ x,ENNReal.ofReal (R x) ∂σ) = _
    rw [← ofReal_integral_eq_lintegral_ofReal hRI hRp,he]
    rw [← (actual_pair hn p pair _ (hW.mul (m.mask t ht).charge) hW).2,
      ← (actual_pair hn p pair _ hW (hW.mul (m.mask t ht).charge)).2]
    exact pair_comm hn _ ((rho_charge p pair).mul (hW.mul (m.mask t ht).charge)) ((rho_charge p pair).mul hW)
      (exterior_obs hn pair)
  have hCauchy : (∫⁻ t,∫⁻ x : S,ENNReal.ofReal (F t x.val*(∑ i,r x i*‖N t x i‖^2)) ∂σ ∂logTime T) ≤
      ∫⁻ t,ENNReal.ofReal P*(∫⁻ β in U,∫⁻ x,Z ((t,β),x) ∂σ) ∂logTime T := by
    apply lintegral_mono_ae
    filter_upwards [ae_time T] with t ht
    refine (lintegral_mono (hBound t ht)).trans_eq ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have hs : Measurable (fun z : ℝ×S ↦ Z ((t,z.1),z.2)) :=
      hZm.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
    have hss : Measurable (Function.uncurry (fun (x:S) (b:ℝ)=>Z ((t,b),x))) := hs.comp measurable_swap
    rw [lintegral_lintegral_swap (μ:=σ) (ν:=ζ) hss.aemeasurable]
    rfl
  refine hCauchy.trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,lintegral_lintegral_swap hZm.lintegral_prod_right'.aemeasurable]
  have hEnd : (∫⁻ β in U,∫⁻ t,∫⁻ x,Z ((t,β),x) ∂σ ∂logTime T) ≤ ENNReal.ofReal M*ζ univ := by
    calc
      _ ≤ ∫⁻ β in U,ENNReal.ofReal M := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with β hb
        have he : (∫⁻ t,∫⁻ x,Z ((t,β),x) ∂σ ∂logTime T) =
            mixedTime T β (RoundNormal.angularIHat n hn ρ A) W W F := by
          apply lintegral_congr_ae
          filter_upwards [ae_time T] with t ht
          exact hI t β ht hb
        change (∫⁻ t,∫⁻ x : S,Z ((t,β),x) ∂σ ∂logTime T)≤ENNReal.ofReal M
        rw [he]
        exact hAngle β ⟨(half_pos hη.1).trans hb.1,hb.2.trans hη.2⟩
      _ = _ := lintegral_const _
  refine (mul_le_mul_right hEnd _).trans_eq ?_
  have hζ : ζ univ = ENNReal.ofReal (η/2) := by
    rw [Measure.restrict_apply_univ,Real.volume_Ioc]
    congr 1
    ring
  rw [hζ,← ENNReal.ofReal_mul hM,← ENNReal.ofReal_mul hP]
  congr 1
  unfold P
  field_simp [hη.1.ne'] <;> ring

end YauGap.Geometry
