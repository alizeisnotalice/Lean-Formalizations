module
public import Gap.Recovery.ActualPhaseP24Tail
public import Gap.Recovery.ActualPhaseScalarSliceCosts
public import Gap.Recovery.ActualPhaseScalarDerivativeBudget
public import Gap.Endpoint.VolumeHOneTimeGraph
public import Gap.Endpoint.WeakDefectPairLimit

@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Filter Set Geometry Endpoint Moving Selection Heat Mixed InnerProductSpace Limit
open scoped ENNReal ContDiff NNReal Topology InnerProductSpace
set_option maxHeartbeats 7500000
variable {I : ℕ→Input} {B : ℝ} {r : CommonTestResponses I B}
  {p : ∀ k,RoundDensityBounds (I k).ρ}
  {L : NNReal} {Nmin : ℕ→ℕ} {j : ℕ} {K : ℝ}
  {c T₀ α₀ : ℕ→ℝ} {hc : ∀ j,0<c j}
  {f : ℝ→ℝ} {Pgrad Ptens Pvol V D B₀ E : ℝ}

/-- The same actual retained P23 scalar test and its full log-time
weak derivative, with uniform intrinsic energy and vanishing mass. -/
theorem actual_phase_scalar_test_tail
    (Q : RecoverySelectedTail I r p L Nmin j K c T₀ α₀ hc f Pgrad Ptens Pvol V D B₀ E)
    (hZero : ∀ k j l,(Q.row k).O.N j≤l → (Q.row k).O.up j l=0 ∧ (Q.row k).O.un j l=0)
    (hj : 2≤j) (hK : 0<K) (hL : LipschitzWith L dyadicAmplitudeCutoff)
    {δ C : ℝ} {hδ : 0<δ} (hC : 0≤C) (S : ∀ k,ActualPhaseP18Data (Q.row k) δ C hδ)
    {a ε : ℝ} (ha : 0<a) (hε : 0<ε)
    (χ Φ : ℝ→ℝ) (hχ : ContDiff ℝ 2 χ) (hΦ : ContDiff ℝ ∞ Φ)
    (hχc : HasCompactSupport χ) (hΦc : HasCompactSupport Φ)
    (hχB : ∀ y,χ y∈Icc 0 1) (hχ₀ : ∀ y≤a,χ y=0)
    (Dset : ∀ k,ℕ→Set (ℝ×Amb (I (k+Q.offset)).dim)) (hD : ∀ k i,MeasurableSet (Dset k i))
    {X₀ : ℝ} (hX₀ : 0≤X₀)
    (hX : ∀ k,recoveryBracket (Q.row k).indices (Q.row k).list.weight (T₀ (k+Q.offset))
      (fun i t=>ENNReal.ofReal (phaseCenterAreaCost (r.s (k+Q.offset)) (Dset k) i t))≤ENNReal.ofReal X₀) :
    ∃ C₁≥0,∀ k,
      let n := (I (k+Q.offset)).dim
      let T := T₀ (k+Q.offset)
      let ν := dyadicLogTime (Q.row k).indices T
      let U := phaseDefectScalar (S k) ε (Dset k) χ Φ
      let W := phaseDefectScalarDerivative (S k) ε (Dset k) χ Φ
      let u (x : Amb n) := ∫ t,U (x,t) ∂ν
      let du (x : Amb n) := ∫ t,W (x,t) ∂ν
      MemLp W 2 ((round n).prod ν) ∧ VolumeHOne u du ∧
      massSq (weighted (I (k+Q.offset)).ρ) u≤C₁*T ∧
      (∫ x,⟪(I (k+Q.offset)).A x (du x),du x⟫_ℝ ∂weighted (I (k+Q.offset)).ρ)≤C₁ := by
  have hΦ₂ : ContDiff ℝ 2 Φ := hΦ.of_le (by simp)
  obtain ⟨Kp,hKp,hProf⟩ := exists_phase_defect_profile_bound χ Φ Φ hχ hΦ₂ hΦ₂ hχc hΦc hΦc
  have hKp₀ := zero_le_one.trans hKp
  obtain ⟨Cf,hCf,hLocal⟩ := actual_phase_scalar_slice_costs L j hj c hc hK hδ ha hε hKp₀
    χ Φ hχ.continuous hΦ.continuous hχB hχ₀ (fun x=>(hProf x).2.2.1)
  obtain ⟨Cb,hCb,hBase⟩ := actual_phase_defect_base_budget Q hZero hj hK hL hC S ha hε
    χ hχ hχc hχB hχ₀ Dset hD hX₀ hX
  let H := phaseExteriorOverlapBound/a
  have hH : 0≤H := by unfold H phaseExteriorOverlapBound; positivity
  let C₁ := H*(Cf*X₀+2*Kp^2*(Cb+4*H))
  have hC₁ : 0≤C₁ := by unfold C₁; positivity
  refine ⟨C₁,hC₁,?_⟩
  intro k n T ν U W u du
  let μ := round n
  let τ := weighted (I (k+Q.offset)).ρ
  let _ : IsProbabilityMeasure τ := (I (k+Q.offset)).pair.2.2.1.1
  let P := Q.row k
  let s := r.s (k+Q.offset)
  let R := P.indices
  let X := phaseCenterAreaCost s (Dset k)
  let S₀ : Set (PhaseProduct n) := {z|a<phaseProductValue (S k) z}
  have hs : 0<s := r.scale_pos _
  have hT := (Q.hT k).1
  have hS₀ : MeasurableSet S₀ := measurableSet_lt measurable_const (phaseProductValue_measurable (S k))
  have hOver : ∀ᵐ x ∂μ,ν {t|(x,t)∈S₀}≤ENNReal.ofReal H := phaseProduct_threshold_overlap (S k) ha
  have hAC : τ≪μ := withDensity_absolutelyContinuous _ _
  have hAC' : τ.prod ν≪μ.prod ν := hAC.prod Measure.AbsolutelyContinuous.rfl
  have hUS : ∀ᵐ z ∂μ.prod ν,z∉S₀→U z=0 := ae_of_all _ fun z hz=>
    phaseDefectScalar_zero (S k) ε (Dset k) hχ₀ z (le_of_not_gt hz)
  have hWS : ∀ᵐ z ∂μ.prod ν,z∉S₀→W z=0 := ae_of_all _ fun z hz=>
    phaseDefectScalarDerivative_zero (S k) ε (Dset k) (fun x=>(hχB x).1) hχ₀ z (le_of_not_gt hz)
  have hWeight : P.list.weight=(fun i=>ENNReal.ofReal ((amplitudeLevel i)^2)) := by
    funext i
    change ENNReal.ofReal (amplitudeLevel i)^2=_
    rw [ENNReal.ofReal_pow (amplitudeLevel_pos i).le]
  have hX' := hX k
  change recoveryBracket R P.list.weight T (fun i t=>ENNReal.ofReal (X i t))≤_ at hX'
  rw [hWeight] at hX'
  have hUm : Measurable U := phaseDefectScalar_measurable (S k) ε (hD k) hχ.continuous hΦ.continuous
  have hSl i (hi : i∈R) t (ht : t∈Ioc 0 T) :=
    hLocal I r p Nmin (Q.hJ k) P (Q.normal k) (S k) (Dset k) (hD k) i hi t ht
  have hRound i (hi : i∈R) t (ht : t∈Ioc 0 T) :
      (∫ x,‖U (x,i,t)‖^2 ∂μ)≤(Cf*T^2/s)*((amplitudeLevel i)^2*X i t) := by
    refine (hSl i hi t ht).2.2.1.trans ?_
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.1.le ht.2 2) hCf) hs.le)
      (mul_nonneg (sq_nonneg _) (phaseCenterAreaCost_nonneg hs.le (Dset k) i t))
  have hWeighted i (hi : i∈R) t (ht : t∈Ioc 0 T) :
      (∫ x,‖U (x,i,t)‖^2 ∂τ)≤(Cf*T)*((amplitudeLevel i)^2*X i t) :=
    (hSl i hi t ht).2.2.2.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left ht.2 hCf) (mul_nonneg (sq_nonneg _) (phaseCenterAreaCost_nonneg hs.le (Dset k) i t)))
  obtain ⟨hU,_⟩ := dyadic_product_square_cost μ R T (fun i=>(amplitudeLevel i)^2) (fun _=>sq_nonneg _)
    U hUm (div_nonneg (mul_nonneg hCf (sq_nonneg T)) hs.le) hX₀ X
    (phaseCenterAreaCost_measurable s (hD k)) hX' (fun i hi t ht=>(hSl i hi t ht).1) hRound
  obtain ⟨hUτ,hUmass⟩ := dyadic_product_square_cost τ R T (fun i=>(amplitudeLevel i)^2) (fun _=>sq_nonneg _)
    U hUm (mul_nonneg hCf hT.le) hX₀ X
    (phaseCenterAreaCost_measurable s (hD k)) hX' (fun i hi t ht=>(hSl i hi t ht).2.1) hWeighted
  obtain ⟨_,hMass⟩ := overlap_integral_memLp τ ν U hUτ S₀ hS₀ hH (hAC.ae_le hOver) (hAC'.ae_le hUS)
  let CΦ (z : PhaseProduct n) := Φ (phaseResponseArgument (r:=r) (k:=k+Q.offset) z)
  let Cder := phaseDefectScalarCoefficient (S k) ε (Dset k) χ Φ
  let Y := phaseDefectBase (S k) ε (Dset k) χ
  have hCΦm : Measurable CΦ := hΦ.continuous.measurable.comp phaseResponseArgument_measurable
  have hCderm : Measurable Cder := phaseDefectScalarCoefficient_measurable (S k) ε (hD k) hχ.continuous hΦ
  have hCΦB : ∀ᵐ z ∂μ.prod ν,|CΦ z|≤Kp := ae_of_all _ fun _=>(hProf _).2.2.1
  have hCderB : ∀ᵐ z ∂μ.prod ν,|Cder z|≤Kp := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (round_support n)] with z hz
    have hpB := exceptionalHeat_bound (zero_lt_two.trans_le (I (k+Q.offset)).dim_ge) hε (hD k z.2.1) z.2.2 hz
    have hcB := hχB (phaseProductValue (S k) z)
    unfold Cder phaseDefectScalarCoefficient phaseExceptionalValue
    rw [abs_mul,abs_mul,abs_of_nonneg hcB.1,abs_of_nonneg hpB.1]
    exact (mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) hcB.1) hpB.2).trans
      ((mul_le_of_le_one_right (abs_nonneg _) hcB.2).trans (hProf _).2.2.2.1)
  have hCderS : ∀ᵐ z ∂μ.prod ν,z∉S₀→Cder z=0 := by
    apply ae_of_all
    intro z hz
    unfold Cder phaseDefectScalarCoefficient
    rw [hχ₀ _ (le_of_not_gt hz),mul_zero,zero_mul]
  have hY : MemLp Y 2 (μ.prod ν) := (hBase k).1
  obtain ⟨hW,hWcost⟩ := phase_scalar_derivative_split_cost (I (k+Q.offset)).pair (p (k+Q.offset))
    (r.smooth (k+Q.offset)).2.1 ν S₀ hS₀ hH hOver Y hY (phaseDefectBase_measurable (S k) hε (hD k) hχ)
    CΦ Cder hCΦm hCderm hKp₀ hCΦB hCderB hCderS
  have hW' : MemLp W 2 (μ.prod ν) := hW
  have hE : energy τ (I (k+Q.offset)).A (r.a (k+Q.offset))≤4 := by
    have h := Q.hNorm k
    let b := smoothGraphMap n ⟨r.a (k+Q.offset),(r.smooth (k+Q.offset)).2.1⟩
    change (graphClipNorm (p (k+Q.offset)) (I (k+Q.offset)).pair s b)^2≤4 at h
    rw [graphClipNorm_square (zero_lt_two.trans_le (I (k+Q.offset)).dim_ge) (p (k+Q.offset))
      (I (k+Q.offset)).pair hs.le] at h
    have he : physicalGraphEnergy (p (k+Q.offset)) (I (k+Q.offset)).pair b=
        energy τ (I (k+Q.offset)).A (r.a (k+Q.offset)) :=
      smooth_graph_energy (zero_lt_two.trans_le (I (k+Q.offset)).dim_ge) (p (k+Q.offset))
        (I (k+Q.offset)).pair ⟨r.a (k+Q.offset),(r.smooth (k+Q.offset)).2.1⟩
    rw [he] at h
    linarith only [h,sq_nonneg ‖weightedH2Value (p (k+Q.offset)) b‖,mul_nonneg hs.le (sq_nonneg ‖roundH2Gradient b‖)]
  have hA : (∫ z,⟪(I (k+Q.offset)).A z.1 (W z),W z⟫_ℝ ∂τ.prod ν)≤2*Kp^2*(Cb+4*H) :=
    hWcost.trans (mul_le_mul_of_nonneg_left (add_le_add (hBase k).2.2
      (by simpa only [mul_comm H (4:ℝ)] using mul_le_mul_of_nonneg_left hE hH))
      (mul_nonneg (by norm_num) (sq_nonneg _)))
  have hSlice (z : ℕ×ℝ) (hz : z.1∈R ∧ z.2∈Ioc 0 T) :
      VolumeHOne (fun x=>U (x,z)) (fun x=>W (x,z)) :=
    phaseDefectScalar_slice (S k) hε (hD k) hχ hχc hΦ z.1 hz.1 z.2
  let q (z : ℕ×ℝ) : Lp ℝ 2 μ := if h : z.1∈R ∧ z.2∈Ioc 0 T then
    (hSlice z h).1.toLp _ else 0
  let d (z : ℕ×ℝ) : Form n := if h : z.1∈R ∧ z.2∈Ioc 0 T then
    (hSlice z h).2.1.toLp _ else 0
  have hq : ∀ᵐ z ∂ν,⇑(q z)=ᵐ[μ] fun x=>U (x,z) := by
    filter_upwards [ae_dyadic_logTime_mem R T] with z hz
    rw [show q z=(hSlice z hz).1.toLp _ by unfold q;exact dif_pos hz]
    exact (hSlice z hz).1.coeFn_toLp
  have hd : ∀ᵐ z ∂ν,⇑(d z)=ᵐ[μ] fun x=>W (x,z) := by
    filter_upwards [ae_dyadic_logTime_mem R T] with z hz
    rw [show d z=(hSlice z hz).2.1.toLp _ by unfold d;exact dif_pos hz]
    exact (hSlice z hz).2.1.coeFn_toLp
  have hGraph : ∀ᵐ z ∂ν,VolumeHOne (q z) (d z) := by
    filter_upwards [ae_dyadic_logTime_mem R T,hq,hd] with z hz hqz hdz
    exact volumeHOne_congr_ae (hSlice z hz) hqz.symm hdz.symm
  have hG : VolumeHOne u du := volumeHOne_overlap_time ν hU hW' q d hq hd hGraph S₀ hS₀ hH hOver hUS hWS
  have hInt := overlap_stress_integral ν (I (k+Q.offset)).pair hW' S₀ hS₀ hH hOver hWS hG.2.1
  have hdRep : ⇑(hG.2.1.toLp du)=ᵐ[τ] du := hAC.ae_le hG.2.1.coeFn_toLp
  have heq : intrinsic (I (k+Q.offset)).ρ (I (k+Q.offset)).A (hG.2.1.toLp du)=
      ∫ x,⟪(I (k+Q.offset)).A x (du x),du x⟫_ℝ ∂τ :=
    integral_congr_ae (hdRep.mono fun x hx=>congrArg (fun v : Amb n=>⟪(I (k+Q.offset)).A x v,v⟫_ℝ) hx)
  rw [heq] at hInt
  refine ⟨hW',hG,?_,?_⟩
  · change (∫ x,(u x)^2 ∂τ)≤_
    simp only [Real.norm_eq_abs,sq_abs] at hMass hUmass
    calc
      _ ≤ H*(∫ z,(U z)^2 ∂τ.prod ν) := hMass
      _ ≤ H*(Cf*T*X₀) := mul_le_mul_of_nonneg_left hUmass hH
      _ = (H*(Cf*X₀))*T := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_right (by positivity)) hH) hT.le
  · exact (hInt.trans (mul_le_mul_of_nonneg_left hA hH)).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (mul_nonneg hCf hX₀)) hH)

end YauGap.Recovery
