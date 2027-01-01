module
public import Gap.Recovery.ActualPhaseDefectCostFields
public import Gap.Endpoint.CommonCoefficientProductError

@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Filter Set Geometry Endpoint Moving Selection Heat Mixed InnerProductSpace Transport
open scoped ENNReal ContDiff NNReal Topology InnerProductSpace
set_option maxHeartbeats 7000000
variable {I : ℕ→Input} {B : ℝ} {r : CommonTestResponses I B}
  {p : ∀ k,RoundDensityBounds (I k).ρ}
  {L : NNReal} {Nmin : ℕ→ℕ} {j : ℕ} {K : ℝ}
  {c T₀ α₀ : ℕ→ℝ} {hc : ∀ j,0<c j}
  {f : ℝ→ℝ} {Pgrad Ptens Pvol V D B₀ E : ℝ}

/-- All three original P24 physical exterior budgets on the actual
common recovery tail. At fixed coefficient order the constant precedes
every input row and the actual exceptional set. -/
theorem actual_phase_defect_exterior_tail
    (Q : RecoverySelectedTail I r p L Nmin j K c T₀ α₀ hc f Pgrad Ptens Pvol V D B₀ E)
    (hZero : ∀ k j l,(Q.row k).O.N j≤l → (Q.row k).O.up j l=0 ∧ (Q.row k).O.un j l=0)
    (hj : 2≤j) (hK : 0<K) (hL : LipschitzWith L dyadicAmplitudeCutoff)
    {δ C : ℝ} {hδ : 0<δ} (hC : 0≤C) (S : ∀ k,ActualPhaseP18Data (Q.row k) δ C hδ)
    {a ε Kp : ℝ} (ha : 0<a) (hε : 0<ε) (hKp : 1≤Kp)
    (χ Φ ζloc : ℝ→ℝ) (hχ : ContDiff ℝ 2 χ) (hΦ : ContDiff ℝ 2 Φ) (hζ : ContDiff ℝ 2 ζloc)
    (hχc : HasCompactSupport χ) (hΦc : HasCompactSupport Φ) (hζc : HasCompactSupport ζloc)
    (hχB : ∀ y,χ y∈Icc 0 1) (hχ₀ : ∀ y≤a,χ y=0)
    (hProf : ∀ y,|χ y|≤Kp ∧ |deriv χ y|≤Kp ∧ |Φ y|≤Kp ∧ |deriv Φ y|≤Kp ∧
      |ζloc y|≤Kp ∧ |deriv ζloc y|≤Kp)
    {ℓ : ℕ} (hℓ : 0<ℓ)
    (Dset : ∀ k,ℕ→Set (ℝ×Amb (I (k+Q.offset)).dim)) (hD : ∀ k i,MeasurableSet (Dset k i))
    {X₀ : ℝ} (hX₀ : 0≤X₀)
    (hX : ∀ k,recoveryBracket (Q.row k).indices (Q.row k).list.weight (T₀ (k+Q.offset))
      (fun i t=>ENNReal.ofReal (phaseCenterAreaCost (r.s (k+Q.offset)) (Dset k) i t))≤ENNReal.ofReal X₀) :
    ∃ C₁≥0,∀ k,
      let n := (I (k+Q.offset)).dim
      let T := T₀ (k+Q.offset)
      let ν := dyadicLogTime (Q.row k).indices T
      ∃ F : DyadicExteriorFamily n (Q.row k).indices T,
        F.form=phaseDefectForm (S k) ℓ ε (Dset k) χ Φ ζloc ∧
        F.derivative=phaseDefectExterior (S k) ℓ ε (Dset k) χ Φ ζloc ∧
        r.s (k+Q.offset)*(∫ z,‖F.form z‖^2 ∂(round n).prod ν)≤C₁*T ∧
        r.s (k+Q.offset)*(∫ z,‖F.derivative z‖^2 ∂(round n).prod ν)≤C₁ ∧
        (∫ z,⟪(I (k+Q.offset)).A z.1 (F.form z),F.form z⟫_ℝ ∂(weighted (I (k+Q.offset)).ρ).prod ν)≤C₁ := by
  obtain ⟨Cf,hCf,hLocal⟩ := actual_phase_defect_slices_uniform L j hj c hc hK hδ ha hε hKp χ Φ ζloc
    hχ hΦ hζ hχc hΦc hζc hχB hχ₀ hProf hℓ
  obtain ⟨W,hW,hP22⟩ := actual_phase_P22_selected_tail Q hZero hL S hℓ
  let Wr := W.toReal
  have hWr : 0≤Wr := ENNReal.toReal_nonneg
  have hWeq : ENNReal.ofReal Wr=W := ENNReal.ofReal_toReal hW.ne
  let C₁ := Cf*(X₀+C+2*Wr)
  have hC₁ : 0≤C₁ := by unfold C₁; positivity
  refine ⟨C₁,hC₁,?_⟩
  intro k n T ν
  let P := Q.row k
  let R := P.indices
  let s := r.s (k+Q.offset)
  have hs : 0<s := r.scale_pos (k+Q.offset)
  have hT : 0<T := (Q.hT k).1
  have hT₁ : T≤1 := (Q.hT k).2.trans (by norm_num)
  let X := phaseCenterAreaCost s (Dset k)
  let E₀ := phaseDefectStressCost (S k)
  let WJ := phaseDefectWedgeCost (S k) (P.O.signedDomain ℓ)
  let WH := phaseDefectWedgeCost (S k) (P.O.tailDomain ℓ)
  let U₀ := X
  let U₁ i t := X i t+E₀ i t
  let U₂ i t := X i t+WJ i t+WH i t
  have hXm i := phaseCenterAreaCost_measurable s (hD k) i
  have hEm i := phaseDefectStressCost_measurable (S k) i
  have hWJm i := phaseDefectWedgeCost_measurable (S k) (P.O.signedDomain ℓ) i
  have hWHm i := phaseDefectWedgeCost_measurable (S k) (P.O.tailDomain ℓ) i
  have hXn i t := phaseCenterAreaCost_nonneg hs.le (Dset k) i t
  have hEn i t := phaseDefectStressCost_nonneg (S k) i t
  have hWJn i t := phaseDefectWedgeCost_nonneg (S k) (P.O.signedDomain ℓ) i t
  have hWHn i t := phaseDefectWedgeCost_nonneg (S k) (P.O.tailDomain ℓ) i t
  have hWJ : recoveryBracket R P.list.weight T (fun i t=>ENNReal.ofReal (WJ i t))≤W := by
    refine (recoveryBracket_mono_ae R P.list.weight T ?_).trans (hP22 k).1
    intro i hi
    apply ae_of_all
    intro t
    change ENNReal.ofReal (phaseDefectWedgeCost (S k) (P.O.signedDomain ℓ) i t)≤_
    rw [phaseDefectWedgeCost_eq (S k) (P.O.signedDomain ℓ) i hi t]
  have hWH : recoveryBracket R P.list.weight T (fun i t=>ENNReal.ofReal (WH i t))≤W := by
    refine (recoveryBracket_mono_ae R P.list.weight T ?_).trans (hP22 k).2
    intro i hi
    apply ae_of_all
    intro t
    change ENNReal.ofReal (phaseDefectWedgeCost (S k) (P.O.tailDomain ℓ) i t)≤_
    rw [phaseDefectWedgeCost_eq (S k) (P.O.tailDomain ℓ) i hi t]
  have hE := phaseDefectStressCost_budget (S k)
  have hU₁ : recoveryBracket R P.list.weight T (fun i t=>ENNReal.ofReal (U₁ i t))≤ENNReal.ofReal (X₀+C) := by
    have he : (fun i t=>ENNReal.ofReal (U₁ i t))=
        fun i t=>ENNReal.ofReal (X i t)+ENNReal.ofReal (E₀ i t) := by
      funext i t
      exact ENNReal.ofReal_add (hXn i t) (hEn i t)
    rw [he,recoveryBracket_add R P.list.weight T (fun i _=>(hXm i).ennreal_ofReal),ENNReal.ofReal_add hX₀ hC]
    exact add_le_add (hX k) hE
  have hU₂ : recoveryBracket R P.list.weight T (fun i t=>ENNReal.ofReal (U₂ i t))≤ENNReal.ofReal (X₀+2*Wr) := by
    have he : (fun i t=>ENNReal.ofReal (U₂ i t))=
        fun i t=>ENNReal.ofReal (X i t)+ENNReal.ofReal (WJ i t)+ENNReal.ofReal (WH i t) := by
      funext i t
      unfold U₂
      rw [ENNReal.ofReal_add (add_nonneg (hXn i t) (hWJn i t)) (hWHn i t),
        ENNReal.ofReal_add (hXn i t) (hWJn i t)]
    rw [he,recoveryBracket_add R P.list.weight T
      (F:=fun i t=>ENNReal.ofReal (X i t)+ENNReal.ofReal (WJ i t))
      (G:=fun i t=>ENNReal.ofReal (WH i t))
      (fun i _=>((hXm i).ennreal_ofReal.add (hWJm i).ennreal_ofReal)),
      recoveryBracket_add R P.list.weight T (fun i _=>(hXm i).ennreal_ofReal),show X₀+2*Wr=X₀+Wr+Wr by ring,
      ENNReal.ofReal_add (add_nonneg hX₀ hWr) hWr,ENNReal.ofReal_add hX₀ hWr,hWeq]
    exact add_le_add (add_le_add (hX k) hWJ) hWH
  have hSlices (z : ℕ×ℝ) (hz : z.1∈R ∧ z.2∈Ioc 0 T) :=
    hLocal I r p Nmin (Q.hJ k) P (Q.normal k) (hZero k ℓ) (S k) (Dset k) (hD k)
      z.1 hz.1 z.2 hz.2 (hz.2.2.trans hT₁)
  choose q₀ d₀ hq₀ hd₀ hExt₀ hV₀ hA₀ hD₀ using hSlices
  let q (z : ℕ×ℝ) : Form n := if h : z.1∈R ∧ z.2∈Ioc 0 T then q₀ z h else 0
  let d (z : ℕ×ℝ) : Two n := if h : z.1∈R ∧ z.2∈Ioc 0 T then d₀ z h else 0
  have hq i (hi : i∈R) t (ht : t∈Ioc 0 T) :
      ⇑(q (i,t))=ᵐ[round n] fun x=>phaseDefectForm (S k) ℓ ε (Dset k) χ Φ ζloc (x,i,t) := by
    rw [show q (i,t)=q₀ (i,t) ⟨hi,ht⟩ by unfold q; exact dif_pos ⟨hi,ht⟩]
    exact hq₀ (i,t) ⟨hi,ht⟩
  have hd i (hi : i∈R) t (ht : t∈Ioc 0 T) :
      ⇑(d (i,t))=ᵐ[round n] fun x=>phaseDefectExterior (S k) ℓ ε (Dset k) χ Φ ζloc (x,i,t) := by
    rw [show d (i,t)=d₀ (i,t) ⟨hi,ht⟩ by unfold d; exact dif_pos ⟨hi,ht⟩]
    exact hd₀ (i,t) ⟨hi,ht⟩
  have hExt i (hi : i∈R) t (ht : t∈Ioc 0 T) : Exterior (q (i,t)) (d (i,t)) := by
    rw [show q (i,t)=q₀ (i,t) ⟨hi,ht⟩ by unfold q; exact dif_pos ⟨hi,ht⟩,
      show d (i,t)=d₀ (i,t) ⟨hi,ht⟩ by unfold d; exact dif_pos ⟨hi,ht⟩]
    exact hExt₀ (i,t) ⟨hi,ht⟩
  have hV i (hi : i∈R) t (ht : t∈Ioc 0 T) :
      ‖q (i,t)‖^2≤(Cf*T/s)*((amplitudeLevel i)^2*U₀ i t) := by
    rw [show q (i,t)=q₀ (i,t) ⟨hi,ht⟩ by unfold q; exact dif_pos ⟨hi,ht⟩]
    have he := hV₀ (i,t) ⟨hi,ht⟩
    change (s/t)*‖q₀ (i,t) ⟨hi,ht⟩‖^2≤Cf*((amplitudeLevel i)^2*X i t) at he
    have hN : 0≤(amplitudeLevel i)^2*X i t := mul_nonneg (sq_nonneg _) (hXn i t)
    calc
      _ = (t/s)*((s/t)*‖q₀ (i,t) ⟨hi,ht⟩‖^2) := by field_simp [hs.ne',ht.1.ne']
      _ ≤ (t/s)*(Cf*((amplitudeLevel i)^2*X i t)) := mul_le_mul_of_nonneg_left he (div_nonneg ht.1.le hs.le)
      _ ≤ (T/s)*(Cf*((amplitudeLevel i)^2*X i t)) :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ht.2 hs.le) (mul_nonneg hCf hN)
      _ = _ := by unfold U₀; ring
  have hA i (hi : i∈R) t (ht : t∈Ioc 0 T) :
      intrinsic (I (k+Q.offset)).ρ (I (k+Q.offset)).A (q (i,t))≤Cf*((amplitudeLevel i)^2*U₁ i t) := by
    rw [show q (i,t)=q₀ (i,t) ⟨hi,ht⟩ by unfold q; exact dif_pos ⟨hi,ht⟩]
    have he := hA₀ (i,t) ⟨hi,ht⟩
    unfold U₁ E₀
    rw [phaseDefectStressCost_eq (S k) i hi t]
    exact he
  have hD' i (hi : i∈R) t (ht : t∈Ioc 0 T) :
      ‖d (i,t)‖^2≤(Cf/s)*((amplitudeLevel i)^2*U₂ i t) := by
    rw [show d (i,t)=d₀ (i,t) ⟨hi,ht⟩ by unfold d; exact dif_pos ⟨hi,ht⟩]
    have he := hD₀ (i,t) ⟨hi,ht⟩
    have hEJ : WJ i t=s*(∫ x,‖wedgeComponents (roundH2Gradient (P.O.signedDomain ℓ i) x)
          (roundH2Gradient ((S k).second.domain i t) x)‖^2 ∂round n) := by
      unfold WJ phaseDefectWedgeCost
      apply congrArg (s*·)
      apply integral_congr_ae
      filter_upwards [(phaseProduct_slice (S k) i hi t).2] with x hx
      rw [← hx]
    have hEH : WH i t=s*(∫ x,‖wedgeComponents (roundH2Gradient (P.O.tailDomain ℓ i) x)
          (roundH2Gradient ((S k).second.domain i t) x)‖^2 ∂round n) := by
      unfold WH phaseDefectWedgeCost
      apply congrArg (s*·)
      apply integral_congr_ae
      filter_upwards [(phaseProduct_slice (S k) i hi t).2] with x hx
      rw [← hx]
    change s*‖d₀ (i,t) ⟨hi,ht⟩‖^2≤Cf*((amplitudeLevel i)^2*(X i t+
      s*((∫ x,‖wedgeComponents (roundH2Gradient (P.O.signedDomain ℓ i) x) (roundH2Gradient ((S k).second.domain i t) x)‖^2 ∂round n)+
       ∫ x,‖wedgeComponents (roundH2Gradient (P.O.tailDomain ℓ i) x) (roundH2Gradient ((S k).second.domain i t) x)‖^2 ∂round n))) at he
    have heW : s*((∫ x,‖wedgeComponents (roundH2Gradient (P.O.signedDomain ℓ i) x) (roundH2Gradient ((S k).second.domain i t) x)‖^2 ∂round n)+
       ∫ x,‖wedgeComponents (roundH2Gradient (P.O.tailDomain ℓ i) x) (roundH2Gradient ((S k).second.domain i t) x)‖^2 ∂round n)=WJ i t+WH i t := by
      rw [mul_add,← hEJ,← hEH]
    rw [heW,← add_assoc] at he
    change s*‖d₀ (i,t) ⟨hi,ht⟩‖^2≤Cf*((amplitudeLevel i)^2*U₂ i t) at he
    calc
      _ = s⁻¹*(s*‖d₀ (i,t) ⟨hi,ht⟩‖^2) := by field_simp [hs.ne']
      _ ≤ s⁻¹*(Cf*((amplitudeLevel i)^2*U₂ i t)) := mul_le_mul_of_nonneg_left he (inv_nonneg.mpr hs.le)
      _ = _ := by ring
  have hWeight : P.list.weight=(fun i=>ENNReal.ofReal ((amplitudeLevel i)^2)) := by
    funext i
    change ENNReal.ofReal (amplitudeLevel i)^2=_
    rw [ENNReal.ofReal_pow (amplitudeLevel_pos i).le]
  have hX' := hX k
  change recoveryBracket R P.list.weight T (fun i t=>ENNReal.ofReal (U₀ i t))≤_ at hX'
  rw [hWeight] at hX' hU₁ hU₂
  obtain ⟨F,hF,hFD,hV',hA',hD'⟩ := dyadic_exterior_actual_three_costs (p (k+Q.offset)) (I (k+Q.offset)).pair
    R T (fun i=>(amplitudeLevel i)^2) (fun _=>sq_nonneg _)
    (phaseDefectForm (S k) ℓ ε (Dset k) χ Φ ζloc)
    (phaseDefectExterior (S k) ℓ ε (Dset k) χ Φ ζloc)
    (phaseDefectForm_measurable (S k) ℓ hε (hD k) hχ hΦ.continuous hζ.continuous)
    (phaseDefectExterior_measurable (S k) ℓ hε (hD k) hχ hΦ hζ)
    q d hq hd hExt
    (div_nonneg (mul_nonneg hCf hT.le) hs.le) hCf (div_nonneg hCf hs.le)
    hX₀ (add_nonneg hX₀ hC) (add_nonneg hX₀ (mul_nonneg (by norm_num : (0:ℝ)≤2) hWr))
    U₀ U₁ U₂ hXm (fun i=>(hXm i).add (hEm i)) (fun i=>((hXm i).add (hWJm i)).add (hWHm i))
    hX' hU₁ hU₂ hV hA hD'
  refine ⟨F,hF,hFD,?_,?_,?_⟩
  · calc
      _ ≤ s*(Cf*T/s*X₀) := mul_le_mul_of_nonneg_left hV' hs.le
      _ = (Cf*X₀)*T := by field_simp [hs.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith only [hC,hWr]) hCf) hT.le
  · calc
      _ ≤ s*(Cf/s*(X₀+2*Wr)) := mul_le_mul_of_nonneg_left hD' hs.le
      _ = Cf*(X₀+2*Wr) := by field_simp [hs.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith only [hC]) hCf
  · exact hA'.trans (mul_le_mul_of_nonneg_left (by linarith only [hWr]) hCf)

end YauGap.Recovery
