module

public import Gap.Endpoint.ActualCommonOverlap
public import Gap.Endpoint.ProjectionDualSum
public import Gap.Core.Transport.Local

@[expose] public noncomputable section

namespace YauGap.Endpoint

open MeasureTheory Filter Set Geometry Moving Selection Recovery Heat
open scoped ContDiff ENNReal Topology

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}
  {hn : 0 < n} {p : RoundDensityBounds ρ} {h : SmoothPair ρ A} {s : ℝ} {ι : Type*}

set_option maxHeartbeats 650000 in
private theorem common_band_logMass (S : CommonPhysicalSources hn p h s ι) {c C T : ℝ}
    (hs : 0 < s) (hc : 0 < c) (hcc : c ≤ C) (hT : 2*T ≤ S.U)
    {x : Amb n} (hx : ‖x‖ = Real.sqrt n) :
    (∫⁻ t, ({t | x ∈ centralBand c C s S.scale t} : Set ℝ).indicator
      (fun _ => (1:ℝ≥0∞)) t ∂logTime T) ≤
        ENNReal.ofReal (8*Real.log (C/c)+Real.log ((2^52 : ℝ)*C/c)/48) := by
  let g t := S.scale t x
  let D := {t | c*s ≤ g t ∧ g t ≤ C*s}
  let B := Ioc 0 T ∩ D
  have hg : Measurable g :=
    Measurable.of_uncurry_right (f := S.scale) (y := x) (S.scale_joint_measurable hs.le)
  have hB : MeasurableSet B :=
    measurableSet_Ioc.inter
      ((measurableSet_le (measurable_const (a := c*s)) hg).inter
        (measurableSet_le hg (measurable_const (a := C*s))))
  have hTime : ∀ᵐ t ∂logTime T, t ∈ Ioc 0 T :=
    (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioc)
  change (∫⁻ t,D.indicator (fun _ => (1:ℝ≥0∞)) t ∂logTime T) ≤ _
  have hEq : D.indicator (fun _ => (1:ℝ≥0∞)) =ᵐ[logTime T] B.indicator (fun _ => 1) := by
    filter_upwards [hTime] with t ht
    have he : t ∈ B ↔ t ∈ D := ⟨fun h => h.2,fun h => ⟨ht,h⟩⟩
    by_cases h : t ∈ D
    · rw [indicator_of_mem h,indicator_of_mem (he.mpr h)]
    · rw [indicator_of_notMem h,indicator_of_notMem (h ∘ he.mp)]
  rw [lintegral_congr_ae hEq,lintegral_indicator_const hB,one_mul,logTime_eq_log_coordinate B hB]
  have hSub : {ℓ : ℝ | Real.exp ℓ ∈ B ∧ Real.exp ℓ ≤ T} ⊆
      {ℓ : ℝ | Real.exp ℓ ≤ T ∧ c*s ≤ S.scale (Real.exp ℓ) x ∧ S.scale (Real.exp ℓ) x ≤ C*s} :=
    fun _ ht => ⟨ht.2,ht.1.2⟩
  exact (measure_mono hSub).trans (S.log_band_length hs hx hc hcc hT)

private theorem common_band_active_logOverlap (S : ℕ → CommonPhysicalSources hn p h s ι)
    (I : Finset ℕ) {c C T : ℝ} (hs : 0 < s) (hc : 0 < c) (hcc : c ≤ C)
    (hT : ∀ i ∈ I, 2*T ≤ (S i).U) (a : ℝ) {x : Amb n} (hx : ‖x‖ = Real.sqrt n) :
    (∑ i ∈ I, ∫⁻ t, ({t | a/amplitudeLevel i ∈ Icc (1/2:ℝ) 3 ∧
      x ∈ centralBand c C s (S i).scale t} : Set ℝ).indicator
      (fun _ => (1:ℝ≥0∞)) t ∂logTime T) ≤
        (3:ℝ≥0∞)*ENNReal.ofReal (8*Real.log (C/c)+Real.log ((2^52 : ℝ)*C/c)/48) := by
  classical
  let W := 8*Real.log (C/c)+Real.log ((2^52 : ℝ)*C/c)/48
  let A := I.filter fun i => a/amplitudeLevel i ∈ Icc (1/2:ℝ) 3
  let e (i : ℕ) := ({t | a/amplitudeLevel i ∈ Icc (1/2:ℝ) 3 ∧
    x ∈ centralBand c C s (S i).scale t} : Set ℝ).indicator (fun _ => (1:ℝ≥0∞))
  change (∑ i ∈ I,∫⁻ t,e i t ∂logTime T) ≤ 3*ENNReal.ofReal W
  have hEq : (∑ i ∈ A,∫⁻ t,e i t ∂logTime T) = ∑ i ∈ I,∫⁻ t,e i t ∂logTime T := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro i hi hia
    have hNot : a/amplitudeLevel i ∉ Icc (1/2:ℝ) 3 :=
      fun hz => hia (Finset.mem_filter.mpr ⟨hi,hz⟩)
    have hZero : e i = 0 := funext fun t =>
      Set.indicator_of_notMem (fun (hh : a/amplitudeLevel i ∈ Icc (1/2:ℝ) 3 ∧
        x ∈ centralBand c C s (S i).scale t) => hNot hh.1) _
    rw [hZero]
    exact lintegral_zero
  rw [← hEq]
  calc
    _ ≤ ∑ i ∈ A,ENNReal.ofReal W := by
      apply Finset.sum_le_sum
      intro i hi
      have hIa := Finset.mem_filter.mp hi
      have hEq' : e i = ({t | x ∈ centralBand c C s (S i).scale t} : Set ℝ).indicator
          (fun _ => (1:ℝ≥0∞)) := by
        dsimp only [e]
        rw [show {t | a/amplitudeLevel i ∈ Icc (1/2:ℝ) 3 ∧
          x ∈ centralBand c C s (S i).scale t} =
          {t | x ∈ centralBand c C s (S i).scale t} by ext t; simp only [mem_ofPred_eq,hIa.2,true_and]]
      rw [hEq']
      exact common_band_logMass (S i) hs hc hcc (hT i hIa.1) hx
    _ = (A.card:ℝ≥0∞)*ENNReal.ofReal W := by rw [Finset.sum_const,nsmul_eq_mul]
    _ ≤ _ := mul_le_mul' (by exact_mod_cast card_active_dyadic_amplitude I a) le_rfl

set_option maxHeartbeats 1400000 in
/-- A spatial density fixed across the time and amplitude labels can be
integrated over all active common moving bands with only the log-time
overlap cost, including densities of the original corrected tensors. -/
theorem common_amplitude_density_occupancy
    (S : ℕ → CommonPhysicalSources hn p h s ι) (I : Finset ℕ) {c C T : ℝ}
    (hs : 0 < s) (hc : 0 < c) (hcc : c ≤ C)
    (hT : ∀ i ∈ I, 2*T ≤ (S i).U)
    {μ : Measure (Amb n)} [IsFiniteMeasure μ] (hμ : ∀ᵐ x ∂μ, ‖x‖ = Real.sqrt n)
    {a : Amb n → ℝ} (ha : Measurable a) {D : Amb n → ℝ≥0∞} (hD : Measurable D) :
    let W := 8*Real.log (C/c)+Real.log ((2^52 : ℝ)*C/c)/48
    let E i t := {x | a x/amplitudeLevel i ∈ Icc (1/2:ℝ) 3 ∧
      x ∈ centralBand c C s (S i).scale t}
    (∑ i ∈ I, ∫⁻ t, ∫⁻ x in E i t,D x ∂μ ∂logTime T) ≤
      (3*ENNReal.ofReal W)*(∫⁻ x,D x ∂μ) := by
  let ν := logTime T
  let W := 8*Real.log (C/c)+Real.log ((2^52 : ℝ)*C/c)/48
  let L := {x : Amb n | ‖x‖ = Real.sqrt n}
  let E i t := {x | a x/amplitudeLevel i ∈ Icc (1/2:ℝ) 3 ∧
    x ∈ centralBand c C s (S i).scale t}
  let w i (t : ℝ) (x : Amb n) := (L ∩ E i t).indicator (fun _ => (1:ℝ≥0∞)) x
  let N i := {z : ℝ × Amb n | z.2 ∈ E i z.1}
  have hL : MeasurableSet L :=
    (isClosed_eq (continuous_norm (E := Amb n)) continuous_const).measurableSet
  have hNm (i : ℕ) : MeasurableSet (N i) := by
    have hA : Measurable (fun z : ℝ × Amb n => a z.2/amplitudeLevel i) :=
      (ha.comp measurable_snd).div_const _
    let g (z : ℝ × Amb n) := (S i).scale z.1 z.2
    have hg : Measurable g := (S i).scale_joint_measurable hs.le
    have hD₀ : MeasurableSet {z : ℝ × Amb n | c*s ≤ g z ∧ g z ≤ C*s} :=
      (measurableSet_le (measurable_const (a := c*s)) hg).inter
        (measurableSet_le hg (measurable_const (a := C*s)))
    change MeasurableSet (((fun z : ℝ × Amb n => a z.2/amplitudeLevel i) ⁻¹' Icc
      (1/2:ℝ) 3) ∩ {z : ℝ × Amb n | c*s ≤ g z ∧ g z ≤ C*s})
    exact (measurableSet_Icc.preimage hA).inter hD₀
  have hw (i : ℕ) (_ : i ∈ I) : Measurable (Function.uncurry (w i)) := by
    let J := ((Prod.snd : ℝ × Amb n → Amb n) ⁻¹' L) ∩ N i
    change Measurable (J.indicator (fun _ => (1:ℝ≥0∞)))
    exact measurable_const.indicator ((hL.preimage measurable_snd).inter (hNm i))
  have hPt (x : Amb n) : (∑ i ∈ I,∫⁻ t,w i t x ∂ν) ≤ (3:ℝ≥0∞)*ENNReal.ofReal W := by
    by_cases hx : x ∈ L
    · have hL (i : ℕ) (t : ℝ) : (w i t x) =
          ({t | a x/amplitudeLevel i ∈ Icc (1/2:ℝ) 3 ∧
            x ∈ centralBand c C s (S i).scale t} : Set ℝ).indicator (fun _ => (1:ℝ≥0∞)) t := by
        let B := {t | a x/amplitudeLevel i ∈ Icc (1/2:ℝ) 3 ∧
            x ∈ centralBand c C s (S i).scale t}
        change w i t x = B.indicator (fun _ => (1:ℝ≥0∞)) t
        by_cases hmem : x ∈ E i t
        · have hIn : x ∈ L ∩ E i t := ⟨hx,hmem⟩
          change (L ∩ E i t).indicator (fun _ => (1:ℝ≥0∞)) x = _
          rw [Set.indicator_of_mem hIn]
          exact (Set.indicator_of_mem (show t ∈ B from hmem) (fun _ => (1:ℝ≥0∞))).symm
        · have hNot : x ∉ L ∩ E i t := fun hm => hmem hm.2
          change (L ∩ E i t).indicator (fun _ => (1:ℝ≥0∞)) x = _
          rw [Set.indicator_of_notMem hNot]
          exact (Set.indicator_of_notMem (show t ∉ B from hmem) (fun _ => (1:ℝ≥0∞))).symm
      simp_rw [hL]
      exact common_band_active_logOverlap S I hs hc hcc hT (a x) hx
    · have hL (i : ℕ) (t : ℝ) : w i t x=0 := by
        have hNot : x ∉ L ∩ E i t := fun hm => hx hm.1
        exact Set.indicator_of_notMem hNot _
      simp only [hL,lintegral_zero,Finset.sum_const_zero,zero_le]
  have hSwap (i : ℕ) (hi : i ∈ I) :
      (∫⁻ t,∫⁻ x in E i t,D x ∂μ ∂ν) = ∫⁻ t,∫⁻ x,w i t x*D x ∂μ ∂ν := by
    apply lintegral_congr
    intro t
    have hE : MeasurableSet (E i t) := by
      change MeasurableSet ((fun x : Amb n => (t,x)) ⁻¹' N i)
      exact (hNm i).preimage (measurable_const.prodMk measurable_id)
    rw [← lintegral_indicator hE]
    apply lintegral_congr_ae
    filter_upwards [hμ] with x hx
    by_cases he : x ∈ E i t
    · have hIn : x ∈ L ∩ E i t := ⟨hx,he⟩
      rw [Set.indicator_of_mem he,show w i t x=1 from Set.indicator_of_mem hIn _,one_mul]
    · have hNot : x ∉ L ∩ E i t := fun h => he h.2
      rw [Set.indicator_of_notMem he,show w i t x=0 from Set.indicator_of_notMem hNot _,zero_mul]
  change (∑ i ∈ I,∫⁻ t,∫⁻ x in E i t,D x ∂μ ∂ν) ≤ _
  rw [Finset.sum_congr rfl hSwap]
  exact logTime_overlap_lintegral I T μ w D hD hw hPt

end YauGap.Endpoint
