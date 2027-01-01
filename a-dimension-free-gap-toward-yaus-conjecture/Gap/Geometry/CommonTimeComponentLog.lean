module

public import Gap.Geometry.CommonTimeComponentPositivity
public import Gap.Geometry.CommonTimeSpatialAbsorption
public import Gap.Moving.TimeEnergyIntegralSplit

@[expose] public noncomputable section

open Filter MeasureTheory Set InnerProductSpace TensorProduct YauGap.Moving YauGap.Endpoint YauGap.Comparison YauGap.Heat
open scoped ContDiff Topology TensorProduct InnerProductSpace ENNReal

namespace YauGap.Geometry

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n} {s : ℝ}
  {hn : 0 < n} {p : RoundDensityBounds ρ} {pair : SmoothPair ρ A} {ι κ : Type*} [Fintype κ]

set_option maxHeartbeats 2600000 in
/-- The actual common W19 time energy, integrated on the very same
normal law and true weighted physical measure as the mixed pairing. -/
theorem common_time_component_log (Q : CommonPhysicalSources hn p pair s ι)
    {a b T : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (B : Transport.Range Q (a/4) (96*b) T)
    (hT₁ : T ≤ 1) (hCut : 4*cutoffTime T ≤ Q.U)
    (hSmall₁ : (96*b)*(2^52:ℝ)*T^48 ≤ 1)
    (hSmall₂ : (96*b)*(2^196:ℝ)*T^36 ≤ 1)
    {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h) (hhC : HasCompactSupport h)
    (hRange : ∀ z, h z ∈ Icc (0:ℝ) 1) (hSupp : ∀ z ∉ Icc a b, h z = 0)
    (r : PhysicalSphere n → κ → ℝ) (ν : PhysicalSphere n → κ → Amb n)
    (hrm : ∀ i, Measurable (r · i)) (hνm : ∀ i, Measurable (ν · i))
    (hr : ∀ x, (∀ i, 0 ≤ r x i) ∧ ∑ i,r x i = 1)
    (hν : ∀ x i, ‖ν x i‖ = 1 ∧ ⟪x.val,ν x i⟫_ℝ = 0)
    (hB : ∀ x, ∑ i,r x i • rankOne ℝ (ν x i) (ν x i) = complement A x.val) :
    let S := PhysicalSphere n
    let σ := Q.law.comap (Subtype.val : S → Amb n)
    let μ := volume.restrict (Iic (Real.log T))
    let L := μ.prod σ
    let F := fun z : ℝ × S => commonTimeComponentValues Q h r ν (Real.exp z.1) z.2
    let J := fun z => (F z).2.2.1
    let U := fun z => (F z).2.2.2.1
    let D := fun z => (F z).2.2.2.2
    let R := fun z => (F z).1-J z-U z
    Integrable (fun z => (F z).1) L ∧ Integrable J L ∧ Integrable U L ∧
      Integrable D L ∧ Integrable R L ∧
      (∫ z,(F z).1 ∂L) = (∫ z,J z ∂L)+(∫ z,R z ∂L)+(∫ z,U z ∂L) ∧
      (1/1600:ℝ)*(∫ z,(F z).1 ∂L) ≤ (∫ z,J z ∂L)+(∫ z,R z ∂L)+(∫ z,D z ∂L) := by
  let : MeasurableSpace (Amb n ⊗[ℝ] Amb n) := movingTensorMeasurableSpace n
  let : BorelSpace (Amb n ⊗[ℝ] Amb n) := movingTensorBorelSpace n
  let S := PhysicalSphere n
  let σ := Q.law.comap (Subtype.val : S → Amb n)
  let μ := volume.restrict (Iic (Real.log T))
  let L := μ.prod σ
  let F := fun z : ℝ × S => commonTimeComponentValues Q h r ν (Real.exp z.1) z.2
  let E₁ := fun z => (F z).1
  let E₂ := fun z => (F z).2.1
  let J := fun z => (F z).2.2.1
  let U := fun z => (F z).2.2.2.1
  let D := fun z => (F z).2.2.2.2
  let R := fun z => E₁ z-J z-U z
  let : IsFiniteMeasure Q.law := ⟨(Q.law_mass_sq_budget B.hs.le).trans_lt ENNReal.ofReal_lt_top⟩
  have hS : MeasurableSet (PhysicalSphere n) := (isClosed_eq continuous_norm continuous_const).measurableSet
  have hMap : σ.map (Subtype.val : S → Amb n) = Q.law :=
    (map_comap_subtypeVal hS Q.law).trans
      (Measure.restrict_eq_self_of_ae_mem ((withDensity_absolutelyContinuous _ _).ae_le pair.2.2.1.2.1))
  let : IsFiniteMeasure σ := ⟨by
    rw [← show σ.map (Subtype.val : S → Amb n) univ = σ univ from by
      rw [Measure.map_apply measurable_subtypeVal MeasurableSet.univ,preimage_univ],hMap]
    exact measure_lt_top _ _⟩
  let e i (x : S) := sphereBivector n x.val (ν x i)
  have he (i : κ) : Measurable (e i) := by
    let k : S → Amb n × Amb n := fun x => (x.val,ν x i)
    have hk : Measurable k :=
      (measurable_subtypeVal : Measurable (Subtype.val : S → Amb n)).prodMk (hνm i)
    have hl : Continuous (fun z : Amb n × Amb n => sphereBivector n z.1 z.2) :=
      sphereBivector_continuous continuous_fst continuous_snd
    have hm : Measurable (fun z : Amb n × Amb n => sphereBivector n z.1 z.2) := hl.measurable
    have hmk : Measurable ((fun z : Amb n × Amb n => sphereBivector n z.1 z.2) ∘ k) := hm.comp hk
    exact hmk
  have her (i : κ) (x : S) : ‖e i x‖ = 1 :=
    norm_sphereBivector hn x.2 (hν x i).1 (hν x i).2
  have hrr (i : κ) (x : S) : r x i ∈ Icc (0:ℝ) 1 := ⟨(hr x).1 i,
    (Finset.single_le_sum (fun j _ => (hr x).1 j) (Finset.mem_univ i)).trans_eq (hr x).2⟩
  let f i (z : ℝ × S) := r z.2 i*(commonMovingTimeEnergyValue Q h (Real.exp z.1) z.2.val (e i z.2)).1
  let g i (z : ℝ × S) := r z.2 i*(commonMovingTimeEnergyValue Q h (Real.exp z.1) z.2.val (e i z.2)).2
  have hOne (i : κ) : Integrable (f i) L ∧ Integrable (g i) L ∧
      (1/1600:ℝ)*(∫ z,f i z ∂L) ≤ ∫ z,g i z ∂L := by
    obtain ⟨hf,hg,hfg⟩ := common_time_spatial_absorption Q ha hab B hT₁ hCut hSmall₁ hSmall₂
      hh hhC hRange hSupp (he i) (her i) (hrm i) (hrr i)
    refine ⟨hf,hg,?_⟩
    have hf₀ : Integrable (f i) (μ.prod σ) := hf
    have hg₀ : Integrable (g i) (μ.prod σ) := hg
    rw [show L = μ.prod σ from rfl,integral_prod _ hf₀,integral_prod _ hg₀]
    exact hfg
  have hi₁ : Integrable E₁ L := integrable_finsetSum _ fun i _ => (hOne i).1
  have hi₂ : Integrable E₂ L := integrable_finsetSum _ fun i _ => (hOne i).2.1
  have hAbs : (1/1600:ℝ)*(∫ z,E₁ z ∂L) ≤ ∫ z,E₂ z ∂L := by
    change (1/1600:ℝ)*(∫ z,∑ i,f i z ∂L) ≤ ∫ z,∑ i,g i z ∂L
    rw [integral_finsetSum _ (fun i _ => (hOne i).1),integral_finsetSum _ (fun i _ => (hOne i).2.1),
      Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => (hOne i).2.2
  obtain ⟨G,hG,hGE⟩ := common_time_components_borel Q B.hs B.hU hh r ν hrm hνm
  let P (z : ℝ × S) := G (Real.exp z.1,z.2)
  have hP : Measurable P := hG.comp
    ((Real.continuous_exp.measurable.comp measurable_fst).prodMk measurable_snd)
  have ht (w : ℝ) (hw : w ≤ Real.log T) : Real.exp w ∈ Ioc 0 T :=
    ⟨Real.exp_pos _,(Real.le_log_iff_exp_le B.hT).mp hw⟩
  have hMay : ∀ᵐ z ∂L, z.1 ∈ Iic (Real.log T) := by
    rw [show L = μ.prod σ from rfl,Measure.ae_prod_iff_ae_ae (measurable_fst measurableSet_Iic)]
    exact (ae_restrict_mem measurableSet_Iic).mono fun _ hw => ae_of_all _ fun _ => hw
  have hEqAE : P =ᵐ[L] F := hMay.mono fun z hz => hGE _ (ht z.1 hz) z.2
  have hj : AEStronglyMeasurable J L :=
    hP.snd.snd.fst.aestronglyMeasurable.congr (hEqAE.mono fun _ h => congrArg (fun y => y.2.2.1) h)
  have hu : AEStronglyMeasurable U L :=
    hP.snd.snd.snd.fst.aestronglyMeasurable.congr (hEqAE.mono fun _ h => congrArg (fun y => y.2.2.2.1) h)
  have hrm' : AEStronglyMeasurable R L := (hi₁.aestronglyMeasurable.sub hj).sub hu
  have hRel : ∀ᵐ z ∂L, 0 ≤ J z ∧ 0 ≤ R z ∧ 0 ≤ U z ∧ E₁ z = J z+R z+U z ∧ E₂ z = J z+R z+D z :=
    hMay.mono fun z hz => by
      have htz := ht z.1 hz
      have hb := ha.trans_le hab
      have htzU : 2*Real.exp z.1 ≤ Q.U := (mul_le_mul_of_nonneg_left htz.2 (by norm_num)).trans B.hU
      have hSm : (96*b)*(2^52:ℝ)*(Real.exp z.1)^48 ≤ 1 :=
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ htz.1.le htz.2 48) (by positivity)).trans hSmall₁
      have hh := common_time_components_pos Q B.hs ha htz.1 htzU hSm h hRange hSupp r ν hr hν hB z.2
      exact ⟨hh.1,hh.2.2.1,hh.2.1,by unfold R; ring,hh.2.2.2.1⟩
  obtain ⟨hJi,hRi,hUi,hDi,h₁,h₂⟩ := time_energy_integral_split hi₁ hi₂ hj hrm' hu hRel
  exact ⟨hi₁,hJi,hUi,hDi,hRi,h₁,hAbs.trans_eq h₂⟩

end YauGap.Geometry
