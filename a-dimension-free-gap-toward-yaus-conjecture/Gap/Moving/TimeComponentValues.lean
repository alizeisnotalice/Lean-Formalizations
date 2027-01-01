module

public import Gap.Moving.ActualPrimitiveMeasurable
public import Gap.Moving.ActualKeptAngleFubini
public import Gap.Angular.ActualSingleCurlTrajectory

@[expose] public noncomputable section

open MeasureTheory Set Filter Function InnerProductSpace
open scoped ContDiff InnerProductSpace TensorProduct YauGap.Moving

namespace YauGap.Moving

open YauGap.Heat YauGap.Comparison YauGap.Geometry

/-- The two integrated energies, the kept angle, the positive primitive
energy, and the signed primitive pairing for the same normal law. -/
def timeComponentValues {n : ℕ} {ι : Type*} [Fintype ι]
    (τ : Measure (Amb n)) (A : Amb n → End n) (W : Amb n → ℝ)
    (v : ℝ → Amb n → ℝ) (h : ℝ → ℝ) (s : ℝ)
    (r : PhysicalSphere n → ι → ℝ) (ν : PhysicalSphere n → ι → Amb n)
    (t : ℝ) (x : PhysicalSphere n) : ℝ × ℝ × ℝ × ℝ × ℝ :=
  let e i := sphereBivector n x.val (ν x i)
  let V := scalePrimitive v t x.val/s
  let H := h V
  let E := movingPrimitiveEnergy A v t x.val
  (∑ i,r x i*(movingTimeEnergyValue τ A W v h s t x.val (e i)).1,
   ∑ i,r x i*(movingTimeEnergyValue τ A W v h s t x.val (e i)).2,
   H*(∑ i,r x i*(∫ l in Ioc t (cutoffTime t),movingHeatTimeDensity t l*
     weakMovingHeatedAngle n τ A W l x.val (e i))),
   H*E/v t x.val,(deriv h V/s)*E)

set_option maxHeartbeats 3000000 in
theorem actual_time_components_borel {n : ℕ} {ι : Type*} [Fintype ι]
    {ρ : Amb n → ℝ} {A : Amb n → End n} {hn : 0 < n} {pair : SmoothPair ρ A}
    {s ε b M c C T : ℝ} (B : Band hn pair s ε b M c C T)
    {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h)
    (r : PhysicalSphere n → ι → ℝ) (ν : PhysicalSphere n → ι → Amb n)
    (hrm : ∀ i, Measurable (r · i)) (hνm : ∀ i, Measurable (ν · i)) :
    ∃ H : ℝ × PhysicalSphere n → ℝ × ℝ × ℝ × ℝ × ℝ, Measurable H ∧
      ∀ t ∈ Ioc 0 T, ∀ x : PhysicalSphere n,
        H (t,x) = timeComponentValues (weighted ρ) A
          (obstacleWeight b (weightedH2Value B.p B.u)) B.scale h s r ν t x := by
  let : MeasurableSpace (Amb n ⊗[ℝ] Amb n) := movingTensorMeasurableSpace n
  let : BorelSpace (Amb n ⊗[ℝ] Amb n) := movingTensorBorelSpace n
  let S := PhysicalSphere n
  let τ := weighted ρ
  let W := obstacleWeight b (weightedH2Value B.p B.u)
  let e i (x : S) := sphereBivector n x.val (ν x i)
  obtain ⟨P,hP,hPE⟩ := actual_primitive_value_gradient_measurable hn B.p pair B.hs B.hε B.hb B.hM
    B.u B.q B.hq B.hq₀ B.hu T B.hTU
  obtain ⟨E,hE,hEE⟩ := actual_moving_time_energy_measurable hn pair B.p B.hs B.hε B.hb B.hM
    B.u B.q B.hq B.hq₀ B.hu T B.hTU hh
  have huM : ∀ᵐ (x : Amb n) ∂τ, weightedH2Value B.p B.u x ≤ M := by
    filter_upwards [obstacle_solution_below hn B.p pair B.hs.le B.hε.le B.hu,B.hq] with x h₁ h₂
    exact h₁.trans ((le_abs_self _).trans h₂)
  have hW := (obstacleWeight_integrable B.p pair B.u b M huM).aemeasurable
  obtain ⟨hJ,_⟩ := averagedWeakScore_measurable hn pair hW
  let j (i : ι) (q : ℝ × S) := (q.1,q.2.val,e i q.2)
  have hj (i : ι) : Measurable (j i) := by
    let k : S → Amb n × Amb n := fun x => (x.val,ν x i)
    have hk : Measurable k :=
      (measurable_subtypeVal : Measurable (Subtype.val : S → Amb n)).prodMk (hνm i)
    have hl : Continuous (fun z : Amb n × Amb n => sphereBivector n z.1 z.2) :=
      sphereBivector_continuous continuous_fst continuous_snd
    have hlm : Measurable (fun z : Amb n × Amb n => sphereBivector n z.1 z.2) := hl.measurable
    have hkm : Measurable ((fun z : Amb n × Amb n => sphereBivector n z.1 z.2) ∘ k) := hlm.comp hk
    have hm : Measurable (e i) := hkm
    exact measurable_fst.prodMk ((measurable_subtypeVal.comp measurable_snd).prodMk (hm.comp measurable_snd))
  let u (q : ℝ × S) := (q.1,q.2.val)
  have hu : Measurable u := measurable_fst.prodMk (measurable_subtypeVal.comp measurable_snd)
  let v₀ : ℝ → Amb n → ℝ := fun t x => if t ∈ Ioo 0 (ε^2/32) then B.scale t x else 0
  have hv₀ : Measurable (Function.uncurry v₀) :=
    actual_single_scale_strip_borel hn B.p pair (b := b) B.hs B.hε B.hM B.u B.q B.hq B.hu
  let f q := (P (u q)).1/s
  let d q := (P (u q)).2
  let Q (q : ℝ × S) := ⟪A q.2.val (d q),d q⟫_ℝ
  have hf : Measurable f := (hP.fst.comp hu).div_const s
  have hd : Measurable d := hP.snd.comp hu
  have hA : Measurable (fun q : ℝ × S => A q.2.val) :=
    pair.2.1.continuous.measurable.comp (measurable_subtypeVal.comp measurable_snd)
  have hAct : Continuous (fun p : End n × Amb n => p.1 p.2) := continuous_fst.clm_apply continuous_snd
  have hQ : Measurable Q := (hAct.measurable.comp (hA.prodMk hd)).inner hd
  have hB (G : MovingLinePoint n → ℝ) (hG : Measurable G) :
      Measurable (fun q : ℝ × S => ∑ i,r q.2 i*G (j i q)) :=
    Finset.measurable_sum _ fun i _ => ((hrm i).comp measurable_snd).mul (hG.comp (hj i))
  let U := fun q => ∑ i,r q.2 i*(E (j i q)).1
  let V := fun q => ∑ i,r q.2 i*(E (j i q)).2
  let L := fun q => h (f q)*(∑ i,r q.2 i*(∫ l in Ioc q.1 (cutoffTime q.1),
    movingHeatTimeDensity q.1 l*weakMovingHeatedAngle n τ A W l q.2.val (e i q.2)))
  let N := fun q => h (f q)*Q q/v₀ q.1 q.2.val
  let D := fun q => deriv h (f q)/s*Q q
  have hp : Measurable (fun q => h (f q)) := hh.continuous.measurable.comp hf
  have hL : Measurable L := hp.mul (hB _ hJ)
  have hN : Measurable N := (hp.mul hQ).div (hv₀.comp hu)
  have hD : Measurable D := (((measurable_deriv h).comp hf).div_const s).mul hQ
  refine ⟨fun q => (U q,V q,L q,N q,D q),(hB _ hE.fst).prodMk
    ((hB _ hE.snd).prodMk (hL.prodMk (hN.prodMk hD))),?_⟩
  intro t ht x
  have hjE (i : ι) := hEE t ht x.val x.2 (e i x)
  have hPE₀ := hPE t ht x.val x.2
  have hv₀E : v₀ t x.val = B.scale t x.val :=
    ite_eq_left ⟨ht.1,by linarith only [(B.small ht).1,ht.1]⟩
  unfold U V L N D f Q d j u timeComponentValues
  simp only [hjE,hPE₀,hv₀E]
  rfl

end YauGap.Moving
