module

public import Gap.Geometry.CommonTimeEnergyBorel
public import Gap.Geometry.CommonW18a
public import Gap.Geometry.CommonTimeCutoffProjection

@[expose] public noncomputable section

open Filter MeasureTheory Set Function InnerProductSpace TensorProduct YauGap.Moving YauGap.Endpoint
  YauGap.Heat YauGap.Comparison
open scoped ContDiff Topology TensorProduct InnerProductSpace ENNReal

namespace YauGap.Geometry

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n} {s : ℝ}
  {hn : 0 < n} {p : RoundDensityBounds ρ} {pair : SmoothPair ρ A} {ι : Type*}
  {κ : Type*} [Fintype κ]

def commonTimeComponentValues (Q : CommonPhysicalSources hn p pair s ι)
    (h : ℝ → ℝ) (r : PhysicalSphere n → κ → ℝ) (ν : PhysicalSphere n → κ → Amb n)
    (t : ℝ) (x : PhysicalSphere n) : ℝ × ℝ × ℝ × ℝ × ℝ :=
  let τ := weighted ρ
  let e i := sphereBivector n x.val (ν x i)
  let V := scalePrimitive Q.scale t x.val/s
  let H := h V
  let E := movingPrimitiveEnergy A Q.scale t x.val
  (∑ i,r x i*(commonMovingTimeEnergyValue Q h t x.val (e i)).1,
   ∑ i,r x i*(commonMovingTimeEnergyValue Q h t x.val (e i)).2,
   H*(∑ i,r x i*(∫ l in Ioc t (cutoffTime t),movingHeatTimeDensity t l*
     weakMovingHeatedAngle n τ A Q.weight l x.val (e i))),
   H*E/Q.scale t x.val,(deriv h V/s)*E)

set_option maxHeartbeats 650000 in
theorem common_time_components_borel (Q : CommonPhysicalSources hn p pair s ι)
    (hs : 0 < s) {T : ℝ} (hTU : 2*T ≤ Q.U)
    {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h)
    (r : PhysicalSphere n → κ → ℝ) (ν : PhysicalSphere n → κ → Amb n)
    (hrm : ∀ i, Measurable (r · i)) (hνm : ∀ i, Measurable (ν · i)) :
    ∃ F : ℝ × PhysicalSphere n → ℝ × ℝ × ℝ × ℝ × ℝ, Measurable F ∧
      ∀ t ∈ Ioc 0 T, ∀ x : PhysicalSphere n,
        F (t,x) = commonTimeComponentValues Q h r ν t x := by
  let : MeasurableSpace (Amb n ⊗[ℝ] Amb n) := movingTensorMeasurableSpace n
  let : BorelSpace (Amb n ⊗[ℝ] Amb n) := movingTensorBorelSpace n
  let S := PhysicalSphere n
  let τ := weighted ρ
  let W := Q.weight
  let e i (x : S) := sphereBivector n x.val (ν x i)
  let P (q : ℝ × Amb n) := (scalePrimitive Q.scale q.1 q.2/s,
    s • (if q.1 ≤ Q.U then s⁻¹ • scalePrimitiveGradient Q.scale q.1 q.2 else 0))
  have hP : Measurable P := (common_primitive_borel Q hs).1.prodMk
    ((common_primitive_borel Q hs).2.const_smul s)
  obtain ⟨E,hE,hEE⟩ := common_time_energy_measurable Q hs T hTU hh
  have hW := (commonWeight_integrable Q hs.le).aemeasurable
  obtain ⟨hJ,_⟩ := averagedWeakScore_measurable hn pair hW
  let j (i : κ) (q : ℝ × S) := (q.1,q.2.val,e i q.2)
  have hj (i : κ) : Measurable (j i) := by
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
  let v₀ := Q.scale
  have hv₀ : Measurable (Function.uncurry v₀) := Q.scale_joint_measurable hs.le
  let v := Function.uncurry v₀ ∘ u
  have hv : Measurable v := hv₀.comp hu
  let f q := (P (u q)).1
  let d q := (P (u q)).2
  let eA (q : ℝ × S) := ⟪A q.2.val (d q),d q⟫_ℝ
  have hf : Measurable f := hP.fst.comp hu
  have hd : Measurable d := hP.snd.comp hu
  have hA : Measurable (fun q : ℝ × S => A q.2.val) :=
    pair.2.1.continuous.measurable.comp (measurable_subtypeVal.comp measurable_snd)
  have hAct : Continuous (fun p : End n × Amb n => p.1 p.2) := continuous_fst.clm_apply continuous_snd
  have hQ : Measurable eA := (hAct.measurable.comp (hA.prodMk hd)).inner hd
  have hB (G : MovingLinePoint n → ℝ) (hG : Measurable G) :
      Measurable (fun q : ℝ × S => ∑ i,r q.2 i*G (j i q)) :=
    Finset.measurable_sum _ fun i _ => ((hrm i).comp measurable_snd).mul (hG.comp (hj i))
  let U := fun q => ∑ i,r q.2 i*(E (j i q)).1
  let V := fun q => ∑ i,r q.2 i*(E (j i q)).2
  let L := fun q => h (f q)*(∑ i,r q.2 i*(∫ l in Ioc q.1 (cutoffTime q.1),
    movingHeatTimeDensity q.1 l*weakMovingHeatedAngle n τ A W l q.2.val (e i q.2)))
  let N := fun q => h (f q)*eA q/v q
  let D := fun q => deriv h (f q)/s*eA q
  have hp : Measurable (fun q => h (f q)) := hh.continuous.measurable.comp hf
  have hL : Measurable L := hp.mul (hB _ hJ)
  have hN : Measurable N := (hp.mul hQ).div hv
  have hD : Measurable D := (((measurable_deriv h).comp hf).div_const s).mul hQ
  refine ⟨fun q => (U q,V q,L q,N q,D q),(hB _ hE.fst).prodMk
    ((hB _ hE.snd).prodMk (hL.prodMk (hN.prodMk hD))),?_⟩
  intro t ht x
  have hjE (i : κ) := hEE t ht x.val (e i x)
  have htU : t ≤ Q.U := by linarith only [ht.1,ht.2,hTU]
  have hPE₀ : P (t,x.val) =
      (scalePrimitive Q.scale t x.val/s,scalePrimitiveGradient Q.scale t x.val) := by
    dsimp only [P]
    rw [if_pos htU,smul_smul,mul_inv_cancel₀ hs.ne',one_smul]
  unfold U V L N D f eA d j u commonTimeComponentValues
  simp only [hjE,hPE₀]
  rfl

end YauGap.Geometry
