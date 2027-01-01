module

public import Gap.Geometry.PhysicalWeakAngularTime

/-! # Joint measurable W20 on variable physical sources and time endpoints -/

@[expose] public noncomputable section

open Filter MeasureTheory Set InnerProductSpace YauGap.Recovery YauGap.Selection YauGap.Endpoint
open scoped ContDiff Topology InnerProductSpace

namespace YauGap.Geometry

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n} {Y : Type*} [MeasurableSpace Y]

set_option maxHeartbeats 1500000 in
theorem physical_angular_sources_borel (h : SmoothPair ρ A)
    {G : Y → Amb n → ℝ} {D : Y → Amb n → Amb n}
    (hG : Measurable (Function.uncurry G)) (hD : Measurable (Function.uncurry D)) :
    Measurable (fun q : Y × Amb n => (ρ*G q.1) q.2) ∧
    Measurable (fun q : Y × Amb n => angularWeakGradient ρ (G q.1) (D q.1) q.2) ∧
    Measurable (fun q : Y × Amb n => tensorCoordinates (normalChargeTensor ρ A (G q.1) q.2)) ∧
    Measurable (fun q : Y × Amb n => ρ q.2 • A q.2 (D q.1 q.2)) ∧
    Measurable (fun q : Y × Amb n => angularWeakCurl ρ (G q.1) A (D q.1) q.2) := by
  have hρ := h.1.continuous.measurable.comp (measurable_snd : Measurable (Prod.snd : Y × Amb n → Amb n))
  have hρD := (contDiff_gradS h.1).continuous.measurable.comp
    (measurable_snd : Measurable (Prod.snd : Y × Amb n → Amb n))
  have hB := (continuous_complement h.2.1.continuous).measurable.comp
    (measurable_snd : Measurable (Prod.snd : Y × Amb n → Amb n))
  have hCB := (roundCurlRankThree_contDiff (contDiff_proj.sub h.2.1)).continuous.measurable.comp
    (measurable_snd : Measurable (Prod.snd : Y × Amb n → Amb n))
  have hA : Continuous (fun q : Amb n × Amb n => A q.1 q.2) :=
    (h.2.1.continuous.comp continuous_fst).clm_apply continuous_snd
  have hAD := hA.measurable.comp ((measurable_snd : Measurable (Prod.snd : Y × Amb n → Amb n)).prodMk hD)
  have hS := hρ.mul hG
  have hGrad : Measurable (fun q : Y × Amb n => angularWeakGradient ρ (G q.1) (D q.1) q.2) :=
    (hρ.smul hD).add (hG.smul hρD)
  refine ⟨hS,hGrad,?_,hρ.smul hAD,?_⟩
  · unfold normalChargeTensor
    exact (tensorCoordinatesCLM n).continuous.measurable.comp (hS.smul hB)
  · have hWedge : Continuous (fun z : Amb n × End n => wedgeRankThree z.1 z.2) := continuous_wedgeRankThree
    let j : Y × Amb n → Amb n × End n := fun q =>
      (angularWeakGradient ρ (G q.1) (D q.1) q.2,complement A q.2)
    have hj : Measurable j := hGrad.prodMk hB
    have hW : Measurable ((fun z : Amb n × End n => wedgeRankThree z.1 z.2) ∘ j) :=
      hWedge.measurable.comp hj
    exact (hS.smul hCB).add hW

set_option maxHeartbeats 1300000 in
theorem physical_angular_time_borel (hn : 0 < n) (h : SmoothPair ρ A)
    {G W : Y → Amb n → ℝ} {dG dW : Y → Amb n → Amb n}
    (hG : Measurable (Function.uncurry G)) (hW : Measurable (Function.uncurry W))
    (hdG : Measurable (Function.uncurry dG)) (hdW : Measurable (Function.uncurry dW))
    (hG₁ : ∀ y,VolumeHOne (G y) (dG y)) (hW₁ : ∀ y,VolumeHOne (W y) (dW y))
    {a b : Y → ℝ} (ha : Measurable a) (hb : Measurable b) (hab : ∀ y,a y ≤ b y) :
    Measurable (fun y => physicalAngularBoundary hn ρ A (b y) (G y) (W y)) ∧
      Measurable (fun y => physicalAngularTimeForm hn ρ A (a y) (b y) (G y) (W y) (dG y) (dW y)) := by
  obtain ⟨hGs,hGd,hGt,hGr,hGc⟩ := physical_angular_sources_borel h hG hdG
  obtain ⟨hWs,hWd,hWt,hWr,hWc⟩ := physical_angular_sources_borel h hW hdW
  let Gs y := ρ*G y
  let Ws y := ρ*W y
  let Gt y x := tensorCoordinates (normalChargeTensor ρ A (G y) x)
  let Wt y x := tensorCoordinates (normalChargeTensor ρ A (W y) x)
  let Gc y := angularWeakCurl ρ (G y) A (dG y)
  let Wc y := angularWeakCurl ρ (W y) A (dW y)
  let Gr y x := ρ x • A x (dG y x)
  let Wr y x := ρ x • A x (dW y x)
  let Gd y := angularWeakGradient ρ (G y) (dG y)
  let Wd y := angularWeakGradient ρ (W y) (dW y)
  have hScalar := physicalRotationHeatPair_borel (u := Gs) (v := Ws) _ angularScalarAction_continuous.measurable hn hGs hWs
  have hTensor := physicalRotationHeatPair_borel (u := Gt) (v := Wt) _ angularTensorAction_continuous.measurable hn hGt hWt
  refine ⟨(hScalar.comp (measurable_id.prodMk hb)).sub (hTensor.comp (measurable_id.prodMk hb)),?_⟩
  have hMem (G₀ : Y → Amb n → ℝ) (D : Y → Amb n → Amb n) (h₀ : ∀ y,VolumeHOne (G₀ y) (D y)) (y : Y) :
      MemLp (ρ*G₀ y) 2 (round n) ∧
      MemLp (angularWeakGradient ρ (G₀ y) (D y)) 2 (round n) ∧
      MemLp (fun x => tensorCoordinates (normalChargeTensor ρ A (G₀ y) x)) 2 (round n) ∧
      MemLp (fun x => ρ x • A x (D y x)) 2 (round n) ∧
      MemLp (angularWeakCurl ρ (G₀ y) A (D y)) 2 (round n) := by
    obtain ⟨hs,hd,ht,hr,hc⟩ := volumeHOneAngularJet_representatives h (h₀ y)
    exact ⟨MemLp.ae_eq hs (Lp.memLp _),MemLp.ae_eq hd (Lp.memLp _),MemLp.ae_eq ht (Lp.memLp _),
      MemLp.ae_eq hr (Lp.memLp _),MemLp.ae_eq hc (Lp.memLp _)⟩
  have h₂G := hMem G dG hG₁
  have h₂W := hMem W dW hW₁
  have hs := physicalRotationTimePair_borel (u := Gs) (v := Ws) _ angularScalarAction_continuous.measurable
    angularScalarAction_isometry hn hGs hWs ha hb hab (fun y => (h₂G y).1) (fun y => (h₂W y).1)
  have ht := physicalRotationTimePair_borel (u := Gt) (v := Wt) _ angularTensorAction_continuous.measurable
    angularTensorAction_isometry hn hGt hWt ha hb hab (fun y => (h₂G y).2.2.1) (fun y => (h₂W y).2.2.1)
  have hc := physicalRotationTimePair_borel (u := Gc) (v := Wc) _ angularRankThreeAction_continuous.measurable
    angularRankThreeAction_isometry hn hGc hWc ha hb hab (fun y => (h₂G y).2.2.2.2) (fun y => (h₂W y).2.2.2.2)
  have hr := physicalRotationTimePair_borel (u := Gr) (v := Wr) _ angularVectorAction_continuous.measurable
    angularVectorAction_isometry hn hGr hWr ha hb hab (fun y => (h₂G y).2.2.2.1) (fun y => (h₂W y).2.2.2.1)
  have hX := physicalRotationTimePair_borel (u := Gr) (v := Wd) _ angularVectorAction_continuous.measurable
    angularVectorAction_isometry hn hGr hWd ha hb hab (fun y => (h₂G y).2.2.2.1) (fun y => (h₂W y).2.1)
  have hY := physicalRotationTimePair_borel (u := Wr) (v := Gd) _ angularVectorAction_continuous.measurable
    angularVectorAction_isometry hn hWr hGd ha hb hab (fun y => (h₂W y).2.2.2.1) (fun y => (h₂G y).2.1)
  exact (((hc.const_mul (1/2 : ℝ)).add hr).sub hX |>.sub hY).add ((ht.sub (hs.div_const _)).const_mul _)

end YauGap.Geometry
