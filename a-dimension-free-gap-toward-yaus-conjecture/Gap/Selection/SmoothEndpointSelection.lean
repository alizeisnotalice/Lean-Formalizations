module

public import Gap.Selection.WeightedSmoothGraph
public import Gap.Selection.CenteredGraphSelection
public import Gap.Selection.SelectionTargets
public import Gap.Geometry.HeatTraceComposition

@[expose] public noncomputable section

open Filter MeasureTheory Set InnerProductSpace
open scoped ContDiff ENNReal InnerProductSpace Topology

namespace YauGap.Selection

open YauGap.Geometry YauGap.Hodge YauGap.Moving YauGap.Limit

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}

theorem smooth_graph_mass (p : RoundDensityBounds ρ) (f : SmoothSphereTests n) :
    ‖weightedH2Value p (smoothGraphMap n f)‖^2 = massSq (weighted ρ) f.val := by
  have h : weightedH2Value p (smoothGraphMap n f) =ᵐ[weighted ρ] f.val :=
    weightedH2Value_smooth_ae p (SmoothSphereTests.smooth f)
  simpa only [Real.norm_eq_abs,sq_abs,massSq] using lp_norm_sq_eq_of_ae _ f.val h

theorem smooth_graph_centered (p : RoundDensityBounds ρ) [IsProbabilityMeasure (weighted ρ)]
    (f : SmoothSphereTests n) (h : weightedH2Value p (smoothGraphMap n f) ∈ centeredWeighted ρ) :
    (∫ x, f.val x ∂weighted ρ) = 0 := by
  have hV : weightedH2Value p (smoothGraphMap n f) =ᵐ[weighted ρ] f.val :=
    weightedH2Value_smooth_ae p (SmoothSphereTests.smooth f)
  rw [centeredWeighted_iff,lpMean_ae_eq _ f.val hV] at h
  exact h

theorem smooth_graph_energy (hn : 0 < n) (p : RoundDensityBounds ρ) (hPair : SmoothPair ρ A)
    (f : SmoothSphereTests n) :
    physicalGraphEnergy p hPair (smoothGraphMap n f) = energy (weighted ρ) A f.val := by
  let g := smoothGraphMap n f
  let L := weightedH2L p A hPair.2.1.continuous
  let V := weightedH2Value p
  let μ := weighted ρ
  have hf := SmoothSphereTests.smooth f
  have hL : L g =ᵐ[μ] Lop A f.val := weightedH2L_smooth_ae p hPair.2.1.continuous hf
  have hV : V g =ᵐ[μ] f.val := weightedH2Value_smooth_ae p hf
  change ⟪L g,V g⟫_ℝ = _
  have hE : ⟪L g,V g⟫_ℝ = ∫ x, f.val x*Lop A f.val x ∂μ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hL,hV] with x hx hy
    change ⟪L g x,V g x⟫_ℝ = _
    rw [hx,hy]
    rfl
  rw [hE, ← mixedEnergy_eq_integral_Lop hn hPair hf hf]
  rfl

theorem smooth_graph_defect (hn : 0 < n) (p : RoundDensityBounds ρ) (hPair : SmoothPair ρ A)
    [IsProbabilityMeasure (weighted ρ)] (f : SmoothSphereTests n)
    (h : weightedH2Value p (smoothGraphMap n f) ∈ centeredWeighted ρ) :
    physicalGraphDefect p hPair (smoothGraphMap n f) (smoothGraphMap n f) =
      defectFormValue (weighted ρ) A f.val := by
  have hf := SmoothSphereTests.smooth f
  have hMean := smooth_graph_centered p f h
  have hEq : centeredGraphValue p (smoothGraphMap n f) =
      ⟨weightedH2Value p (smoothGraphMap n f),h⟩ :=
    centerWeightedValue_of_centered _ h
  have hD := physicalGraph_energy_eq p hPair (smoothGraphMap n f)
  rw [smooth_graph_energy hn p hPair f, hEq, Submodule.coe_norm, smooth_graph_mass p f] at hD
  unfold defectFormValue
  rw [hPair.2.2.1.variance_eq hf.continuous,hMean,zero_pow (by decide : 2 ≠ 0),sub_zero]
  linarith only [hD]

/-- A graph identity between smooth restrictions holds at every point on the
physical sphere, using the full support of round volume. -/
theorem smooth_graph_chain (hn : 0 < n) (p : RoundDensityBounds ρ) (hPair : SmoothPair ρ A)
    (s : ℝ) (f g : SmoothSphereTests n)
    (h : weightedH2X p hPair.1.continuous s (smoothGraphMap n f) =
      weightedH2Value p (smoothGraphMap n g)) {x : Amb n} (hx : ‖x‖ = Real.sqrt n) :
    Xop s ρ f.val x = g.val x := by
  have hX := weightedH2X_smooth_ae p hPair.1.continuous s (SmoothSphereTests.smooth f)
  have hV := weightedH2Value_smooth_ae p (SmoothSphereTests.smooth g)
  change weightedH2X p hPair.1.continuous s (smoothGraphMap n f) =ᵐ[weighted ρ] Xop s ρ f.val at hX
  have hEq : Xop s ρ f.val =ᵐ[weighted ρ] g.val := hX.symm.trans (h ▸ hV)
  have hRound : Xop s ρ f.val =ᵐ[round n] g.val :=
    (Measure.absolutelyContinuous_of_le_smul p.le_weighted) hEq
  have hR : (fun y => -(s*lapS f.val y)) =ᵐ[round n] fun y => ρ y * g.val y := by
    filter_upwards [hRound,round_support n] with y hy hsy
    change -(s * lapS f.val y) / ρ y = g.val y at hy
    exact ((div_eq_iff (hPair.2.2.2 y hsy).1.ne').mp hy).trans (mul_comm _ _)
  have hP := round_eq_on_sphere_of_ae hn
    ((Geometry.contDiff_lapS (SmoothSphereTests.smooth f)).continuous.const_mul s).neg
    (hPair.1.continuous.mul (SmoothSphereTests.smooth g).continuous) hR hx
  exact (div_eq_iff (hPair.2.2.2 x hx).1.ne').mpr (hP.trans (mul_comm _ _))

private def endpointInput {N : ℕ → ℕ} (seq : EndpointSequence N) (i : ℕ) : Input :=
  ⟨N i,seq.dimension i,seq.ρ i,seq.A i,seq.smoothPair i,seq.u i,seq.smooth i,
    (seq.normalized i).1,(seq.normalized i).2⟩

private theorem endpointInput_cost {N : ℕ → ℕ} (seq : EndpointSequence N) (i : ℕ) :
    (endpointInput seq i).cost = seq.eigenvalue i := by
  let v := seq.u i
  let μ := weighted (seq.ρ i)
  have hDim : 0 < N i := by have := seq.dimension i; omega
  change mixedEnergy μ (seq.A i) v v = _
  rw [mixedEnergy_eq_integral_Lop hDim (seq.smoothPair i) (seq.smooth i) (seq.smooth i)]
  have he : (∫ x, v x * Lop (seq.A i) v x ∂μ) = seq.eigenvalue i * massSq μ v := by
    unfold massSq
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [(seq.smoothPair i).2.2.1.2.1] with x hx
    rw [show Lop (seq.A i) v x = seq.eigenvalue i * v x from seq.eigenfunction i x hx]
    ring
  rw [he, (seq.normalized i).2, mul_one]

/-- Common-scale responses for an arbitrary sequence of normalized physical
inputs. All masses and centers use the single global probability of each input. -/
structure CommonTestResponses (input : ℕ → Input) (C : ℝ) where
  s : ℕ → ℝ
  y : ∀ i, Amb (input i).dim → ℝ
  a : ∀ i, Amb (input i).dim → ℝ
  b : ∀ i, Amb (input i).dim → ℝ
  c₂ : ∀ i, Amb (input i).dim → ℝ
  scale_pos : ∀ i, 0 < s i
  smooth : ∀ i,
    ContDiff ℝ ∞ (y i) ∧ ContDiff ℝ ∞ (a i) ∧ ContDiff ℝ ∞ (b i) ∧ ContDiff ℝ ∞ (c₂ i)
  centered : ∀ i,
    (∫ x, y i x ∂weighted (input i).ρ) = 0 ∧ (∫ x, a i x ∂weighted (input i).ρ) = 0 ∧
    (∫ x, b i x ∂weighted (input i).ρ) = 0 ∧ (∫ x, c₂ i x ∂weighted (input i).ρ) = 0
  chain : ∀ i x, ‖x‖ = Real.sqrt (input i).dim →
    Xop (s i) (input i).ρ (y i) x = a i x ∧ Xop (s i) (input i).ρ (a i) x = b i x ∧
    Xop (s i) (input i).ρ (b i) x = c₂ i x
  unit_mass : ∀ i, massSq (weighted (input i).ρ) (a i) = 1
  difference : Tendsto (fun i => massSq (weighted (input i).ρ) (a i-b i) +
    energy (weighted (input i).ρ) (input i).A (a i-b i)) atTop (𝓝 0)
  defects : Tendsto (fun i =>
    defectFormValue (weighted (input i).ρ) (input i).A (y i) +
    defectFormValue (weighted (input i).ρ) (input i).A (a i) +
    defectFormValue (weighted (input i).ρ) (input i).A (b i) +
    defectFormValue (weighted (input i).ρ) (input i).A (c₂ i)) atTop (𝓝 0)
  mass_bound : ∀ i,
    massSq (weighted (input i).ρ) (y i) + massSq (weighted (input i).ρ) (a i) +
    massSq (weighted (input i).ρ) (b i) + massSq (weighted (input i).ρ) (c₂ i) ≤ C

set_option maxHeartbeats 1800000 in
set_option synthInstance.maxHeartbeats 250000 in
/-- Scale and response selection for any actual sequence of centered unit common
tests approaching the endpoint. -/
theorem commonTestResponseSelection (I : ℕ → Input)
    (hCost : Tendsto (fun i => (I i).cost) atTop (𝓝 (1/2))) :
    Nonempty (CommonTestResponses I 648) := by
  let d (i : ℕ) : 0 < (I i).dim := by have := (I i).dim_ge; omega
  let p (i : ℕ) : RoundDensityBounds (I i).ρ :=
    Classical.choice (exists_roundDensityBounds (I i).pair.1.continuous
      (fun x hx => ((I i).pair.2.2.2 x hx).1))
  letI : ∀ i, IsProbabilityMeasure (weighted (I i).ρ) := fun i => (I i).pair.2.2.1.1
  obtain ⟨r,hMem⟩ := centered_actual_graph_response_selection_mem I p hCost
    (fun i => smoothGraphSubspace (I i).dim)
    (fun i => logScaleGraphP_preserves_smooth (d i) (I i).pair (p i))
    (fun i => logScaleGraphR_preserves_smooth (d i) (I i).pair (p i))
    (fun i => smoothGraphSubspace_intro (I i).smooth)
    (fun i => smoothGraphSubspace_intro (n := (I i).dim) (f := fun _ => (1 : ℝ)) contDiff_const)
  choose y a b c₂ hy ha hb hc using fun i =>
    show ∃ y a b c₂ : SmoothSphereTests (I i).dim,
      smoothGraphMap (I i).dim y = r.y i ∧ smoothGraphMap (I i).dim a = r.a i ∧
      smoothGraphMap (I i).dim b = r.b i ∧ smoothGraphMap (I i).dim c₂ = r.c₂ i from
      by obtain ⟨⟨y,hy⟩,⟨a,ha⟩,⟨b,hb⟩,⟨c₂,hc⟩⟩ := hMem i
         exact ⟨y,a,b,c₂,hy,ha,hb,hc⟩
  let s (i : ℕ) := Real.exp (-(r.t i))
  have hC (i : ℕ) (f : SmoothSphereTests (I i).dim) :
      weightedH2Value (p i) (smoothGraphMap (I i).dim f) ∈ centeredWeighted (I i).ρ →
        (∫ x, f.val x ∂weighted (I i).ρ) = 0 :=
    smooth_graph_centered (p i) f
  have hM (i : ℕ) (f : SmoothSphereTests (I i).dim) :
      ‖weightedH2Value (p i) (smoothGraphMap (I i).dim f)‖^2 = massSq (weighted (I i).ρ) f.val :=
    smooth_graph_mass (p i) f
  have hUnit (i : ℕ) : massSq (weighted (I i).ρ) (a i).val = 1 := by
    rw [← hM i (a i),ha,r.unit_mass,one_pow]
  have hMass (i : ℕ) : massSq (weighted (I i).ρ) (y i).val +
      massSq (weighted (I i).ρ) (a i).val + massSq (weighted (I i).ρ) (b i).val +
      massSq (weighted (I i).ρ) (c₂ i).val ≤ 648 := by
    rw [← hM i (y i), ← hM i (a i), ← hM i (b i), ← hM i (c₂ i), hy,ha,hb,hc]
    exact r.mass_bound i
  have hE (i : ℕ) (f : SmoothSphereTests (I i).dim) :
      physicalGraphEnergy (p i) (I i).pair (smoothGraphMap (I i).dim f) =
        energy (weighted (I i).ρ) (I i).A f.val :=
    smooth_graph_energy (d i) (p i) (I i).pair f
  have hDef (i : ℕ) (f : SmoothSphereTests (I i).dim)
      (hc : weightedH2Value (p i) (smoothGraphMap (I i).dim f) ∈ centeredWeighted (I i).ρ) :
      physicalGraphDefect (p i) (I i).pair (smoothGraphMap (I i).dim f) (smoothGraphMap (I i).dim f) =
        defectFormValue (weighted (I i).ρ) (I i).A f.val := by
    exact @smooth_graph_defect (I i).dim (I i).ρ (I i).A (d i) (p i) (I i).pair
      (I i).pair.2.2.1.1 f hc
  refine ⟨⟨s,fun i => (y i).val,fun i => (a i).val,fun i => (b i).val,fun i => (c₂ i).val,
    fun i => Real.exp_pos _,fun i => ⟨SmoothSphereTests.smooth (y i),SmoothSphereTests.smooth (a i),
      SmoothSphereTests.smooth (b i),SmoothSphereTests.smooth (c₂ i)⟩,?_,?_,hUnit,?_,?_,hMass⟩⟩
  · intro i
    obtain ⟨hyC,haC,hbC,hcC⟩ := r.centered i
    exact ⟨hC i _ (by rw [hy]; exact hyC), hC i _ (by rw [ha]; exact haC),
      hC i _ (by rw [hb]; exact hbC), hC i _ (by rw [hc]; exact hcC)⟩
  · intro i x hx
    obtain ⟨h₁,h₂,h₃⟩ := r.chain i
    have hStep (f g : SmoothSphereTests (I i).dim) (h : weightedH2X (p i) (I i).pair.1.continuous
        (s i) (smoothGraphMap (I i).dim f) = weightedH2Value (p i) (smoothGraphMap (I i).dim g)) :
        Xop (s i) (I i).ρ f.val x = g.val x :=
      smooth_graph_chain (d i) (p i) (I i).pair (s i) f g h hx
    exact ⟨hStep _ _ (by rw [hy,ha]; exact h₁), hStep _ _ (by rw [ha,hb]; exact h₂),
      hStep _ _ (by rw [hb,hc]; exact h₃)⟩
  · have hDiff (i : ℕ) : ‖weightedH2Value (p i) (r.a i) - weightedH2Value (p i) (r.b i)‖^2 +
        physicalGraphEnergy (p i) (I i).pair (r.a i-r.b i) =
        massSq (weighted (I i).ρ) ((a i).val-(b i).val) +
          energy (weighted (I i).ρ) (I i).A ((a i).val-(b i).val) := by
      have he : smoothGraphMap (I i).dim (a i - b i) = r.a i-r.b i :=
        (map_sub (smoothGraphMap (I i).dim) (a i) (b i)).trans (congrArg₂ (·-·) (ha i) (hb i))
      have hv : weightedH2Value (p i) (smoothGraphMap (I i).dim (a i-b i)) =
          weightedH2Value (p i) (r.a i) - weightedH2Value (p i) (r.b i) :=
        (congrArg (weightedH2Value (p i)) he).trans (map_sub (weightedH2Value (p i)) _ _)
      rw [← hv, ← he,hM i (a i-b i),hE i (a i-b i)]
      rfl
    simpa only [hDiff] using r.difference
  · have hAll (i : ℕ) :
        physicalGraphDefect (p i) (I i).pair (r.y i) (r.y i) +
        physicalGraphDefect (p i) (I i).pair (r.a i) (r.a i) +
        physicalGraphDefect (p i) (I i).pair (r.b i) (r.b i) +
        physicalGraphDefect (p i) (I i).pair (r.c₂ i) (r.c₂ i) =
        defectFormValue (weighted (I i).ρ) (I i).A (y i).val +
        defectFormValue (weighted (I i).ρ) (I i).A (a i).val +
        defectFormValue (weighted (I i).ρ) (I i).A (b i).val +
        defectFormValue (weighted (I i).ρ) (I i).A (c₂ i).val := by
      obtain ⟨hyC,haC,hbC,hcC⟩ := r.centered i
      rw [← hy,← ha,← hb,← hc,
        hDef i (y i) (by rw [hy]; exact hyC),hDef i (a i) (by rw [ha]; exact haC),
        hDef i (b i) (by rw [hb]; exact hbC),hDef i (c₂ i) (by rw [hc]; exact hcC)]
    simpa only [hAll] using r.defects


/-- Lemma 4.1 of the public paper, with the absolute choice `C = 648`. -/
theorem lemma41 : lemma41Target := by
  refine ⟨648,by norm_num,?_⟩
  intro N seq
  have hCost : Tendsto (fun i => (endpointInput seq i).cost) atTop (𝓝 (1/2)) := by
    simpa only [endpointInput_cost] using seq.converges
  obtain ⟨r⟩ := commonTestResponseSelection (endpointInput seq) hCost
  exact ⟨⟨r.s,r.y,r.a,r.b,r.c₂,r.scale_pos,r.smooth,r.centered,r.chain,r.unit_mass,
    r.difference,r.defects,r.mass_bound⟩⟩

end YauGap.Selection
