module
public import Gap.Recovery.PhysicalPositivePartJet
public import Gap.Endpoint.ExteriorResolvedList

@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Filter Set Geometry Endpoint Moving Selection InnerProductSpace
open scoped ENNReal ContDiff NNReal Topology InnerProductSpace
variable {n : ℕ} {ρ : Amb n→ℝ} {A : Amb n→End n}

def jetForm (pair : SmoothPair ρ A) (s : ℝ) :
    Lp (Amb n) 2 (round n) →L[ℝ] Lp (Amb n) 2 (round n) →L[ℝ] ℝ :=
  s • pullInner (ContinuousLinearMap.id ℝ _) (ContinuousLinearMap.id ℝ _) +
  pullInner (roundContinuousFiber (fun x=>ρ x • A x) (pair.1.continuous.smul pair.2.1.continuous))
    (ContinuousLinearMap.id ℝ _)

theorem jetForm_apply (pair : SmoothPair ρ A) (s : ℝ)
    (u v : Lp (Amb n) 2 (round n)) :
    jetForm pair s u v=s*⟪u,v⟫_ℝ+
      ⟪roundContinuousFiber (fun x=>ρ x • A x) (pair.1.continuous.smul pair.2.1.continuous) u,v⟫_ℝ := rfl

theorem jetForm_symm (pair : SmoothPair ρ A) (s : ℝ)
    (u v : Lp (Amb n) 2 (round n)) : jetForm pair s u v=jetForm pair s v u := by
  rw [jetForm_apply,jetForm_apply,real_inner_comm v u]
  congr 1
  rw [L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [roundContinuousFiber_ae (fun x=>ρ x • A x) (pair.1.continuous.smul pair.2.1.continuous) u,
    roundContinuousFiber_ae (fun x=>ρ x • A x) (pair.1.continuous.smul pair.2.1.continuous) v,
    round_support n] with x hu hv hx
  rw [hu,hv]
  change ⟪ρ x • A x (u x),v x⟫_ℝ=⟪ρ x • A x (v x),u x⟫_ℝ
  rw [real_inner_smul_left,real_inner_smul_left,(pair.2.2.2 x hx).2.1.2.1,real_inner_comm]

theorem jetForm_nonneg (pair : SmoothPair ρ A) {s : ℝ} (hs : 0≤s)
    (u : Lp (Amb n) 2 (round n)) : 0≤jetForm pair s u u := by
  rw [jetForm_apply,real_inner_self_eq_norm_sq]
  apply add_nonneg (mul_nonneg hs (sq_nonneg _))
  change 0≤physicalJetEnergy ρ A pair.1.continuous pair.2.1.continuous u
  rw [physicalJetEnergy_eq_integral]
  apply integral_nonneg_of_ae
  filter_upwards [round_support n] with x hx
  obtain ⟨hρ,hA,_⟩ := pair.2.2.2 x hx
  exact mul_nonneg hρ.le (hA.2.2.1 _)

def physicalWeakJetSeminorm (pair : SmoothPair ρ A) {s : ℝ} (hs : 0≤s) :
    Seminorm ℝ (Lp (Amb n) 2 (round n)) :=
  quadraticSeminorm ((ContinuousLinearMap.coeLM ℝ).comp (jetForm pair s).toLinearMap)
    (jetForm_symm pair s) (jetForm_nonneg pair hs)

theorem physicalWeakJetSeminorm_sq (pair : SmoothPair ρ A) {s : ℝ} (hs : 0≤s)
    (u : Lp (Amb n) 2 (round n)) :
    (physicalWeakJetSeminorm pair hs u)^2 =
    s*‖u‖^2+physicalJetEnergy ρ A pair.1.continuous pair.2.1.continuous u := by
  change (Real.sqrt (jetForm pair s u u))^2=_
  rw [Real.sq_sqrt (jetForm_nonneg pair hs u),jetForm_apply,real_inner_self_eq_norm_sq]
  rfl

theorem physicalWeakJetSeminorm_sq_integral (pair : SmoothPair ρ A) {s : ℝ} (hs : 0≤s)
    {d : Amb n→Amb n} (hd : MemLp d 2 (round n)) :
    (physicalWeakJetSeminorm pair hs (hd.toLp d))^2 =
      s*(∫ x,‖d x‖^2 ∂round n)+∫ x,weakStressEnergyDensity A d x ∂weighted ρ := by
  rw [physicalWeakJetSeminorm_sq,hilbert_Lp_normSq,physicalJetEnergy_eq_integral,weighted_integral_eq_mul pair]
  apply congrArg₂ (·+·)
  · apply congrArg (s*·)
    apply integral_congr_ae
    filter_upwards [hd.coeFn_toLp] with x hx
    rw [hx]
  · apply integral_congr_ae
    filter_upwards [hd.coeFn_toLp] with x hx
    rw [hx]
    rfl

/-- Multiplication by any genuine measurable scalar with |factor|≤1
contracts the round and physical stress first-jet seminorm. -/
theorem physicalWeakJetSeminorm_contraction (p : RoundDensityBounds ρ) (pair : SmoothPair ρ A)
    {s : ℝ} (hs : 0≤s) {d : Amb n→Amb n} (hd : MemLp d 2 (round n))
    {b : Amb n→ℝ} (hb : AEStronglyMeasurable b (round n)) (hB : ∀ x,|b x|≤1) :
    let hbd := memLp_round_bdd_smul hb hd (ae_of_all _ hB)
    physicalWeakJetSeminorm pair hs (hbd.toLp (fun x=>b x • d x))≤physicalWeakJetSeminorm pair hs (hd.toLp d) := by
  intro hbd
  apply nonneg_le_nonneg_of_sq_le_sq (apply_nonneg _ _)
  rw [← pow_two,← pow_two,physicalWeakJetSeminorm_sq_integral pair hs hbd,physicalWeakJetSeminorm_sq_integral pair hs hd]
  apply add_le_add
  · apply mul_le_mul_of_nonneg_left _ hs
    apply integral_mono (hbd.integrable_norm_pow (p:=2) (by norm_num)) (hd.integrable_norm_pow (p:=2) (by norm_num))
    intro x
    change ‖b x • d x‖^2≤‖d x‖^2
    rw [norm_smul,Real.norm_eq_abs]
    exact pow_le_pow_left₀ (mul_nonneg (abs_nonneg _) (norm_nonneg _))
      (by simpa only [one_mul] using mul_le_mul_of_nonneg_right (hB x) (norm_nonneg (d x))) 2
  · have hac := Measure.absolutelyContinuous_of_le_smul p.weighted_le
    have hbd' := hbd.of_measure_le_smul ENNReal.ofReal_ne_top p.weighted_le
    have hd' := hd.of_measure_le_smul ENNReal.ofReal_ne_top p.weighted_le
    apply integral_mono_ae (weak_stress_energy_integrable pair hbd') (weak_stress_energy_integrable pair hd')
    filter_upwards [pair.2.2.1.2.2.2.1] with x hx
    change ⟪A x (b x • d x),b x • d x⟫_ℝ ≤ ⟪A x (d x),d x⟫_ℝ
    rw [map_smul,real_inner_smul_left,real_inner_smul_right]
    have hh : (b x)^2≤1 := by
      simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg _) (hB x) 2
    calc
      _ = (b x)^2*⟪A x (d x),d x⟫_ℝ := by ring
      _ ≤ _ := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hh (hx.2.2.1 _)

/-- Graph norm contains the genuine weak round and stress gradient seminorm. -/
theorem physicalWeakJetSeminorm_roundGraph (hn : 0<n) (p : RoundDensityBounds ρ) (pair : SmoothPair ρ A)
    {s : ℝ} (hs : 0≤s) (u : RoundDomain n) :
    physicalWeakJetSeminorm pair hs (roundH2Gradient u)≤graphClipNorm p pair s u := by
  let _ : IsProbabilityMeasure (weighted ρ) := pair.2.2.1.1
  apply nonneg_le_nonneg_of_sq_le_sq (Real.sqrt_nonneg _)
  change (physicalWeakJetSeminorm pair hs (roundH2Gradient u))*(physicalWeakJetSeminorm pair hs (roundH2Gradient u)) ≤ graphClipNorm p pair s u*graphClipNorm p pair s u
  rw [← pow_two,← pow_two,physicalWeakJetSeminorm_sq,physicalJetEnergy_graph_eq hn p pair,graphClipNorm_square hn p pair hs]
  unfold physicalGraphEnergy
  linarith only [sq_nonneg ‖weightedH2Value p u‖]

end YauGap.Recovery
