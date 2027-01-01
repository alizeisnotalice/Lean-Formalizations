module

public import Gap.Endpoint.CommonOrderedPointwise
public import Gap.Endpoint.CommonRestrictedBandHeat

@[expose] public noncomputable section

namespace YauGap.Endpoint

open MeasureTheory Filter Set Moving Selection
open scoped ENNReal Topology

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}
  {hn : 0 < n} {p : RoundDensityBounds ρ} {pair : SmoothPair ρ A} {s : ℝ} {ι : Type*}

theorem commonObstacle_correction_zero_when_source_zero (O : CommonObstacle hn p pair s)
    (r : ℝ) (hq : weightedH2Value p O.q=0) :
    auxiliaryQuartic (commonAuxiliaryCorrectionCoeff O.ε) r p (O.auxiliary r) =ᵐ[weighted ρ] 0 := by
  have hG : weightedH2Value p (O.auxiliary r)=0 := by
    rw [CommonObstacle.auxiliary,intrinsicAuxiliaryGraph_value,hq,abs_zero,map_zero,map_zero]
  filter_upwards [Lp.coeFn_zero ℝ 2 (weighted ρ)] with x hx
  change commonAuxiliaryCorrectionCoeff O.ε*r^4*(max (weightedH2Value p (O.auxiliary r) x-0) 0)^4=0
  rw [hG,hx]
  simp

/-- Identically zero sources can be erased without changing either
part of the corrected heat, its reference law, or its saturated scale. -/
def CommonPhysicalSources.pruneZero (X : CommonPhysicalSources hn p pair s ι) :
    CommonPhysicalSources hn p pair s ι := by
  classical
  refine { X with
    indices := X.indices.filter fun i => weightedH2Value p (X.component i).q ≠ 0
    positive := fun i hi => X.positive i (Finset.mem_filter.mp hi).1
    within_times := fun i hi => X.within_times i (Finset.mem_filter.mp hi).1
    nontrivial := ?_ }
  obtain ⟨i,hi,hq⟩ := X.nontrivial
  exact ⟨i,Finset.mem_filter.mpr ⟨hi,hq⟩,hq⟩

theorem CommonPhysicalSources.mem_pruneZero (X : CommonPhysicalSources hn p pair s ι) (i : ι) :
    i ∈ X.pruneZero.indices ↔ i ∈ X.indices ∧ weightedH2Value p (X.component i).q ≠ 0 := by
  classical
  exact Finset.mem_filter

private theorem sum_pruneZero_ae (X : CommonPhysicalSources hn p pair s ι)
    (F : ι → Amb n → ℝ)
    (hF : ∀ i ∈ X.indices, weightedH2Value p (X.component i).q=0 → F i =ᵐ[weighted ρ] 0) :
    (fun x => ∑ i ∈ X.pruneZero.indices, F i x) =ᵐ[weighted ρ]
      (fun x => ∑ i ∈ X.indices, F i x) := by
  classical
  have hE (i : ι) (hi : i ∈ X.indices) : ∀ᵐ x ∂weighted ρ,
      weightedH2Value p (X.component i).q=0 → F i x=0 := by
    by_cases hq : weightedH2Value p (X.component i).q=0
    · exact (hF i hi hq).mono fun _ h _ => h
    · exact Eventually.of_forall fun _ h => (hq h).elim
  filter_upwards [X.indices.eventually_all.mpr hE] with x hx
  change (∑ i ∈ X.indices.filter (fun i => weightedH2Value p (X.component i).q ≠ 0),F i x) = _
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i hi
  by_cases hq : weightedH2Value p (X.component i).q=0
  · rw [ite_eq_right (not_not_intro hq),hx i hi hq]
  · rw [ite_eq_left hq]

theorem CommonPhysicalSources.pruneZero_weight (X : CommonPhysicalSources hn p pair s ι)
    (hs : 0 ≤ s) : X.pruneZero.weight =ᵐ[weighted ρ] X.weight := by
  apply sum_pruneZero_ae X (fun i x => X.c i*(X.component i).weight x)
  intro i _ hq
  exact (commonObstacle_weight_zero_when_source_zero (X.component i) hs hq).mono fun x hx => by
    have hv : (X.component i).weight x=0 := hx
    change X.c i*(X.component i).weight x=0
    rw [hv,mul_zero]

theorem CommonPhysicalSources.pruneZero_correction (X : CommonPhysicalSources hn p pair s ι)
    (r : ℝ) : X.pruneZero.correction r =ᵐ[weighted ρ] X.correction r := by
  apply sum_pruneZero_ae X (fun i x => X.c i*
    auxiliaryQuartic (commonAuxiliaryCorrectionCoeff (X.component i).ε) r p ((X.component i).auxiliary r) x)
  intro i _ hq
  exact (commonObstacle_correction_zero_when_source_zero (X.component i) r hq).mono fun x hx => by
    have hv : auxiliaryQuartic (commonAuxiliaryCorrectionCoeff (X.component i).ε) r p
        ((X.component i).auxiliary r) x=0 := hx
    change X.c i*auxiliaryQuartic (commonAuxiliaryCorrectionCoeff (X.component i).ε) r p
      ((X.component i).auxiliary r) x=0
    rw [hv,mul_zero]

theorem CommonPhysicalSources.pruneZero_density (X : CommonPhysicalSources hn p pair s ι)
    (hs : 0 ≤ s) : X.pruneZero.density=X.density := by
  funext r x
  have he : X.pruneZero.U=X.U := rfl
  by_cases hr : r ∈ Ioc 0 X.U
  · rw [X.pruneZero.density_eq_stressHeat hs (he.symm ▸ hr) x,X.density_eq_stressHeat hs hr x]
    apply integral_congr_ae
    filter_upwards [X.pruneZero_weight hs, X.pruneZero_correction r] with y hy hz
    rw [Pi.add_apply,Pi.add_apply,hy,hz]
  · rw [CommonPhysicalSources.density,CommonPhysicalSources.density,he,ite_eq_right hr,ite_eq_right hr]

theorem CommonPhysicalSources.pruneZero_scale (X : CommonPhysicalSources hn p pair s ι)
    (hs : 0 ≤ s) : X.pruneZero.scale=X.scale := by
  unfold CommonPhysicalSources.scale
  rw [X.pruneZero_density hs]
  rfl

theorem CommonPhysicalSources.pruneZero_law (X : CommonPhysicalSources hn p pair s ι)
    (hs : 0 ≤ s) : X.pruneZero.law=X.law := by
  apply withDensity_congr_ae
  exact (X.pruneZero_weight hs).mono fun x hx => congrArg ENNReal.ofReal hx

end YauGap.Endpoint
