module
public import R532.ActualCFJLZProp26Six

@[expose] public section
noncomputable section
namespace R532.CFJLZSelection
open Set Finset Filter MeasureTheory
open scoped Classical BigOperators ENNReal NNReal Topology

def normalizeFrequency (B:ℝ)(h:ℝ→ℂ):ℝ→ℂ:=fun ξ=>(B⁻¹:ℝ)*h ξ

theorem normalizeFrequency_measurable (B:ℝ)(h:ℝ→ℂ)(hh:Measurable h):Measurable (normalizeFrequency B h):=
  measurable_const.mul hh

theorem normalizeFrequency_memLp (B:ℝ)(h:ℝ→ℂ)(hh:MemLp h 2 volume):MemLp (normalizeFrequency B h) 2 volume:=
  hh.const_mul _

theorem normalizeFrequency_energy {B:ℝ}(hB:0<B)(h:ℝ→ℂ)(hEn:(∫ξ,‖h ξ‖^2)≤B^2):
    (∫ξ,‖normalizeFrequency B h ξ‖^2)≤1:=by
  simp only [normalizeFrequency,norm_mul,Complex.norm_real,Real.norm_of_nonneg (inv_nonneg.mpr hB.le),mul_pow]
  rw [integral_const_mul]
  have H:=mul_le_mul_of_nonneg_left hEn (sq_nonneg B⁻¹)
  exact H.trans_eq (by rw [←mul_pow,inv_mul_cancel₀ hB.ne',one_pow])

theorem normalizeFrequency_density {B:ℝ}(h:ℝ→ℂ)(φ:ℝ→ℝ)(z:Plane)(ξ:ℝ):
    physicalPhaseDensity φ (normalizeFrequency B h) z ξ=(B⁻¹:ℝ)*physicalPhaseDensity φ h z ξ:=by
  unfold physicalPhaseDensity normalizeFrequency
  ring

theorem normalizeFrequency_evolution {B:ℝ}(h:ℝ→ℂ)(φ:ℝ→ℝ)(m:ℝ→ℂ)(z:Plane):
    actualPhaseEvolution φ (normalizeFrequency B h) m z=(B⁻¹:ℝ)*actualPhaseEvolution φ h m z:=by
  unfold actualPhaseEvolution
  simp_rw [normalizeFrequency_density]
  have hEq:(fun ξ=>m ξ*((B⁻¹:ℝ)*physicalPhaseDensity φ h z ξ))=
      fun ξ=>(B⁻¹:ℝ)*(m ξ*physicalPhaseDensity φ h z ξ):=by funext ξ;ring
  rw [hEq,integral_const_mul]

theorem normalizeFrequency_amplitude {B:ℝ}(hB:0<B)(h:ℝ→ℂ)(φ:ℝ→ℝ)(z:Plane)(p q:ℝ):
    physicalIntervalAmplitude φ (normalizeFrequency B h) z p q=B⁻¹*physicalIntervalAmplitude φ h z p q:=by
  unfold physicalIntervalAmplitude
  simp_rw [normalizeFrequency_density]
  rw [integral_const_mul,norm_mul,Complex.norm_real,Real.norm_of_nonneg (inv_nonneg.mpr hB.le)]

theorem normalizeFrequency_sup {B:ℝ}(hB:0<B)(h:ℝ→ℂ)(φ:ℝ→ℝ)
    (hφ:Measurable φ)(hh:Measurable h)(hLp:MemLp h 2 volume)(hEn:(∫ξ,‖h ξ‖^2)≤B^2)
    {p q:ℝ}(hpq:p≤q)(z:Plane):
    actualIntervalSup φ (normalizeFrequency B h) p q z=B⁻¹*actualIntervalSup φ h p q z:=by
  let g:=normalizeFrequency B h
  have hg:=normalizeFrequency_measurable B h hh
  have hgLp:=normalizeFrequency_memLp B h hLp
  have hgEn:=normalizeFrequency_energy hB h hEn
  have hNorm:∀c d,physicalIntervalAmplitude φ g z c d=B⁻¹*physicalIntervalAmplitude φ h z c d:=
    normalizeFrequency_amplitude hB h φ z
  have hh':0≤actualIntervalSup φ h p q z:=ENNReal.toReal_nonneg
  have hg':0≤actualIntervalSup φ g p q z:=ENNReal.toReal_nonneg
  apply le_antisymm
  · apply actualIntervalSup_le_of_all _ _ _ _ _ (by positivity)
    intro c d hc hcd hd
    rw [hNorm]
    exact mul_le_mul_of_nonneg_left (actualIntervalSup_ge φ h hφ hh hLp hB.le hEn hpq hc hcd hd z) (inv_nonneg.mpr hB.le)
  · have hUp:actualIntervalSup φ h p q z≤ B*actualIntervalSup φ g p q z:=by
      apply actualIntervalSup_le_of_all _ _ _ _ _ (by positivity)
      intro c d hc hcd hd
      have H:=actualIntervalSup_ge φ g hφ hg hgLp (by norm_num:0≤(1:ℝ)) (by simpa using hgEn) hpq hc hcd hd z
      rw [hNorm] at H
      have HH:=mul_le_mul_of_nonneg_left H hB.le
      simpa [←mul_assoc,hB.ne'] using HH
    have H:=mul_le_mul_of_nonneg_left hUp (inv_nonneg.mpr hB.le)
    simpa [←mul_assoc,hB.ne'] using H

theorem normalizeFrequency_broad {B:ℝ}(hB:0<B)(h:ℝ→ℂ)(φ:ℝ→ℝ)(Q:Set Plane)(K b γ:ℝ)(C:ℕ→ℝ):
    actualBroadSet φ h Q K b γ C⊆actualBroadSet φ (normalizeFrequency B h) Q K b γ C:=by
  intro z hz
  refine ⟨hz.1,?_⟩
  intro m r hm
  have H:=hz.2 m r hm
  rw [normalizeFrequency_evolution,normalizeFrequency_evolution,norm_mul,norm_mul]
  exact (mul_le_mul_of_nonneg_left H (norm_nonneg _)).trans_eq (by ring)

end R532.CFJLZSelection
