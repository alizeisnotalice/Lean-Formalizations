module
public import R532.ActualCFJLZCommonLengthMass

@[expose] public section
noncomputable section
namespace R532.CFJLZSelection
open Set Finset Filter MeasureTheory
open scoped Classical BigOperators ENNReal NNReal Topology

theorem plusCell_subset_closed_plus (T:BetaFrequencyTree)(I:FrequencyNode)(n k:ℕ)(hk:k<2^n):
    T.plusCell I n k⊆Icc (T.plusLeft I) (T.plusRight I):=by
  have H:=T.plusCell_endpoints I n k hk
  intro x hx
  rw [T.plusCell_eq] at hx
  exact ⟨H.1.trans hx.1,hx.2.le.trans H.2.2⟩

theorem plusCells_sameLevel_disjoint (T:BetaFrequencyTree)(F:Finset FrequencyNode)(g:GroupIndex)
    (hF:∀I∈F,I.1=g.1∧I.2%25=g.2.2)(n:ℕ):
    (↑(selectedPairRoster F n):Set (FrequencyNode×ℕ)).PairwiseDisjoint (fun p=>T.plusCell p.1 n p.2):=by
  intro p hp q hq hne
  have hp':=Finset.mem_product.mp hp
  have hq':=Finset.mem_product.mp hq
  have hpK:=Finset.mem_range.mp hp'.2
  have hqK:=Finset.mem_range.mp hq'.2
  by_cases he:p.1=q.1
  · have hneK:p.2≠q.2:=fun h=>hne (Prod.ext he h)
    apply Set.disjoint_left.mpr
    intro x hx hy
    change x∈T.plusCell p.1 n p.2 at hx
    change x∈T.plusCell q.1 n q.2 at hy
    rw [←he] at hy
    rw [T.plusCell_eq] at hx hy
    let w:=dyadicWidth (T.plusLeft p.1) (T.plusRight p.1) n
    have hw:0<w:=dyadicWidth_pos (T.plus_lt p.1) n
    change T.plusLeft p.1+(p.2:ℝ)*w ≤ x ∧ x<T.plusLeft p.1+((p.2:ℝ)+1)*w at hx
    change T.plusLeft p.1+(q.2:ℝ)*w ≤ x ∧ x<T.plusLeft p.1+((q.2:ℝ)+1)*w at hy
    rcases lt_or_gt_of_ne hneK with h|h
    · have hh: (p.2:ℝ)+1≤q.2:=by exact_mod_cast (show p.2+1≤q.2 by omega)
      linarith only [hx.2,hy.1,mul_le_mul_of_nonneg_right hh hw.le]
    · have hh: (q.2:ℝ)+1≤p.2:=by exact_mod_cast (show q.2+1≤p.2 by omega)
      linarith only [hy.2,hx.1,mul_le_mul_of_nonneg_right hh hw.le]
  · have hLev: p.1.1=q.1.1:=(hF _ hp'.1).1.trans (hF _ hq'.1).1.symm
    have hMod: p.1.2%25=q.1.2%25:=(hF _ hp'.1).2.trans (hF _ hq'.1).2.symm
    apply Set.disjoint_left.mpr
    intro x hx hy
    have h₁:=plusCell_subset_closed_plus T p.1 n p.2 hpK hx
    have h₂:=plusCell_subset_closed_plus T q.1 n q.2 hqK hy
    simp only [BetaFrequencyTree.plusLeft,BetaFrequencyTree.plusRight,Set.mem_Icc] at h₁ h₂
    have hA:|x-T.center p.1.1 p.1.2| ≤ 6/T.scale p.1.1:=by
      apply abs_le.mpr
      exact ⟨by linarith only [h₁.1],by linarith only [h₁.2]⟩
    have hB:|x-T.center q.1.1 q.1.2| ≤ 6/T.scale q.1.1:=by
      apply abs_le.mpr
      exact ⟨by linarith only [h₂.1],by linarith only [h₂.2]⟩
    have H:=betaNode_mod25_midpoint_sep T hLev hMod he hA hB
    rw [sub_self,abs_zero] at H
    exact (not_le_of_gt (div_pos (by norm_num) (T.scale_pos p.1.1))) H

/-- Actual Plancherel-frequency energy sum of the common-length pair
roster: all half-open dyadic cells are disjoint, including different
frequency nodes by the mod-25 grouping. -/
theorem selected_common_length_energy (T:BetaFrequencyTree)(F:Finset FrequencyNode)(g:GroupIndex)
    (hF:∀I∈F,I.1=g.1∧I.2%25=g.2.2)(n:ℕ)
    (h:ℝ → ℂ)(hLp:MemLp h 2 volume)(hEn:(∫ξ,‖h ξ‖^2) ≤ 1):
    ∑p∈selectedPairRoster F n,∫ξ in T.plusCell p.1 n p.2,‖h ξ‖^2 ≤ 1:=by
  let P:=selectedPairRoster F n
  let E:=fun p:FrequencyNode×ℕ=>T.plusCell p.1 n p.2
  have hM:∀p,MeasurableSet (E p):=fun p=>measurableSet_Ico
  have hInt:=hLp.integrable_norm_pow (by decide:2≠0)
  have hDis:=plusCells_sameLevel_disjoint T F g hF n
  rw [←integral_biUnion_finset P (fun p _=>hM p) hDis (fun _ _=>hInt.integrableOn)]
  exact (setIntegral_le_integral hInt (ae_of_all _ fun ξ=>sq_nonneg _)).trans hEn

theorem positive_interval_meets_frequency_support (φ:ℝ → ℝ)(h:ℝ → ℂ)(z:Plane)
    {a p q:ℝ}(hSupp:∀ᵐ ξ∂volume,ξ∈Icc (-a) a∨h ξ=0)
    (hP:0<physicalIntervalAmplitude φ h z p q):
    ∃x∈Ico p q,x∈Icc (-a) a:=by
  by_contra! H
  have he:physicalPhaseDensity φ h z=ᵐ[volume.restrict (Ico p q)] (fun _=>0):=by
    filter_upwards [ae_restrict_of_ae hSupp,ae_restrict_mem measurableSet_Ico] with x hx hx'
    have hzero:=hx.resolve_left (H x hx')
    rw [show physicalPhaseDensity φ h z x=0 by simp [physicalPhaseDensity,hzero]]
  unfold physicalIntervalAmplitude at hP
  rw [integral_congr_ae he,integral_zero,norm_zero] at hP
  exact (lt_irrefl 0) hP

end R532.CFJLZSelection
