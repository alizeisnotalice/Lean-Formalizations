module
public import R564R566.CircleCover
@[expose] public section
noncomputable section
open scoped BigOperators ENNReal Pointwise
open Set MeasureTheory Finset Filter Topology

namespace PTZ.R564R566

theorem circle_compact_pair_bound {U V C : Set UnitAddCircle} (hU : IsCompact U)
    (hV : IsCompact V) (hC : IsCompact C) {ξ : UnitAddCircle} (hξ : ξ∉U+V+C) :
    volume (circlePairSet U V C) ≤ ENNReal.ofReal (1/12:ℝ) := by
  classical
  obtain ⟨δ,hδ,hsep⟩ := compact_triple_separation hU hV hC hξ
  have hfin : volume (circlePairSet U V C) ≠ ⊤ := measure_ne_top _ _
  by_contra hn
  have hh : (1/12:ℝ) < (volume (circlePairSet U V C)).toReal := by
    have he : ENNReal.ofReal (1/12:ℝ) < volume (circlePairSet U V C) := lt_of_not_ge hn
    have hh := (ENNReal.toReal_lt_toReal (by simp) hfin).mpr he
    simpa using hh
  let a := (volume (circlePairSet U V C)).toReal
  have ha : 0<a-1/12 := by linarith
  obtain ⟨M,hM⟩ := exists_nat_gt (max (5/δ) (1/(2*(a-1/12))))
  obtain ⟨p,hp,hprime⟩ := Nat.exists_infinite_primes M
  letI : Fact (Nat.Prime p) := ⟨hprime⟩
  have hp' : (0:ℝ)<p := by exact_mod_cast hprime.pos
  have hMp : (M:ℝ)≤p := by exact_mod_cast hp
  have h1 : 5/δ < (p:ℝ) := (lt_of_le_of_lt (le_max_left _ _) hM).trans_le hMp
  have h2 : 1/(2*(a-1/12)) < (p:ℝ) := (lt_of_le_of_lt (le_max_right _ _) hM).trans_le hMp
  have hsep' : 5/(p:ℝ)<δ := by
    apply (div_lt_iff₀ hp').mpr
    have h := (div_lt_iff₀ hδ).mp h1
    linarith
  obtain ⟨ξ₀,hξ₀⟩ := circle_missing_grid hsep hsep'
  have hB := circle_pair_grid_bound hU.isClosed.measurableSet hV.isClosed.measurableSet hC.isClosed.measurableSet hξ₀
  have hb := (ENNReal.toReal_le_toReal hfin (by simp)).mpr hB
  rw [ENNReal.toReal_ofReal (by positivity)] at hb
  have hp1 : (1:ℝ)≤p := by exact_mod_cast hprime.one_lt.le
  have hnum : ((p+1:ℝ)^2+3)/(12*p^2) ≤ (1/12:ℝ)+1/(2*p) := by
    field_simp
    nlinarith
  have hsmall : 1/(2*(p:ℝ)) < a-1/12 := by
    apply (div_lt_iff₀ (by positivity : (0:ℝ)<2*p)).mpr
    have h := (div_lt_iff₀ (by positivity : (0:ℝ)<2*(a-1/12))).mp h2
    nlinarith
  change a≤_ at hb
  linarith

/-- Full measurable-circle upper bound. We approximate the actual pair-event
from inside by compact sets, then project these compacts to each of its three
coordinate images; no Riemann-sum convergence assumption is needed. -/
theorem circle_pair_area_upper {U V C : Set UnitAddCircle}
    (hU : MeasurableSet U) (hV : MeasurableSet V) (hC : MeasurableSet C)
    {ξ : UnitAddCircle} (hξ : ξ∉U+V+C) :
    volume (circlePairSet U V C) ≤ ENNReal.ofReal (1/12:ℝ) := by
  classical
  rw [(circlePairSet_measurable hU hV hC).measure_eq_iSup_isCompact]
  apply iSup_le
  intro K
  apply iSup_le
  intro hKsub
  apply iSup_le
  intro hK
  let U' := Prod.fst '' K
  let V' := Prod.snd '' K
  let C' := (fun z : UnitAddCircle×UnitAddCircle=>-(z.1+z.2)) '' K
  have hU' : IsCompact U' := hK.image continuous_fst
  have hV' : IsCompact V' := hK.image continuous_snd
  have hC' : IsCompact C' := hK.image ((continuous_fst.add continuous_snd).neg)
  have hUU : U'⊆U := by rintro x ⟨z,hz,rfl⟩; exact (hKsub hz).1
  have hVV : V'⊆V := by rintro x ⟨z,hz,rfl⟩; exact (hKsub hz).2.1
  have hCC : C'⊆C := by rintro x ⟨z,hz,rfl⟩; exact (hKsub hz).2.2
  have hξ' : ξ∉U'+V'+C' := fun h=> hξ (Set.add_subset_add (Set.add_subset_add hUU hVV) hCC h)
  have hsub : K⊆circlePairSet U' V' C' := fun z hz=>⟨⟨z,hz,rfl⟩,⟨z,hz,rfl⟩,⟨z,hz,rfl⟩⟩
  exact (measure_mono hsub).trans (circle_compact_pair_bound hU' hV' hC' hξ')

def unitCircleTripleIntegral (U V W : Set UnitAddCircle) : ℝ :=
  ∫ a : UnitAddCircle, ∫ b : UnitAddCircle,
    U.indicator (fun _=> (1:ℝ)) a * V.indicator (fun _=> (1:ℝ)) b *
      W.indicator (fun _=> (1:ℝ)) (a+b)

theorem circle_integral_eq_area {U V W : Set UnitAddCircle}
    (hU : MeasurableSet U) (hV : MeasurableSet V) (hW : MeasurableSet W) :
    unitCircleTripleIntegral U V W = (volume (circlePairSet U V (-W))).toReal := by
  classical
  have hN : MeasurableSet (-W) := by
    convert measurable_neg hW using 1
  let S := circlePairSet U V (-W)
  have hS : MeasurableSet S := circlePairSet_measurable hU hV hN
  have hF : Integrable (S.indicator (fun _ : UnitAddCircle×UnitAddCircle => (1:ℝ))) volume :=
    (integrable_const _).indicator hS
  unfold unitCircleTripleIntegral
  calc
    _ = ∫ a : UnitAddCircle, ∫ b : UnitAddCircle, S.indicator (fun _=> (1:ℝ)) (a,b) := by
      apply integral_congr_ae
      exact ae_of_all _ (fun a => integral_congr_ae (ae_of_all _ (fun b => by
        by_cases ha : a∈U <;> by_cases hb : b∈V <;> by_cases hw : a+b∈W <;>
          simp [S,circlePairSet,ha,hb,hw])))
    _ = ∫ z : UnitAddCircle×UnitAddCircle, S.indicator (fun _=> (1:ℝ)) z := by
      exact (integral_prod _ hF).symm
    _ = _ := by rw [integral_indicator hS]; simp [measureReal_def,S]

theorem circle_area_upper {U V W : Set UnitAddCircle}
    (hU : MeasurableSet U) (hV : MeasurableSet V) (hW : MeasurableSet W)
    (hmiss : ∃ ξ : UnitAddCircle,ξ∉U+V-W) :
    unitCircleTripleIntegral U V W ≤ 1/12 := by
  obtain ⟨ξ,hξ⟩ := hmiss
  have hN : MeasurableSet (-W) := by
    convert measurable_neg hW using 1
  have hb := circle_pair_area_upper hU hV hN (ξ:=ξ) (by simpa [sub_eq_add_neg] using hξ)
  rw [circle_integral_eq_area hU hV hW]
  have h := ENNReal.toReal_mono (by simp) hb
  simpa using h

end PTZ.R564R566
