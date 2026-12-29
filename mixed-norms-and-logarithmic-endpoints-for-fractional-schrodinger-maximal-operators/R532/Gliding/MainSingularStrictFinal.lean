module
public import R532.Gliding.MainSingularSmoothing

@[expose] public section
namespace R532
open MeasureTheory Set Filter
open scoped Classical ENNReal Topology
noncomputable section
set_option maxHeartbeats 3000000

theorem mainPaperWeakBound_transfer {α s γ κ τ s' γ' κ' τ':ℝ}(hs:s<s')
    {p q:ℝ≥0∞}(hp:1≤p){U:Set ℝ}
    (H:actualMixedWeakBound α s γ κ τ p q U):
    actualMixedWeakBound α s' γ' κ' τ' p q U:=by
  obtain ⟨C,hC,hB⟩:=H
  let d:=s'-s
  let a:=γ'-γ
  let b:=κ'-κ
  let c:=τ'-τ
  obtain ⟨D,hD,hL⟩:=mainPaperSmoothing_all (δ:=d) (sub_pos.mpr hs) a b c
  refine ⟨C*D,mul_pos hC hD,?_⟩
  intro g E hE hEU hE0 hEf ell hell hObs
  let f:=mainPaperWeight (-d) (-a) (-b) (-c) g
  have HE:actualEndpointMaximal α s γ κ τ f=actualEndpointMaximal α s' γ' κ' τ' g:=by
    funext x
    unfold f
    rw [mainPaperWeight_maximal_transport]
    simp [d,a,b,c]
  have h':∀ᵐ x∂volume.restrict E,ENNReal.ofReal ell≤actualEndpointMaximal α s γ κ τ f x:=by rw [HE];exact hObs
  rw [ENNReal.ofReal_mul hC.le,mul_assoc]
  exact (hB f E hE hEU hE0 hEf ell hell h').trans
    (mul_le_mul_of_nonneg_left (hL p hp g) (by positivity))

theorem actual_main_singular_output_strict {α s γ κ τ b:ℝ}(hα:0<α)(hα1:α<1)(hb:1≤b)
    (hs:actualMixedCriticalOrder α 1 (ENNReal.ofReal b)<s):
    mainPaperStrongBound α s γ κ τ 1 (ENNReal.ofReal b) univ ∧
      actualMixedWeakBound α s γ κ τ 1 (ENNReal.ofReal b) univ:=by
  rw [mainSingularCritical_eq_output hα hb] at hs
  obtain ⟨hs₀,hs₁,hκ⟩:=shortRatesEndpointCritical_properties hα hα1 hb
  have hLog:1<b*(2:ℝ):=by linarith
  have hStrong:=mainSingular_output_upper hα hα1 hs₀ hs₁ hb hLog hκ
  have hWeak:=mainSingularWeak_of_strong_finite hα hs₀ (zero_lt_one.trans_le hb) hStrong
  have H:mainPaperStrongBound α (shortRatesEndpointCritical α b) 2 0 0 1 (ENNReal.ofReal b) univ:=hStrong
  exact ⟨mainPaperStrongBound_transfer hs le_rfl H,mainPaperWeakBound_transfer hs le_rfl hWeak⟩

theorem actual_main_singular_input_strict {α s γ κ τ b:ℝ}(hα:0<α)(hα1:α<1)(hb:1≤b)
    {p:ℝ≥0∞}[ENNReal.HolderConjugate (ENNReal.ofReal b) p]
    (hs:actualMixedCriticalOrder α p ∞<s):
    mainPaperStrongBound α s γ κ τ p ∞ univ ∧
      actualMixedWeakBound α s γ κ τ p ∞ univ:=by
  rw [mainSingularCritical_eq_input hα hb] at hs
  obtain ⟨hs₀,hs₁,hκ⟩:=shortRatesEndpointCritical_properties hα hα1 hb
  have hp:1≤p:=ENNReal.HolderConjugate.one_le p (ENNReal.ofReal b)
  have hLog:1<b*(2:ℝ):=by linarith
  have hStrong:=mainSingular_input_upper hα hα1 hs₀ hs₁ hb hLog hκ (p:=p)
  have hWeak:=mainSingularWeak_of_strong_infty hα hs₀ hStrong
  have H:mainPaperStrongBound α (shortRatesEndpointCritical α b) 2 0 0 p ∞ univ:=hStrong
  exact ⟨mainPaperStrongBound_transfer hs hp H,mainPaperWeakBound_transfer hs hp hWeak⟩

theorem actual_main_singular_infty_strict {α s γ κ τ:ℝ}(hα:0<α)(hs:actualMixedCriticalOrder α 1 ∞<s):
    mainPaperStrongBound α s γ κ τ 1 ∞ univ ∧ actualMixedWeakBound α s γ κ τ 1 ∞ univ:=by
  rw [mainSingularCritical_one_infty hα] at hs
  have hStrong:=mainSingular_infty_upper hα (γ:=2) (by norm_num)
  have hWeak:=mainSingularWeak_of_strong_infty hα (hs:=zero_lt_one) hStrong
  have H:mainPaperStrongBound α 1 2 0 0 1 ∞ univ:=hStrong
  exact ⟨mainPaperStrongBound_transfer hs le_rfl H,mainPaperWeakBound_transfer hs le_rfl hWeak⟩

theorem mainSingularConjugate_finite {p:ℝ≥0∞}(hp:1<p):
    ∃b:ℝ,1≤b ∧ ENNReal.HolderConjugate (ENNReal.ofReal b) p:=by
  let q:=ENNReal.conjExponent p
  have hq:1≤q:=by unfold q ENNReal.conjExponent;exact le_self_add
  have hqt:q≠∞:=by
    unfold q ENNReal.conjExponent
    exact (ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top,lt_top_iff_ne_top.mpr (ENNReal.inv_ne_top.mpr (tsub_pos_of_lt hp).ne')⟩).ne
  let b:=q.toReal
  have hb:1≤b:=by
    have H:=ENNReal.toReal_mono hqt hq
    simpa only [ENNReal.toReal_one] using H
  have hEq:ENNReal.ofReal b=q:=ENNReal.ofReal_toReal hqt
  refine ⟨b,hb,?_⟩
  rw [hEq]
  exact (ENNReal.HolderConjugate.conjExponent hp.le).symm

/-- All singular pairs p=1 or q=∞, with no restriction on the size of s
above the actual critical order. Any fixed real logarithm powers are allowed. -/
theorem actual_main_singular_strict {α s γ κ τ:ℝ}(hα:0<α)(hα1:α<1)
    {p q:ℝ≥0∞}(hp:1≤p)(hpq:p≤q)(hSing:p=1 ∨ q=∞)(hs:actualMixedCriticalOrder α p q<s):
    mainPaperStrongBound α s γ κ τ p q univ ∧ actualMixedWeakBound α s γ κ τ p q univ:=by
  by_cases hp1:p=1
  · subst p
    by_cases hq:q=∞
    · subst q
      exact actual_main_singular_infty_strict hα hs
    · let b:=q.toReal
      have hb:1≤b:=by
        have H:=ENNReal.toReal_mono hq hpq
        simpa only [ENNReal.toReal_one] using H
      have hEq:ENNReal.ofReal b=q:=ENNReal.ofReal_toReal hq
      rw [←hEq] at hs ⊢
      exact actual_main_singular_output_strict hα hα1 hb hs
  · have hq:q=∞:=hSing.resolve_left hp1
    subst q
    have hp':1<p:=lt_of_le_of_ne hp (Ne.symm hp1)
    obtain ⟨b,hb,hConj⟩:=mainSingularConjugate_finite hp'
    letI:ENNReal.HolderConjugate (ENNReal.ofReal b) p:=hConj
    exact actual_main_singular_input_strict hα hα1 hb hs

end
end R532
