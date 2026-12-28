module
public import R552.ActualAnalyticStripMinimum
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R552
open Set Filter Topology MeasureTheory Polynomial InnerProductSpace
open scoped ENNReal BigOperators ComplexConjugate

theorem actual_toothDomain_shift {n : ℕ} (hn : 0<n) (p : StrictExponent) {w : ℂ}
    (hw : w∈actualToothDomain n p) (k : ℤ) :
    w+((k:ℝ)*toothPeriod n p:ℝ)∈actualToothDomain n p := by
  obtain ⟨z,hz,rfl⟩ := (actual_toothMap_image_eq hn p).symm ▸ hw
  rw [←actualToothMap_int_period]
  exact actualToothMap_image_subset_domain hn p ⟨_,by
    change 0<(z+((k:ℝ)*(2*Real.pi):ℝ)).im
    have H : 0<z.im := hz
    simpa [Complex.add_im] using H,rfl⟩

theorem actual_toothQ_minus_period {n : ℕ} (hn : 0<n) (p : StrictExponent) {w : ℂ}
    (hw : w∈actualToothDomain n p) :
    toothQ n hn p (w-(toothPeriod n p:ℂ))=Real.pi-toothQ n hn p w := by
  have hw' : w-(toothPeriod n p:ℂ)∈actualToothDomain n p := by
    simpa [sub_eq_add_neg] using actual_toothDomain_shift hn p hw (-1)
  have H := actual_toothQ_period hn p hw'
  rw [sub_add_cancel] at H
  linarith

theorem actual_toothQ_two_minus_period {n : ℕ} (hn : 0<n) (p : StrictExponent) {w : ℂ}
    (hw : w∈actualToothDomain n p) :
    toothQ n hn p (w-(2*toothPeriod n p:ℝ))=toothQ n hn p w := by
  have hw' : w-(toothPeriod n p:ℂ)∈actualToothDomain n p := by
    simpa [sub_eq_add_neg] using actual_toothDomain_shift hn p hw (-1)
  rw [show w-((2*toothPeriod n p:ℝ):ℂ)=w-(toothPeriod n p:ℂ)-(toothPeriod n p:ℂ) by push_cast; ring,
    actual_toothQ_minus_period hn p hw',actual_toothQ_minus_period hn p hw]
  ring

theorem actual_toothQ_boundary_tooth_zero {n : ℕ} (hn : 0<n) (p : StrictExponent) (j : Fin (n+1)) {w : ℂ}
    (hw : w∈toothArc (toothCenter p j.val)) :
    Tendsto (toothQ n hn p) (𝓝[actualToothDomain n p] w) (𝓝 0) := by
  let θ := w.re-toothCenter p j.val
  have hθ : θ∈Ioo (-Real.pi/2) (Real.pi/2) := by
    have h : |θ|<Real.pi/2 := hw.1
    change -Real.pi/2<θ∧θ<Real.pi/2
    constructor <;> linarith [(abs_lt.mp h).1,(abs_lt.mp h).2]
  obtain ⟨t,ht,he⟩ := actual_tooth_arc_surjective hn p j hθ
  have H : toothBoundaryMap n p t=w := by
    rw [he]
    apply Complex.ext
    · simp [θ,Complex.add_re,Complex.mul_re]
    · simp [Complex.add_im,Complex.mul_im,θ,hw.2]
  rw [←H]
  exact actual_toothQ_boundary_zero hn p (actual_toothGap_between_nodes p j ht)

theorem actual_toothQ_boundary_tooth_next {n : ℕ} (hn : 0<n) (p : StrictExponent) (j : Fin (n+1)) {w : ℂ}
    (hw : w∈toothArc (toothCenter p j.val+toothPeriod n p)) :
    Tendsto (toothQ n hn p) (𝓝[actualToothDomain n p] w) (𝓝 Real.pi) := by
  let T := toothPeriod n p
  have hArc : w-(T:ℂ)∈toothArc (toothCenter p j.val) := by
    unfold toothArc at hw ⊢
    change _ ∧ _
    simp only [Complex.sub_re,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im,sub_zero]
    rw [sub_sub,add_comm T]
    exact hw
  have hShift : Tendsto (fun v : ℂ => v-(T:ℂ)) (𝓝[actualToothDomain n p] w)
      (𝓝[actualToothDomain n p] (w-(T:ℂ))) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨(continuous_id.sub continuous_const).continuousAt.continuousWithinAt,?_⟩
    filter_upwards [self_mem_nhdsWithin] with v hv
    simpa [T,sub_eq_add_neg] using actual_toothDomain_shift hn p hv (-1)
  have h := (actual_toothQ_boundary_tooth_zero hn p j hArc).comp hShift
  have H := h.const_sub Real.pi
  rw [sub_zero] at H
  apply H.congr'
  filter_upwards [self_mem_nhdsWithin] with v hv
  change Real.pi-toothQ n hn p (v-(T:ℂ))=_
  rw [actual_toothQ_minus_period hn p hv]
  ring

theorem actual_toothQ_boundary_tooth_prev {n : ℕ} (hn : 0<n) (p : StrictExponent) (j : Fin (n+1)) {w : ℂ}
    (hw : w∈toothArc (toothCenter p j.val-toothPeriod n p)) :
    Tendsto (toothQ n hn p) (𝓝[actualToothDomain n p] w) (𝓝 Real.pi) := by
  let T := toothPeriod n p
  have hArc : w+(T:ℂ)∈toothArc (toothCenter p j.val) := by
    unfold toothArc at hw ⊢
    change _ ∧ _
    simp only [Complex.add_re,Complex.add_im,Complex.ofReal_re,Complex.ofReal_im,add_zero]
    rw [show w.re+T-toothCenter p j.val=w.re-(toothCenter p j.val-T) by ring]
    exact hw
  have hShift : Tendsto (fun v : ℂ => v+(T:ℂ)) (𝓝[actualToothDomain n p] w)
      (𝓝[actualToothDomain n p] (w+(T:ℂ))) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨(continuous_id.add continuous_const).continuousAt.continuousWithinAt,?_⟩
    filter_upwards [self_mem_nhdsWithin] with v hv
    simpa [T] using actual_toothDomain_shift hn p hv 1
  have h := (actual_toothQ_boundary_tooth_zero hn p j hArc).comp hShift
  have H := h.const_sub Real.pi
  rw [sub_zero] at H
  apply H.congr'
  filter_upwards [self_mem_nhdsWithin] with v hv
  change Real.pi-toothQ n hn p (v+(T:ℂ))=_
  rw [actual_toothQ_period hn p hv]
  ring

theorem actual_toothDomain_boundary_arc {n : ℕ} (p : StrictExponent) {w : ℂ}
    (hw : w∈closure (actualToothDomain n p)) (hnot : w∉actualToothDomain n p) :
    ∃ j : Fin (n+1), ∃ k : ℤ, w∈toothArc (toothCenter p j.val+(k:ℝ)*toothPeriod n p) := by
  change ¬∀ j : Fin (n+1), ∀ k : ℤ, w∉closedTooth (toothCenter p j.val+(k:ℝ)*toothPeriod n p) at hnot
  push_neg at hnot
  obtain ⟨j,k,h⟩ := hnot
  let c := toothCenter p j.val+(k:ℝ)*toothPeriod n p
  have hsub : actualToothDomain n p⊆(toothBelow c)ᶜ := by
    intro z hz hz'
    exact hz j k ⟨hz'.1,hz'.2.le⟩
  have hc : w∉toothBelow c := (actual_toothBelow_open c).isClosed_compl.closure_subset_iff.mpr hsub hw
  refine ⟨j,k,h.1,le_antisymm h.2 (le_of_not_gt ?_)⟩
  intro hlt
  exact hc ⟨h.1,hlt⟩
end R552
