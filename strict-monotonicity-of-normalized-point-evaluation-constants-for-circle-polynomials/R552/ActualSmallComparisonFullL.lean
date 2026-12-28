module
public import R552.ActualSmallComparisonReflectRoots
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R552
open Classical Set Filter Topology MeasureTheory Polynomial
open scoped ENNReal BigOperators ComplexConjugate

def smallComparisonRight (n : ℕ) (p : StrictExponent) : Set ℂ :=
  {z | z∈actualComparisonFullStrip ∧
    ∀ v∈({z,conj z}:Set ℂ), v∈upperHalfPlane →
      uniformOffset (p:ℝ)<(actualToothMap n p v).re ∧
      (actualToothMap n p v).re<toothPeriod n p-uniformOffset (p:ℝ)}

theorem smallComparisonRight_real {n : ℕ} (p : StrictExponent) {t : ℝ}
    (ht : t∈Ioo (0:ℝ) (2*Real.pi)) : (t:ℂ)∈smallComparisonRight n p := by
  refine ⟨by simpa [actualComparisonFullStrip] using ht,?_⟩
  intro v hv hy
  simp only [Complex.conj_ofReal,Set.mem_insert_iff,Set.mem_singleton_iff,or_self] at hv
  subst v
  simp [upperHalfPlane] at hy

theorem smallComparisonRight_conj {n : ℕ} (p : StrictExponent) {z : ℂ} :
    conj z∈smallComparisonRight n p ↔ z∈smallComparisonRight n p := by
  have he : ({conj z,conj (conj z)}:Set ℂ)={z,conj z} := by
    simp only [Complex.conj_conj]; exact Set.pair_comm _ _
  simp [smallComparisonRight,actualComparisonFullStrip,Complex.conj_re,he, and_comm]

theorem smallComparisonRight_upper {n : ℕ} (p : StrictExponent) {z : ℂ} (hz : z∈upperHalfPlane) :
    z∈smallComparisonRight n p ↔ z∈actualComparisonFullStrip ∧
      uniformOffset (p:ℝ)<(actualToothMap n p z).re ∧
      (actualToothMap n p z).re<toothPeriod n p-uniformOffset (p:ℝ) := by
  constructor
  · intro h
    exact ⟨h.1,h.2 z (by simp) hz⟩
  · intro h
    refine ⟨h.1,?_⟩
    intro v hv hv'
    rcases Set.mem_insert_iff.mp hv with hV|hV
    · subst v; exact h.2
    · simp only [Set.mem_singleton_iff] at hV
      subst v
      change 0<(conj z).im at hv'
      rw [Complex.conj_im] at hv'
      linarith [show 0<z.im from hz]

theorem smallComparisonRight_open {n : ℕ} (hn : 0<n) (p : StrictExponent) :
    IsOpen (smallComparisonRight n p) := by
  apply isOpen_iff_mem_nhds.mpr
  intro z hz
  have upper (w : ℂ) (hw : w∈smallComparisonRight n p) (hy : w∈upperHalfPlane) :
      smallComparisonRight n p∈𝓝 w := by
    have h := (smallComparisonRight_upper p hy).mp hw
    have hc : ContinuousAt (fun u:ℂ=>(actualToothMap n p u).re) w :=
      Complex.continuous_re.continuousAt.comp (actualToothMap_derivative hn p hy).continuousAt
    filter_upwards [actualComparisonFullStrip_open.mem_nhds h.1,actual_upperHalfPlane_open.mem_nhds hy,
      hc.eventually (Ioi_mem_nhds h.2.1),hc.eventually (Iio_mem_nhds h.2.2)] with v hv hy' hl hr
    exact (smallComparisonRight_upper p hy').mpr ⟨hv,hl,hr⟩
  rcases lt_trichotomy 0 z.im with hy|hy|hy
  · exact upper z hz hy
  · let t := z.re
    have he : (t:ℂ)=z := Complex.ext rfl (by simpa using hy)
    have ht : t∈Ioo (0:ℝ) (2*Real.pi) := hz.1
    obtain ⟨r,hr,hbound⟩ := Metric.mem_nhdsWithin_iff.mp (smallComparison_eventually_right hn p ht)
    filter_upwards [Metric.ball_mem_nhds z hr,actualComparisonFullStrip_open.mem_nhds hz.1] with v hv hsv
    refine ⟨hsv,?_⟩
    intro u hu hu'
    have hdist : dist u (t:ℂ)<r := by
      rcases Set.mem_insert_iff.mp hu with H|H
      · subst u; simpa [he] using hv
      · simp only [Set.mem_singleton_iff] at H
        subst u
        rw [dist_eq_norm,show conj v-(t:ℂ)=conj (v-(t:ℂ)) by simp,Complex.norm_conj,←dist_eq_norm,he]
        exact hv
    exact hbound ⟨hdist,hu'⟩
  · have hZ := (smallComparisonRight_conj p).mpr hz
    have H := upper (conj z) hZ (by simpa [upperHalfPlane,Complex.conj_im] using hy)
    exact (Complex.continuous_conj.continuousAt.tendsto.eventually H).mono (fun w hw=>(smallComparisonRight_conj p).mp hw)

theorem smallComparisonFullL_differentiable {n : ℕ} (hn : 0<n) (p : StrictExponent) (hp : (p:ℝ)≤2)
    {z : ℂ} (hz : z∈smallComparisonRight n p) : DifferentiableAt ℂ (actualComparisonFullL n p) z := by
  have hdom (w : ℂ) (hw : w∈smallComparisonRight n p) :
      ∀ v∈({w,conj w}:Set ℂ),v∈upperHalfPlane→actualToothMap n p v∈uniformToothDomain (p:ℝ) := by
    intro v hv hy
    exact smallComparison_local_domain hn p hp hy (hw.2 v hv hy).1.le (hw.2 v hv hy).2.le
  by_cases hR : z∈actualComparisonRootSet n p
  · let t := z.re
    have hreal : (t:ℂ)=z := Complex.ext rfl (by simpa using (actualComparisonRootSet_real p hR).symm)
    have ht : t∈Ioo (0:ℝ) (2*Real.pi) := hz.1
    have hroot := actualComparisonRootSet_internal p hR hz.1
    obtain ⟨r,hr,C,hC⟩ := smallComparisonReflectedL_locally_bounded_root hn p hp ht hroot
    let E := actualComparisonRootSet n p \ {z}
    have hE : IsClosed E := ((actualComparisonRootSet_finite n p).diff : E.Finite).isClosed
    have hzE : z∈Eᶜ := by simp [E]
    let S := Metric.ball z r∩smallComparisonRight n p∩Eᶜ
    have hSo : IsOpen S := (Metric.isOpen_ball.inter (smallComparisonRight_open hn p)).inter hE.isOpen_compl
    have hzS : z∈S := ⟨⟨Metric.mem_ball_self hr,hz⟩,hzE⟩
    have hSn : S∈𝓝 z := hSo.mem_nhds hzS
    have hdiff : DifferentiableOn ℂ (actualComparisonReflectedL n p) (S \ {z}) := by
      intro w hw
      have hwr : w∉actualComparisonRootSet n p := by
        intro h
        exact hw.1.2 ⟨h,hw.2⟩
      exact (smallComparisonReflectedL_diff_off_roots hn p hp hw.1.1.2.1.1 hw.1.1.2.1.2 hwr
        (hdom w hw.1.1.2)).differentiableWithinAt
    have hbdd : BddAbove (norm ∘ actualComparisonReflectedL n p '' (S \ {z})) := by
      refine ⟨C,?_⟩
      rintro a ⟨w,hw,rfl⟩
      have hh := hw.1.1.1
      rw [←hreal] at hh
      exact hC w hh
    have hd := (Complex.differentiableOn_update_limUnder_of_bddAbove hSn hdiff hbdd).differentiableAt hSn
    apply hd.congr_of_eventuallyEq
    filter_upwards [hSn] with w hw
    by_cases H : w=z
    · subst w
      simp [Function.update,actualComparisonFullL,hR]
    · have hwr : w∉actualComparisonRootSet n p := fun h=>hw.2 ⟨h,H⟩
      simp [Function.update,hwr,H,actualComparisonFullL]
  · have hRclosed := (actualComparisonRootSet_finite n p).isClosed
    apply (smallComparisonReflectedL_diff_off_roots hn p hp hz.1.1 hz.1.2 hR (hdom z hz)).congr_of_eventuallyEq
    filter_upwards [hRclosed.isOpen_compl.mem_nhds hR] with w hw
    exact (if_neg (show w∉actualComparisonRootSet n p from hw))

theorem smallComparisonFullL_analytic {n : ℕ} (hn : 0<n) (p : StrictExponent) (hp : (p:ℝ)≤2) :
    AnalyticOnNhd ℂ (actualComparisonFullL n p) (smallComparisonRight n p) := by
  apply DifferentiableOn.analyticOnNhd _ (smallComparisonRight_open hn p)
  intro z hz
  exact (smallComparisonFullL_differentiable hn p hp hz).differentiableWithinAt

end R552
