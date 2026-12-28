module
public import R552.ActualDiskDNInequality
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R552
open Set Filter Topology MeasureTheory
open scoped ENNReal

theorem actual_disk_DN_mean_consequence {J E : ℂ→ℂ}
    (hJ : AnalyticOnNhd ℂ J (Metric.closedBall 0 1))
    (hE : AnalyticOnNhd ℂ E (Metric.closedBall 0 1))
    (hJn : ∀z : ℂ,‖z‖≤1→J z≠0) (hEn : ∀z : ℂ,‖z‖≤1→E z≠0)
    (hJE : ∀z : ℂ,‖z‖=1→‖E z‖^2=1-‖J z‖^2)
    {I : ℝ} (hI : 0<I) (hE0 : E 0=(1/Real.sqrt I:ℝ))
    (U V P S : ℂ→ℝ) {a b δ : ℝ} (hb : 0<b) (hδ : 0<δ)
    (hP : ∀z : ℂ,‖z‖=1→0<P z) (hS : ∀z : ℂ,‖z‖=1→0<S z)
    (hU : ∀z : ℂ,‖z‖=1→HasDerivAt (diskRadialU J z) (U z) 1)
    (hV : ∀z : ℂ,‖z‖=1→HasDerivAt (diskRadialV E z) (V z) 1)
    (hDN : diskDNEquation J U V P S a b δ) :
    (1<a→1+δ<I) ∧ (a<1→I<1+δ) := by
  have hstrict := actual_disk_DN_strict hJ hE hJn hEn hJE U V P S hb hδ hP hS hU hV hDN
  have hmean := actual_disk_E_mean hI hE hEn hE0
  let z (t : CirclePoint) : ℂ := AddCircle.toCircle t
  let f (t : CirclePoint) : ℝ := Real.log (‖E (z t)‖^2)
  have hz : Continuous z := continuous_induced_dom.comp AddCircle.continuous_toCircle
  have hu (t : CirclePoint) : ‖z t‖=1 := Circle.norm_coe _
  have hE' : Continuous (fun t => E (z t)) := hE.continuousOn.comp_continuous hz
    (fun t => by simpa [Metric.mem_closedBall,dist_eq_norm,hu])
  have hf : Continuous f := (hE'.norm.pow 2).log (fun t => pow_ne_zero 2
    (norm_ne_zero_iff.mpr (hEn _ (hu t).le)))
  have hfint : Integrable f circleProbability := hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hc : 0<(1+δ)⁻¹ := by positivity
  have heq : 1-δ/(1+δ)=(1+δ)⁻¹ := by field_simp; ring
  constructor
  · intro ha
    have hlt (t : CirclePoint) : f t<Real.log (1+δ)⁻¹ := by
      have h := hstrict.1 ha (z t) (hu t)
      have hg : ‖E (z t)‖^2<(1+δ)⁻¹ := by rw [←heq,hJE _ (hu t)]; linarith
      exact Real.log_lt_log (sq_pos_of_pos (norm_pos_iff.mpr (hEn _ (hu t).le))) hg
    obtain ⟨x,_,hmax⟩ := isCompact_univ.exists_isMaxOn (Set.univ_nonempty : (Set.univ : Set CirclePoint).Nonempty) hf.continuousOn
    have hle : (∫ t,f t ∂circleProbability)≤f x := by
      calc _≤∫ t : CirclePoint,f x ∂circleProbability :=
            integral_mono hfint (integrable_const _) (fun t => hmax (mem_univ t))
        _=_ := by simp
    change (∫ t,f t ∂circleProbability)=Real.log I⁻¹ at hmean
    rw [hmean] at hle
    have hh := (Real.log_lt_log_iff (inv_pos.mpr hI) hc).mp (hle.trans_lt (hlt x))
    exact (inv_lt_inv₀ hI (by positivity)).mp hh
  · intro ha
    have hlt (t : CirclePoint) : Real.log (1+δ)⁻¹<f t := by
      have h := hstrict.2 ha (z t) (hu t)
      have hg : (1+δ)⁻¹<‖E (z t)‖^2 := by rw [←heq,hJE _ (hu t)]; linarith
      exact Real.log_lt_log hc hg
    obtain ⟨x,_,hmin⟩ := isCompact_univ.exists_isMinOn (Set.univ_nonempty : (Set.univ : Set CirclePoint).Nonempty) hf.continuousOn
    have hle : f x≤∫ t,f t ∂circleProbability := by
      calc _=∫ t : CirclePoint,f x ∂circleProbability := by simp
        _≤_ := integral_mono (integrable_const _) hfint (fun t => hmin (mem_univ t))
    change (∫ t,f t ∂circleProbability)=Real.log I⁻¹ at hmean
    rw [hmean] at hle
    have hh := (Real.log_lt_log_iff hc (inv_pos.mpr hI)).mp ((hlt x).trans_le hle)
    exact (inv_lt_inv₀ (by positivity) hI).mp hh
end R552
