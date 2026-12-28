module
public import R552.ActualDiskDNReceiver
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R552
open Set Filter Topology MeasureTheory
open scoped ENNReal

/-- The exact analytical boundary equation; the sign is inferred by the
actual extrema of the two zero-free analytic functions (not assumed). -/
def diskDNEquation (J : ℂ→ℂ) (U V P S : ℂ→ℝ) (a b δ : ℝ) : Prop :=
  ∀ z : ℂ,‖z‖=1→U z-(1+(‖J z‖^2)⁻¹)/2*V z=
    b*(δ*(‖J z‖^2)⁻¹-(1+δ))*P z+(a-1)*S z

theorem disk_DN_min_algebra {u U V P S a b δ : ℝ}
    (hu : 0<u) (hU : U≤0) (hV : 0≤V)
    (ha : 1<a) (hb : 0<b) (hδ : 0<δ) (hP : 0<P) (hS : 0<S)
    (h : U-(1+(u^2)⁻¹)/2*V=b*(δ*(u^2)⁻¹-(1+δ))*P+(a-1)*S) :
    δ/(1+δ)<u^2 := by
  have hcoef : 0≤(1+(u^2)⁻¹)/2 := by positivity
  have hpos : 0<(a-1)*S := mul_pos (by linarith) hS
  have hleft : U-(1+(u^2)⁻¹)/2*V≤0 := sub_nonpos.mpr (hU.trans (mul_nonneg hcoef hV))
  have hR : b*(δ*(u^2)⁻¹-(1+δ))*P<0 := by linarith
  have hR' : δ*(u^2)⁻¹-(1+δ)<0 := by
    by_contra! hn
    linarith [mul_nonneg (mul_nonneg hb.le hn) hP.le]
  have ht : 0<u^2 := sq_pos_of_pos hu
  have hsub : δ/(u^2)<1+δ := by
    rw [div_eq_mul_inv]
    linarith
  rw [div_lt_iff₀ (by positivity)] at hsub
  exact (div_lt_iff₀ (by positivity : 0<1+δ)).mpr (by simpa [mul_comm] using hsub)

theorem disk_DN_max_algebra {u U V P S a b δ : ℝ}
    (hu : 0<u) (hU : 0≤U) (hV : V≤0)
    (ha : a<1) (hb : 0<b) (hδ : 0<δ) (hP : 0<P) (hS : 0<S)
    (h : U-(1+(u^2)⁻¹)/2*V=b*(δ*(u^2)⁻¹-(1+δ))*P+(a-1)*S) :
    u^2<δ/(1+δ) := by
  have hcoef : 0≤(1+(u^2)⁻¹)/2 := by positivity
  have hneg : (a-1)*S<0 := mul_neg_of_neg_of_pos (by linarith) hS
  have hleft : 0≤U-(1+(u^2)⁻¹)/2*V := sub_nonneg.mpr ((mul_nonpos_of_nonneg_of_nonpos hcoef hV).trans hU)
  have hR : 0<b*(δ*(u^2)⁻¹-(1+δ))*P := by linarith
  have hR' : 0<δ*(u^2)⁻¹-(1+δ) := by
    by_contra! hn
    linarith [mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hb.le hn) hP.le]
  have ht : 0<u^2 := sq_pos_of_pos hu
  have hsub : 1+δ<δ/(u^2) := by rw [div_eq_mul_inv]; linarith
  rw [lt_div_iff₀ ht] at hsub
  exact (lt_div_iff₀ (by positivity : 0<1+δ)).mpr (by simpa [mul_comm] using hsub)

/-- Full compact-circle strict consequence of the exact DN equation. -/
theorem actual_disk_DN_strict {J E : ℂ→ℂ}
    (hJ : AnalyticOnNhd ℂ J (Metric.closedBall 0 1))
    (hE : AnalyticOnNhd ℂ E (Metric.closedBall 0 1))
    (hJn : ∀z : ℂ,‖z‖≤1→J z≠0) (hEn : ∀z : ℂ,‖z‖≤1→E z≠0)
    (hJE : ∀z : ℂ,‖z‖=1→‖E z‖^2=1-‖J z‖^2)
    (U V P S : ℂ→ℝ) {a b δ : ℝ} (hb : 0<b) (hδ : 0<δ)
    (hP : ∀z : ℂ,‖z‖=1→0<P z) (hS : ∀z : ℂ,‖z‖=1→0<S z)
    (hU : ∀z : ℂ,‖z‖=1→HasDerivAt (diskRadialU J z) (U z) 1)
    (hV : ∀z : ℂ,‖z‖=1→HasDerivAt (diskRadialV E z) (V z) 1)
    (hDN : diskDNEquation J U V P S a b δ) :
    (1<a→∀ z : ℂ,‖z‖=1→δ/(1+δ)<‖J z‖^2) ∧
    (a<1→∀ z : ℂ,‖z‖=1→‖J z‖^2<δ/(1+δ)) := by
  let T := Metric.sphere (0:ℂ) 1
  have hcompact : IsCompact T := isCompact_sphere _ _
  have hne : T.Nonempty := ⟨1,by simp [T]⟩
  have hcont : ContinuousOn (fun z => ‖J z‖) T := hJ.continuousOn.norm.mono Metric.sphere_subset_closedBall
  have he (z : ℂ) : z∈T↔‖z‖=1 := by simp [T,Metric.mem_sphere,dist_eq_norm]
  constructor
  · intro ha
    obtain ⟨z,hz,hmin⟩ := hcompact.exists_isMinOn hne hcont
    have hz' := (he z).mp hz
    have hm (w : ℂ) (hw : ‖w‖=1) : ‖J z‖≤‖J w‖ := hmin ((he w).mpr hw)
    have hsign := actual_disk_DN_min_signs hJ hE hJn hEn hJE hz' hm (hU z hz') (hV z hz')
    have hstrict := disk_DN_min_algebra (norm_pos_iff.mpr (hJn z hz'.le)) hsign.1 hsign.2
      ha hb hδ (hP z hz') (hS z hz') (hDN z hz')
    intro w hw
    exact hstrict.trans_le (by simpa only [pow_two] using mul_self_le_mul_self (norm_nonneg (J z)) (hm w hw))
  · intro ha
    obtain ⟨z,hz,hmax⟩ := hcompact.exists_isMaxOn hne hcont
    have hz' := (he z).mp hz
    have hm (w : ℂ) (hw : ‖w‖=1) : ‖J w‖≤‖J z‖ := hmax ((he w).mpr hw)
    have hsign := actual_disk_DN_max_signs hJ hE hJn hEn hJE hz' hm (hU z hz') (hV z hz')
    have hstrict := disk_DN_max_algebra (norm_pos_iff.mpr (hJn z hz'.le)) hsign.1 hsign.2
      ha hb hδ (hP z hz') (hS z hz') (hDN z hz')
    intro w hw
    exact lt_of_le_of_lt (by simpa only [pow_two] using mul_self_le_mul_self (norm_nonneg (J w)) (hm w hw)) hstrict

end R552
