module
public import R552.ActualToothMapGrowth
public import Mathlib.Analysis.Complex.OpenMapping
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R552
open Set Filter Topology MeasureTheory Polynomial
open scoped ENNReal BigOperators ComplexConjugate

theorem actual_upperHalfPlane_open : IsOpen upperHalfPlane := isOpen_lt continuous_const Complex.continuous_im

theorem actual_upperHalfPlane_convex : Convex ℝ upperHalfPlane := by
  intro x hx y hy a b ha hb hab
  change 0<(a • x+b • y).im
  rw [Complex.add_im,Complex.real_smul,Complex.real_smul,Complex.mul_im,Complex.mul_im]
  simp only [Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero]
  change 0<x.im at hx
  change 0<y.im at hy
  rcases ha.eq_or_lt with h|h
  · rw [←h,zero_mul,zero_add]
    exact mul_pos (by linarith) hy
  · exact add_pos_of_pos_of_nonneg (mul_pos h hx) (mul_nonneg hb hy.le)

theorem actualToothMap_analytic {n : ℕ} (hn : 0<n) (p : StrictExponent) :
    AnalyticOnNhd ℂ (actualToothMap n p) upperHalfPlane := by
  apply DifferentiableOn.analyticOnNhd _ actual_upperHalfPlane_open
  intro z hz
  exact (actualToothMap_derivative hn p hz).differentiableAt.differentiableWithinAt

theorem actualToothMap_open_image {n : ℕ} (hn : 0<n) (p : StrictExponent)
    {U : Set ℂ} (hU : U⊆upperHalfPlane) (ho : IsOpen U) :
    IsOpen (actualToothMap n p '' U) := by
  rcases (actualToothMap_analytic hn p).is_constant_or_isOpen actual_upperHalfPlane_convex.isPreconnected with h|h
  · obtain ⟨w,hw⟩ := h
    have h1 : Complex.I∈upperHalfPlane := by simp [upperHalfPlane]
    have h2 : 2*Complex.I∈upperHalfPlane := by norm_num [upperHalfPlane,Complex.mul_im]
    have he := actualToothMap_injOn hn p h1 h2 ((hw _ h1).trans (hw _ h2).symm)
    have H := congrArg Complex.im he
    norm_num [Complex.mul_im] at H
  · exact h U hU ho

def toothPeriod (n : ℕ) (p : StrictExponent) : ℝ := 2*Real.pi*toothSlope n p

theorem toothPeriod_pos (n : ℕ) (p : StrictExponent) : 0<toothPeriod n p :=
  mul_pos (by positivity) (toothSlope_pos n p)

theorem periodicExp_int_period (z : ℂ) (k : ℤ) :
    periodicExp (z+((k:ℝ)*(2*Real.pi):ℝ))=periodicExp z := by
  unfold periodicExp
  rw [add_mul,Complex.exp_add,show ((k:ℝ)*(2*Real.pi):ℝ) * (Complex.I:ℂ)=
    (k:ℂ)*(2*Real.pi*Complex.I) by push_cast; ring,Complex.exp_int_mul_two_pi_mul_I,mul_one]

theorem actualToothMap_int_period (n : ℕ) (p : StrictExponent) (z : ℂ) (k : ℤ) :
    actualToothMap n p (z+((k:ℝ)*(2*Real.pi):ℝ))=
      actualToothMap n p z+((k:ℝ)*toothPeriod n p:ℝ) := by
  unfold actualToothMap periodicToothPrimitive periodicRootLog toothPeriod toothSlope
  rw [periodicExp_int_period]
  push_cast
  ring

theorem actualToothMap_boundary_not_image {n : ℕ} (hn : 0<n) (p : StrictExponent)
    {t : ℝ} (ht : toothGap n p t) :
    toothBoundaryMap n p t∉actualToothMap n p '' upperHalfPlane := by
  rintro ⟨z,hz,he⟩
  let U := upperHalfPlane∩{w : ℂ | z.im/2<w.im}
  have hz0 : 0<z.im := hz
  have hU : U⊆upperHalfPlane := inter_subset_left
  have ho : IsOpen U := actual_upperHalfPlane_open.inter (isOpen_lt continuous_const Complex.continuous_im)
  have hzU : z∈U := ⟨hz,by change z.im/2<z.im; linarith⟩
  have hN : actualToothMap n p '' U∈𝓝 (toothBoundaryMap n p t) :=
    (actualToothMap_open_image hn p hU ho).mem_nhds ⟨z,hzU,he⟩
  have h1 := (actualToothMap_boundary_limit p ht).eventually_mem hN
  have h2 : ∀ᶠ v : ℂ in 𝓝[upperHalfPlane] (t:ℂ),v.im<z.im/2 := by
    apply mem_nhdsWithin_of_mem_nhds
    exact (isOpen_lt Complex.continuous_im continuous_const).mem_nhds (by
      change (t:ℂ).im<z.im/2
      simpa using half_pos hz0)
  haveI : NeBot (𝓝[upperHalfPlane] (t:ℂ)) := by
    rw [←mem_closure_iff_nhdsWithin_neBot]
    apply Metric.mem_closure_iff.mpr
    intro r hr
    use (t:ℂ)+((r/2:ℝ):ℂ)*Complex.I
    constructor
    · norm_num [upperHalfPlane,Complex.add_im,Complex.mul_im,hr]
    · rw [dist_comm,dist_eq_norm,show (t:ℂ)+((r/2:ℝ):ℂ)*Complex.I-(t:ℂ)=((r/2:ℝ):ℂ)*Complex.I by ring,
          norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity)]
      linarith
  obtain ⟨v,hv,hv',hv''⟩ := (h1.and (h2.and self_mem_nhdsWithin)).exists
  obtain ⟨u,hu,huv⟩ := hv
  have h := actualToothMap_injOn hn p (hU hu) hv'' huv
  have hh : z.im/2<u.im := hu.2
  rw [h] at hh
  exact (not_lt_of_ge hh.le) hv'

def toothArc (c : ℝ) : Set ℂ :=
  {z | |z.re-c|<Real.pi/2 ∧ z.im=Real.log (Real.cos (z.re-c))}

theorem actualToothMap_avoids_all_arcs {n : ℕ} (hn : 0<n) (p : StrictExponent) (j : Fin (n+1))
    (k : ℤ) : Disjoint (actualToothMap n p '' upperHalfPlane) (toothArc (toothCenter p j.val+(k:ℝ)*toothPeriod n p)) := by
  rw [Set.disjoint_left]
  intro w hw hArc
  rcases hw with ⟨z,hz,rfl⟩
  let T := (k:ℝ)*toothPeriod n p
  let θ := (actualToothMap n p z).re-(toothCenter p j.val+T)
  have hθ : θ∈Ioo (-Real.pi/2) (Real.pi/2) := by
    have h : |θ|<Real.pi/2 := hArc.1
    change -Real.pi/2<θ ∧ θ<Real.pi/2
    constructor <;> linarith [(abs_lt.mp h).1,(abs_lt.mp h).2]
  obtain ⟨t,ht,he⟩ := actual_tooth_arc_surjective hn p j hθ
  have hZ : z-((k:ℝ)*(2*Real.pi):ℝ)∈upperHalfPlane := by
    change 0<(z-((k:ℝ)*(2*Real.pi):ℝ)).im
    change 0<z.im at hz
    simpa [Complex.sub_im] using hz
  have hp := actualToothMap_int_period n p (z-((k:ℝ)*(2*Real.pi):ℝ)) k
  rw [sub_add_cancel] at hp
  have H : actualToothMap n p (z-((k:ℝ)*(2*Real.pi):ℝ))=toothBoundaryMap n p t := by
    apply Complex.ext
    · have hr := congrArg Complex.re hp
      rw [he]
      simp only [Complex.add_re,Complex.ofReal_re,Complex.mul_re,Complex.I_re,Complex.I_im,Complex.ofReal_im,zero_mul,mul_zero,sub_zero,add_zero] at hr ⊢
      unfold θ T at *
      linarith
    · have hi := congrArg Complex.im hp
      rw [he]
      simp only [Complex.add_im,Complex.ofReal_im,Complex.mul_im,Complex.I_re,Complex.I_im,Complex.ofReal_re,zero_mul,one_mul,zero_add,add_zero] at hi ⊢
      exact hi.symm.trans hArc.2
  exact actualToothMap_boundary_not_image hn p (actual_toothGap_between_nodes p j ht) ⟨_,hZ,H⟩
end R552
