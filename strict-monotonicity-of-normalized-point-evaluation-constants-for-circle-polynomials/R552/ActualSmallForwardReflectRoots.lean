module
public import R552.ActualSmallForwardReflectGap
public import Mathlib.Analysis.Calculus.Deriv.Star
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R552
open Classical Set Filter Topology MeasureTheory Polynomial
open scoped ENNReal BigOperators ComplexConjugate

def smallForwardStrip (n : ℕ) : Set ℂ := {z | 0<z.re ∧ z.re<(n+1:ℝ)}
theorem smallForwardStrip_open (n : ℕ) : IsOpen (smallForwardStrip n) :=
  (isOpen_lt continuous_const Complex.continuous_re).inter (isOpen_lt Complex.continuous_re continuous_const)
def smallForwardRootSet (n : ℕ) : Set ℂ := Set.range (fun i:Fin (n+2)=>(i.val:ℂ))
theorem smallForwardRootSet_finite (n : ℕ) : (smallForwardRootSet n).Finite := Set.finite_range _
theorem smallForwardRootSet_real {n : ℕ} {z : ℂ} (hz : z∈smallForwardRootSet n) : z.im=0 := by
  rcases hz with ⟨i,rfl⟩; simp

theorem smallForward_exists_gap {n : ℕ} {t : ℝ} (ht : t∈Ioo (0:ℝ) (n+1:ℝ))
    (hR : (t:ℂ)∉smallForwardRootSet n) : ∃ j : Fin (n+1), t∈smallForwardGapInterval j := by
  let k := ⌊t⌋₊
  have hk0 : (k:ℝ)≤t := Nat.floor_le ht.1.le
  have hk1 : t<(k:ℝ)+1 := Nat.lt_floor_add_one t
  have hk : k<n+1 := by exact_mod_cast hk0.trans_lt ht.2
  let j : Fin (n+1) := ⟨k,hk⟩
  refine ⟨j,lt_of_le_of_ne hk0 ?_,hk1⟩
  intro he
  exact hR ⟨⟨k,by omega⟩,by change (k:ℂ)=(t:ℂ); exact_mod_cast he⟩

theorem smallForwardReflectedF_diff_off_roots {n : ℕ} (hn : 0<n) (p : StrictExponent) (hp : (p:ℝ)<2)
    {z : ℂ} (hz : z∈smallForwardStrip n) (hR : z∉smallForwardRootSet n) :
    DifferentiableAt ℂ (smallForwardReflectedF n hn p) z := by
  rcases lt_trichotomy 0 z.im with h|h|h
  · exact (smallForwardReflectedF_upper_derivative hn p hp h hz.1.le hz.2.le).differentiableAt
  · have he : (z.re:ℂ)=z := Complex.ext rfl (by simpa using h)
    obtain ⟨j,hj⟩ := smallForward_exists_gap hz (he.symm ▸ hR)
    rw [←he]
    exact (smallForwardReflectedF_gap_derivative hn p hp j hj).differentiableAt
  · have hc : conj z∈upperHalfPlane := by simpa [upperHalfPlane,Complex.conj_im] using h
    have H := (smallForwardReflectedF_upper_derivative hn p hp hc
      (by simpa [Complex.conj_re] using hz.1.le) (by simpa [Complex.conj_re] using hz.2.le)).conj_conj
    rw [Complex.conj_conj] at H
    have he : conj ∘ smallForwardReflectedF n hn p ∘ conj=smallForwardReflectedF n hn p := funext fun w=>by
      change conj (smallForwardReflectedF n hn p (conj w))=_
      rw [smallForwardReflectedF_conj,Complex.conj_conj]
    rw [he] at H
    exact H.differentiableAt

def smallForwardFullF (n : ℕ) (hn : 0<n) (p : StrictExponent) (z : ℂ) : ℂ :=
  if z∈smallForwardRootSet n then limUnder (𝓝[≠] z) (smallForwardReflectedF n hn p)
  else smallForwardReflectedF n hn p z

theorem smallForwardFullF_upper_eq {n : ℕ} (hn : 0<n) (p : StrictExponent) {z : ℂ} (hz : z∈upperHalfPlane) :
    smallForwardFullF n hn p z=actualComparisonF n hn p z := by
  have hR : z∉smallForwardRootSet n := by
    intro H; have HH := smallForwardRootSet_real H
    have hy : 0<z.im := hz
    linarith
  simp [smallForwardFullF,hR,smallForwardReflectedF,show 0<z.im from hz]

theorem smallForwardBoundaryF_bounds {n : ℕ} (hn : 0<n) (p : StrictExponent) (t : ℝ) :
    0≤smallForwardBoundaryF n hn p t ∧ smallForwardBoundaryF n hn p t≤2*Real.pi := by
  unfold smallForwardBoundaryF
  split
  · rename_i h
    let j : Fin (n+1) := ⟨⌊t⌋₊,h⟩
    let θ := smallForwardAngle p j t
    change 0≤actualToothAngleInverse n hn p j θ ∧ actualToothAngleInverse n hn p j θ≤2*Real.pi
    by_cases hθ : θ∈toothAngleInterval
    · have H := (actual_toothAngleInverse_right hn p j hθ).1
      exact ⟨(actual_toothNodes_bounds p j.castSucc).1.trans H.1.le,H.2.le.trans (actual_toothNodes_bounds p j.succ).2⟩
    · simp [actualToothAngleInverse,hθ,Real.pi_pos.le]
  · exact ⟨le_rfl,by positivity⟩

theorem smallForward_endpoint_exp {n : ℕ} {z : ℂ} (h : z∈smallForwardRootSet n) :
    periodicExp ((2*Real.pi:ℝ)*z)=1 := by
  rcases h with ⟨i,rfl⟩
  have H := periodicExp_int_period 0 (i.val:ℤ)
  rw [Int.cast_natCast] at H
  have he : ((2*Real.pi:ℝ):ℂ)*(i.val:ℂ)=0+((i.val:ℝ)*(2*Real.pi):ℝ) := by push_cast; ring
  rw [he,H]
  simp [periodicExp]

theorem smallForwardReflectedF_locally_bounded_root {n : ℕ} (hn : 0<n) (p : StrictExponent) (hp : (p:ℝ)<2)
    {z : ℂ} (hz : z∈smallForwardStrip n) (hR : z∈smallForwardRootSet n) :
    ∃ r>0,∃ C : ℝ, ∀ w∈Metric.ball z r, ‖smallForwardReflectedF n hn p w‖≤C := by
  let t := z.re
  have he : (t:ℂ)=z := Complex.ext rfl (by simpa using (smallForwardRootSet_real hR).symm)
  have hu : Tendsto (fun w:ℂ=>((2*Real.pi:ℝ):ℂ)*w) (𝓝[upperHalfPlane] z) (𝓝[upperHalfPlane] (2*Real.pi*t:ℝ)) := by
    rw [tendsto_nhdsWithin_iff]
    have hc : Continuous (fun w:ℂ=>((2*Real.pi:ℝ):ℂ)*w) := continuous_const.mul continuous_id
    refine ⟨?_,?_⟩
    · rw [←he]; simpa [Complex.ofReal_mul] using (hc.tendsto (t:ℂ)).mono_left (nhdsWithin_le_nhds (s:=upperHalfPlane))
    · filter_upwards [self_mem_nhdsWithin] with w hw
      change 0<(((2*Real.pi:ℝ):ℂ)*w).im
      simp [Complex.mul_im,show 0<w.im from hw,Real.pi_pos]
  have hE : periodicExp ((2*Real.pi*t:ℝ):ℂ)=1 := by rw [Complex.ofReal_mul,he]; exact smallForward_endpoint_exp hR
  have hbot := (actual_uniformMap_endpoint_im_atBot p.2 hE).comp hu
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhdsWithin_iff.mp (hbot.eventually_lt_atBot 0)
  obtain ⟨Y,K,hK⟩ := actual_toothHeight_upper_control (n:=n) p
  let D := max Y ((|K|+1)/toothSlope n p)
  let r' := min r (min (t/2) (((n+1:ℝ)-t)/2))
  have hr' : 0<r' := lt_min hr (lt_min (by linarith [hz.1]) (by linarith [hz.2]))
  have hDpos : 0≤D := le_trans (div_nonneg (by positivity) (toothSlope_pos n p).le) (le_max_right _ _)
  refine ⟨r',hr',2*Real.pi+D,?_⟩
  have hupper (w : ℂ) (hw : w∈upperHalfPlane) (hwn : w∈Metric.ball z r') : ‖actualComparisonF n hn p w‖≤2*Real.pi+D := by
    have hdist := Metric.mem_ball.mp hwn
    rw [dist_eq_norm,←he] at hdist
    have hRe := Complex.abs_re_le_norm (w-(t:ℂ))
    rw [Complex.sub_re,Complex.ofReal_re] at hRe
    have hRe' := abs_lt.mp (hRe.trans_lt hdist)
    have h0 : 0<w.re := by unfold r' at hRe'; linarith [min_le_right r (min (t/2) (((n+1:ℝ)-t)/2)),min_le_left (t/2) (((n+1:ℝ)-t)/2)]
    have h1 : w.re<(n+1:ℝ) := by unfold r' at hRe'; linarith [min_le_right r (min (t/2) (((n+1:ℝ)-t)/2)),min_le_right (t/2) (((n+1:ℝ)-t)/2)]
    let F := actualComparisonF n hn p w
    have hF := smallForward_actual_range hn p hp hw h0.le h1.le
    have hdom := smallForwardPhysical_domain p hp.le hw h0.le h1.le
    have hmap : actualToothMap n p F=smallForwardPhysical p w := (actualToothInverse_right hn p hdom).2
    have hB : F.im≤D := by
      by_contra! H
      have hY := (le_max_left _ _).trans_lt H
      have hD := (le_max_right _ _).trans_lt H
      have hb' := hb ⟨(Metric.mem_ball.mp hwn).trans_le (min_le_left _ _),hw⟩
      have hh := (abs_le.mp (hK F hY).2).1
      rw [hmap] at hh
      have H' := (div_lt_iff₀ (toothSlope_pos n p)).mp hD
      change (smallForwardPhysical p w).im<0 at hb'
      linarith [le_abs_self K]
    exact (Complex.norm_le_abs_re_add_abs_im F).trans (by rw [abs_of_pos hF.2.1,abs_of_pos (show 0<F.im from hF.1)]; linarith [hF.2.2])
  intro w hw
  rcases lt_trichotomy 0 w.im with hy|hy|hy
  · rw [smallForwardReflectedF,if_pos hy]; exact hupper w hy hw
  · rw [smallForwardReflectedF,if_neg (by linarith),if_neg (by linarith),Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (smallForwardBoundaryF_bounds hn p w.re).1]
    linarith [(smallForwardBoundaryF_bounds hn p w.re).2]
  · rw [smallForwardReflectedF,if_neg (by linarith),if_pos hy,Complex.norm_conj]
    have hc : conj w∈Metric.ball z r' := by
      rw [←he] at hw ⊢
      rw [Metric.mem_ball,dist_eq_norm,show conj w-(t:ℂ)=conj (w-(t:ℂ)) by simp,Complex.norm_conj,←dist_eq_norm]
      exact hw
    exact hupper (conj w) (by simpa [upperHalfPlane,Complex.conj_im] using hy) hc

end R552
