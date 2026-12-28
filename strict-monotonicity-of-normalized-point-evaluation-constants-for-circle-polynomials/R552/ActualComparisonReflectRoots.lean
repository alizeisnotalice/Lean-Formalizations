module
public import R552.ActualComparisonReflectGap
public import Mathlib.Analysis.Calculus.Deriv.Star
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R552
open Classical Set Filter Topology MeasureTheory Polynomial
open scoped ENNReal BigOperators ComplexConjugate

def actualComparisonRootSet (n : ℕ) (p : StrictExponent) : Set ℂ :=
    Set.range (fun i : Fin (n+2)=>(toothNode n p i:ℂ))

theorem actualComparisonRootSet_finite (n : ℕ) (p : StrictExponent) :
    (actualComparisonRootSet n p).Finite := Set.finite_range _

theorem actualComparisonRootSet_mem_of_root {n : ℕ} (p : StrictExponent) {t : ℝ}
    (ht : t∈Ioo (0:ℝ) (2*Real.pi)) (hR : (extremalPolynomial n p).eval (periodicExp t)=0) :
    (t:ℂ)∈actualComparisonRootSet n p := by
  have hr := (Polynomial.mem_roots (extremalPolynomial_ne_zero n p)).mpr hR
  have hab := actual_rootAngle_bounds (periodicExp_real_unit t) (periodicExp_real_ne_one ht.1 ht.2)
  have hθ : rootAngle (periodicExp t)=t := by
    by_contra hne
    exact periodicExp_real_ne_of_ne_close hne (by rw [abs_lt]; constructor <;> linarith [hab.1,hab.2,ht.1,ht.2])
      (actual_rootAngle_exp (periodicExp_real_unit t))
  have hmem : t∈toothNodes n p := by
    unfold toothNodes toothRootAngles
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨periodicExp t,by simpa using hr,hθ⟩))
  obtain ⟨i,hi⟩ : t∈Set.range (toothNode n p) := (actual_toothNodes_range n p).symm ▸ hmem
  exact ⟨i,by change (toothNode n p i:ℂ)=(t:ℂ); rw [hi]⟩

theorem actualComparisonReflectedL_diff_off_roots {n : ℕ} (hn : 0<n) (p : StrictExponent) (hp : 2≤(p:ℝ))
    {z : ℂ} (h0 : 0<z.re) (h1 : z.re<2*Real.pi) (hR : z∉actualComparisonRootSet n p) :
    DifferentiableAt ℂ (actualComparisonReflectedL n p) z := by
  rcases lt_trichotomy 0 z.im with h|h|h
  · exact (actualComparisonReflectedL_upper_derivative hn p hp h h0.le h1.le).differentiableAt
  · have he : (z.re:ℂ)=z := Complex.ext rfl (by simpa using h)
    have ht : toothGap n p z.re := ⟨h0,h1,fun hr=>hR (he ▸ actualComparisonRootSet_mem_of_root p ⟨h0,h1⟩ hr)⟩
    rw [←he]
    exact (actualComparisonReflectedL_gap_derivative hn p hp ht).differentiableAt
  · have hz : conj z∈upperHalfPlane := by simpa [upperHalfPlane,Complex.conj_im] using h
    have H := (actualComparisonReflectedL_upper_derivative hn p hp hz
      (by simpa [Complex.conj_re] using h0.le) (by simpa [Complex.conj_re] using h1.le)).conj_conj
    rw [Complex.conj_conj] at H
    have he : conj ∘ actualComparisonReflectedL n p ∘ conj=actualComparisonReflectedL n p := funext fun w=>by
      change conj (actualComparisonReflectedL n p (conj w))=_
      rw [actualComparisonReflectedL_conj,Complex.conj_conj]
    rw [he] at H
    exact H.differentiableAt

def actualComparisonFullL (n : ℕ) (p : StrictExponent) (z : ℂ) : ℂ :=
    if z∈actualComparisonRootSet n p then limUnder (𝓝[≠] z) (actualComparisonReflectedL n p)
    else actualComparisonReflectedL n p z

theorem actualComparisonReflectedL_upper_eq {n : ℕ} (p : StrictExponent) {z : ℂ} (hz : z∈upperHalfPlane) :
    actualComparisonFullL n p z=actualComparisonL n p z := by
  have hR : z∉actualComparisonRootSet n p := by
    rintro ⟨i,rfl⟩
    have H : 0<(toothNode n p i:ℂ).im := hz
    simp at H
  simp [actualComparisonFullL,hR,actualComparisonReflectedL,show 0<z.im from hz]

theorem actualComparisonReflectedL_locally_bounded_root {n : ℕ} (hn : 0<n) (p : StrictExponent) (hp : 2≤(p:ℝ))
    {t : ℝ} (ht : t∈Ioo (0:ℝ) (2*Real.pi)) (hR : (extremalPolynomial n p).eval (periodicExp t)=0) :
    ∃ r>0, ∃ C : ℝ, ∀ z∈Metric.ball (t:ℂ) r, ‖actualComparisonReflectedL n p z‖≤C := by
  have hbot := actualToothMap_endpoint_im_atBot hn p (t:=t)
    (Or.inr ((Polynomial.mem_roots (extremalPolynomial_ne_zero n p)).mpr hR))
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhdsWithin_iff.mp (hbot.eventually_lt_atBot 0)
  obtain ⟨Y,K,hK⟩ := actual_uniformHeight_upper_control p.2
  let D := max Y ((|K|+1)/uniformSlope (p:ℝ))
  let r' := min r (min (t/2) ((2*Real.pi-t)/2))
  have hr' : 0<r' := lt_min hr (lt_min (by linarith [ht.1]) (by linarith [ht.2]))
  refine ⟨r',hr',(n+1:ℝ)+D+1,?_⟩
  intro z hz
  have hdist := Metric.mem_ball.mp hz
  rw [dist_eq_norm] at hdist
  have hRe := Complex.abs_re_le_norm (z-(t:ℂ))
  rw [Complex.sub_re,Complex.ofReal_re] at hRe
  have hRe' := (abs_lt.mp (hRe.trans_lt hdist))
  have h0 : 0<z.re := by unfold r' at hRe'; linarith [min_le_right r (min (t/2) ((2*Real.pi-t)/2)),min_le_left (t/2) ((2*Real.pi-t)/2)]
  have h1 : z.re<2*Real.pi := by unfold r' at hRe'; linarith [min_le_right r (min (t/2) ((2*Real.pi-t)/2)),min_le_right (t/2) ((2*Real.pi-t)/2)]
  have hDpos : 0≤D := le_trans (div_nonneg (by positivity) (uniformSlope_pos p.2).le) (le_max_right _ _)
  have hupper (v : ℂ) (hv : v∈upperHalfPlane) (hv0 : 0<v.re) (hv1 : v.re<2*Real.pi)
      (hvn : v∈Metric.ball (t:ℂ) r') : ‖actualComparisonL n p v‖≤(n+1:ℝ)+D := by
    have hdom := actualComparisonL_domain hn p hp hv hv0.le hv1.le
    let U := uniformToothInverse (p:ℝ) p.2 (actualToothMap n p v)
    have hU := uniformToothInverse_right p.2 hdom
    have hUbound : U.im≤D := by
      by_contra! h
      have hY := (le_max_left _ _).trans_lt h
      have hD := (le_max_right _ _).trans_lt h
      have hb' := hb ⟨(Metric.mem_ball.mp hvn).trans_le (min_le_left _ _),hv⟩
      have he := (abs_le.mp (hK U hY).2).1
      rw [hU.2] at he
      have hh := (div_lt_iff₀ (uniformSlope_pos p.2)).mp hD
      change (actualToothMap n p v).im<0 at hb'
      linarith [le_abs_self K]
    have hL := actualComparisonL_range hn p hp hv hv0 hv1
    have hLim := actualComparisonL_upper p hdom
    have hi : (actualComparisonL n p v).im≤D := by
      unfold actualComparisonL
      rw [Complex.div_ofReal_im]
      apply (div_le_iff₀ (by positivity : 0<2*Real.pi)).mpr
      have H : 1≤2*Real.pi := by linarith [Real.pi_gt_three]
      nlinarith [mul_nonneg hDpos (sub_nonneg.mpr H)]
    exact (Complex.norm_le_abs_re_add_abs_im _).trans (by rw [abs_of_pos hL.1,abs_of_pos (show 0<(actualComparisonL n p v).im from hLim)]; linarith)
  rcases lt_trichotomy 0 z.im with hi|hi|hi
  · rw [actualComparisonReflectedL,if_pos hi]
    exact (hupper z hi h0 h1 hz).trans (by linarith)
  · rw [actualComparisonReflectedL,if_neg (by linarith),if_neg (by linarith)]
    rw [Complex.norm_real,Real.norm_eq_abs]
    have hrb : (rootsBefore n p z.re:ℝ)≤n := by exact_mod_cast actual_rootsBefore_le p z.re
    have hθ : 0≤uniformAngleInverse (p:ℝ) p.2 (toothBoundaryAngle n p z.re) ∧
      uniformAngleInverse (p:ℝ) p.2 (toothBoundaryAngle n p z.re)≤2*Real.pi := by
      unfold uniformAngleInverse
      split
      · rename_i h
        have hh := (actual_uniformAngleInverse_right p.2 h).1
        unfold uniformAngleInverse at hh
        rw [dif_pos h] at hh
        exact ⟨hh.1.le,hh.2.le⟩
      · exact ⟨le_rfl,by positivity⟩
    unfold actualComparisonBoundaryL
    rw [abs_of_nonneg (add_nonneg (Nat.cast_nonneg _) (div_nonneg hθ.1 (by positivity)))]
    have H : uniformAngleInverse (p:ℝ) p.2 (toothBoundaryAngle n p z.re)/(2*Real.pi)≤1 := (div_le_iff₀ (by positivity)).mpr (by simpa using hθ.2)
    linarith
  · rw [actualComparisonReflectedL,if_neg (by linarith),if_pos hi,Complex.norm_conj]
    have hc : conj z∈Metric.ball (t:ℂ) r' := by
      rw [Metric.mem_ball,dist_eq_norm,show conj z-(t:ℂ)=conj (z-(t:ℂ)) by simp,Complex.norm_conj]
      exact hdist
    exact (hupper (conj z) (by simpa [upperHalfPlane,Complex.conj_im] using hi)
      (by simpa [Complex.conj_re] using h0) (by simpa [Complex.conj_re] using h1) hc).trans (by linarith)

end R552
