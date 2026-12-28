module
public import R552.ActualAnalyticMinimum
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R552
open Set Filter Topology MeasureTheory Polynomial Bornology
open scoped ENNReal BigOperators ComplexConjugate

def verticalStrip (a b : ℝ) : Set ℂ := {z | a<z.re ∧ z.re<b}

def stripBarrier (a b : ℝ) (z : ℂ) : ℂ :=
    Complex.cos (((Real.pi/(2*(b-a)):ℝ):ℂ)*(z-((a+b)/2:ℝ)))

theorem stripBarrier_re {a b : ℝ} (hab : a<b) {z : ℂ} (hz : z.re∈Icc a b) :
    Real.cos (Real.pi/4)*Real.cosh (Real.pi/(2*(b-a))*z.im)≤(stripBarrier a b z).re := by
  let γ := Real.pi/(2*(b-a))
  have hγ : 0<γ := by dsimp [γ]; positivity
  have hre : |γ*(z.re-(a+b)/2)|≤Real.pi/4 := by
    rw [abs_mul,abs_of_pos hγ]
    have h : |z.re-(a+b)/2|≤(b-a)/2 := abs_le.mpr ⟨by linarith [hz.1],by linarith [hz.2]⟩
    calc
      _≤γ*((b-a)/2) := mul_le_mul_of_nonneg_left h hγ.le
      _ = _ := by unfold γ; field_simp [sub_ne_zero.mpr hab.ne']; ring
  have hcos : Real.cos (Real.pi/4)≤Real.cos (γ*(z.re-(a+b)/2)) := by
    rw [←Real.cos_abs (γ*(z.re-(a+b)/2))]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos]) hre
  unfold stripBarrier
  rw [Complex.cos_eq]
  simp only [Complex.sub_re,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im,Complex.mul_re,Complex.mul_im,
    Complex.add_re,Complex.sub_re,Complex.I_re,zero_mul,mul_zero,sub_zero,zero_add,add_zero,
    ←Complex.ofReal_cos,←Complex.ofReal_cosh,←Complex.ofReal_sin,←Complex.ofReal_sinh,Complex.I_im,←Complex.ofReal_mul,Complex.ofReal_im,Complex.ofReal_re]
  exact mul_le_mul_of_nonneg_right hcos (Real.cosh_pos _).le

theorem stripBarrier_pos {a b : ℝ} (hab : a<b) {z : ℂ} (hz : z.re∈Icc a b) : 0<(stripBarrier a b z).re := by
  have hc := Real.cos_pos_of_mem_Ioo (x:=Real.pi/4) (by constructor <;> linarith [Real.pi_pos])
  exact (mul_pos hc (Real.cosh_pos _)).trans_le (stripBarrier_re hab hz)

theorem stripBarrier_horiz_grows {a b : ℝ} (hab : a<b) (L : ℝ) :
    ∃ Y : ℝ, ∀ z : ℂ, z.re∈Icc a b → Y≤|z.im| → L≤(stripBarrier a b z).re := by
  let γ := Real.pi/(2*(b-a))
  let c := Real.cos (Real.pi/4)
  have hγ : 0<γ := by dsimp [γ]; positivity
  have hc : 0<c := Real.cos_pos_of_mem_Ioo (x:=Real.pi/4) (by constructor <;> linarith [Real.pi_pos])
  let Y := Real.log (2*(|L|+1)/c)/γ
  refine ⟨Y,?_⟩
  intro z hz hy
  have hlog : Real.log (2*(|L|+1)/c)≤γ*|z.im| := by
    have := (div_le_iff₀ hγ).mp hy
    simpa [mul_comm] using this
  have hP : 0<2*(|L|+1)/c := by positivity
  have H := Real.exp_le_exp.mpr hlog
  rw [Real.exp_log hP] at H
  have hC : Real.exp (γ*|z.im|)/2≤Real.cosh (γ*z.im) := by
    rw [←Real.cosh_abs (γ*z.im),abs_mul,abs_of_pos hγ,Real.cosh_eq]
    linarith [Real.exp_pos (-(γ*|z.im|))]
  have hE : L≤c*Real.cosh (γ*z.im) := by
    have H' := (div_le_iff₀ hc).mp H
    nlinarith [mul_le_mul_of_nonneg_left hC hc.le,le_abs_self L]
  exact hE.trans (stripBarrier_re hab hz)

theorem stripBarrier_analytic (a b : ℝ) : AnalyticOnNhd ℂ (stripBarrier a b) Set.univ := by
  intro z _
  exact Complex.analyticAt_cos.comp (analyticAt_const.mul (analyticAt_id.sub analyticAt_const))

theorem real_analytic_strip_minimum_liminf {a b : ℝ} (hab : a<b) {U : Set ℂ}
    (ho : IsOpen U) (hU : U⊆verticalStrip a b) {F : ℂ→ℂ} (hF : AnalyticOnNhd ℂ F U)
    {L : ℝ} (hL : ∀ z∈U,-L≤(F z).re)
    (hbd : ∀ v∈closure U,v∉U → ∀ ε>0,∀ᶠ w in 𝓝[U] v,-ε≤(F w).re)
    {z : ℂ} (hz : z∈U) : 0≤(F z).re := by
  by_contra! hneg
  let ε := -(F z).re/(2*(|(stripBarrier a b z).re|+1))
  have hε : 0<ε := div_pos (neg_pos.mpr hneg) (by positivity)
  obtain ⟨Y,hY⟩ := stripBarrier_horiz_grows hab (L/ε)
  let D := max 1 (max Y |z.im|)+1
  let V := U∩{w : ℂ | |w.im|<D}
  have hV : V⊆U := inter_subset_left
  have hVo : IsOpen V := ho.inter (isOpen_lt Complex.continuous_im.abs continuous_const)
  have hzV : z∈V := ⟨hz,by change |z.im|<D; dsimp [D]; linarith [(le_max_right Y |z.im|).trans (le_max_right (1:ℝ) (max Y |z.im|))]⟩
  have hVstrip (w : ℂ) (hw : w∈closure V) : w.re∈Icc a b :=
    (isClosed_Icc.preimage Complex.continuous_re).closure_subset_iff.mpr
      (fun v hv => ⟨(hU (hV hv)).1.le,(hU (hV hv)).2.le⟩) hw
  have hVD (w : ℂ) (hw : w∈closure V) : |w.im|≤D :=
    (isClosed_le Complex.continuous_im.abs continuous_const).closure_subset_iff.mpr
      (show V⊆{w : ℂ | |w.im|≤D} from fun v hv => (show |v.im|<D from hv.2).le) hw
  have hb : IsBounded V := by
    rw [Metric.isBounded_iff_subset_closedBall (0:ℂ)]
    refine ⟨|a|+|b|+D,?_⟩
    intro w hw
    have H := hVstrip w (subset_closure hw)
    have hi := hVD w (subset_closure hw)
    have hre : |w.re|≤|a|+|b| := abs_le.mpr ⟨by linarith [H.1,neg_le_abs a,abs_nonneg b],
      by linarith [H.2,le_abs_self b,abs_nonneg a]⟩
    exact mem_closedBall_zero_iff.mpr ((Complex.norm_le_abs_re_add_abs_im w).trans (by linarith))
  let G (w : ℂ) := F w+(ε:ℂ)*stripBarrier a b w
  have hG : AnalyticOnNhd ℂ G V := fun w hw =>
    (hF w (hV hw)).add (analyticAt_const.mul ((stripBarrier_analytic a b) w (mem_univ w)))
  have hGb : ∀ v∈closure V,v∉V → ∀ δ>0,∀ᶠ w in 𝓝[V] v,-δ≤(G w).re := by
    intro v hv hvV δ hδ
    by_cases hvU : v∈U
    · have heq : |v.im|=D := le_antisymm (hVD v hv) (le_of_not_gt (fun h => hvV ⟨hvU,h⟩))
      have hB := hY v (hVstrip v hv) (by rw [heq]; dsimp [D]; linarith [(le_max_left Y |z.im|).trans (le_max_right (1:ℝ) (max Y |z.im|))])
      have hGpos : 0≤(G v).re := by
        unfold G
        simp only [Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
        have H := (div_le_iff₀ hε).mp hB
        nlinarith [hL v hvU]
      have hGc : ContinuousAt G v := ((hF v hvU).continuousAt.add
        (continuousAt_const.mul ((stripBarrier_analytic a b v (mem_univ _)).continuousAt)))
      have hlt : -δ<(G v).re := by linarith
      have hEv : ∀ᶠ w in 𝓝 v,-δ<(G w).re :=
        (Complex.continuous_re.continuousAt.comp hGc).tendsto.eventually_const_lt hlt
      exact (hEv.filter_mono nhdsWithin_le_nhds).mono (fun w hw => hw.le)
    · have h1 := hbd v (closure_mono hV hv) hvU δ hδ
      filter_upwards [h1.filter_mono (nhdsWithin_mono _ hV),self_mem_nhdsWithin] with w hw hwV
      have hB := stripBarrier_pos hab (hVstrip w (subset_closure hwV))
      unfold G
      simp only [Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
      nlinarith
  have H := real_analytic_minimum_liminf hVo hb hG hGb hzV
  unfold G at H
  simp only [Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at H
  have hR : ε*(stripBarrier a b z).re≤ -(F z).re/2 := by
    unfold ε
    have h : 0 < |(stripBarrier a b z).re|+1 := by positivity
    field_simp [h.ne'] 
    nlinarith [le_abs_self (stripBarrier a b z).re]
  linarith
end R552
