module
public import R552.ActualUniformAngle
public import R552.ActualToothArcTrace
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R552
open Set Filter Topology MeasureTheory
open scoped ENNReal BigOperators ComplexConjugate

def uniformBoundaryMap (p t : ℝ) : ℂ :=
    (p/2:ℝ)*(t:ℂ)+(Real.pi-Real.pi*p/2:ℝ)+Complex.I*((p:ℂ)*periodicRootLog 1 t-
      Complex.log (uniformBoundaryValue p (periodicExp t))-(p*Real.log 2:ℝ))

theorem actual_uniformMap_boundary_limit {p : ℝ} (hp : 1<p) {t : ℝ} (ht : t∈Ioo (0:ℝ) (2*Real.pi)) :
    Tendsto (uniformToothMap p) (𝓝[upperHalfPlane] (t:ℂ)) (𝓝 (uniformBoundaryMap p t)) := by
  have hseam : Tendsto (periodicRootLog 1) (𝓝[upperHalfPlane] (t:ℂ)) (𝓝 (periodicRootLog 1 t)) :=
    (periodicRootLog_continuous_at_gap norm_one (periodicExp_real_ne_one ht.1 ht.2)).continuousWithinAt
  have hH := (actual_uniformBoundaryValue_limit hp (periodicExp_real_unit t)).comp (periodicExp_tendsto_disk (t:=t))
  have hlog := (Complex.hasDerivAt_log (show uniformBoundaryValue p (periodicExp t)∈Complex.slitPlane from
    Or.inl (actual_uniformGap_boundary_re_pos hp ht))).continuousAt.tendsto.comp hH
  have H : Tendsto (fun z : ℂ => ((p/2:ℝ):ℂ)*z+(Real.pi-Real.pi*p/2:ℝ)) (𝓝[upperHalfPlane] (t:ℂ))
      (𝓝 (((p/2:ℝ):ℂ)*(t:ℂ)+(Real.pi-Real.pi*p/2:ℝ))) := ((continuous_const.mul continuous_id).add continuous_const).continuousAt.continuousWithinAt
  exact H.add ((((hseam.const_mul (p:ℂ)).sub hlog).sub_const _).const_mul Complex.I)

theorem actual_uniformBoundaryMap_re {p : ℝ} {t : ℝ} (ht : t∈Ioo (0:ℝ) (2*Real.pi)) :
    (uniformBoundaryMap p t).re=Real.pi+uniformBoundaryAngle p t := by
  unfold uniformBoundaryMap periodicRootLog uniformBoundaryAngle
  simp only [Complex.add_re,Complex.mul_re,Complex.mul_im,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.I_re,Complex.I_im,Complex.log_im,zero_mul,mul_zero,zero_add,add_zero,sub_zero,mul_one,one_mul,div_one]
  rw [complex_chord_arg_pos ht.1 ht.2]
  ring

theorem actual_uniformBoundaryMap_im {p : ℝ} (hp : 1<p) {t : ℝ} (ht : t∈Ioo (0:ℝ) (2*Real.pi)) :
    (uniformBoundaryMap p t).im=Real.log (Real.cos (uniformBoundaryAngle p t)) := by
  let w := periodicExp (t:ℂ)
  let H := uniformBoundaryValue p w
  have hHr : 0<H.re := actual_uniformGap_boundary_re_pos hp ht
  have hH : H≠0 := by intro H0; rw [H0,Complex.zero_re] at hHr; linarith
  have hW : 0<‖1-w‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm (periodicExp_real_ne_one ht.1 ht.2)))
  unfold uniformBoundaryMap periodicRootLog uniformBoundaryAngle
  simp only [Complex.add_im,Complex.mul_im,Complex.mul_re,Complex.sub_re,Complex.ofReal_re,Complex.ofReal_im,
    Complex.I_re,Complex.I_im,Complex.log_re,zero_mul,mul_zero,zero_add,add_zero,sub_zero,mul_one,one_mul,div_one]
  change p*Real.log ‖1-w‖-Real.log ‖H‖-p*Real.log 2=Real.log (Real.cos H.arg)
  rw [Complex.cos_arg hH,show H.re=uniformComplexWeight p w from actual_uniformBoundaryValue_re hp (periodicExp_real_unit t)]
  unfold uniformComplexWeight
  rw [Real.log_div (Real.rpow_pos_of_pos (div_pos hW (by norm_num)) _).ne' (norm_ne_zero_iff.mpr hH),
    Real.log_rpow (div_pos hW (by norm_num)),Real.log_div hW.ne' (by norm_num : (2:ℝ)≠0)]
  ring

theorem actual_uniform_boundary_arc {p : ℝ} (hp : 1<p) {t : ℝ} (ht : t∈Ioo (0:ℝ) (2*Real.pi)) :
    uniformBoundaryMap p t=((Real.pi+uniformBoundaryAngle p t:ℝ):ℂ)+Complex.I*(Real.log (Real.cos (uniformBoundaryAngle p t)):ℂ) := by
  apply Complex.ext
  · simp [Complex.mul_re,actual_uniformBoundaryMap_re ht]
  · simp [Complex.mul_im,actual_uniformBoundaryMap_im hp ht]

theorem actual_uniformBoundaryAngle_range {p : ℝ} (hp : 1<p) {t : ℝ} (ht : t∈Ioo (0:ℝ) (2*Real.pi)) :
    |uniformBoundaryAngle p t|<Real.pi/2 := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (actual_uniformGap_boundary_re_pos hp ht))

theorem actual_uniform_arc_surjective {p : ℝ} (hp : 1<p) {θ : ℝ} (hθ : θ∈Ioo (-Real.pi/2) (Real.pi/2)) :
    ∃ t∈Ioo (0:ℝ) (2*Real.pi),uniformBoundaryMap p t=((Real.pi+θ:ℝ):ℂ)+Complex.I*(Real.log (Real.cos θ):ℂ) := by
  have hl := actual_uniformBoundaryAngle_right hp (u:=0) (by norm_num [periodicExp])
  have hr := actual_uniformBoundaryAngle_left hp (u:=2*Real.pi) (by rw [periodicExp,Complex.ofReal_mul,Complex.ofReal_ofNat]; simpa [mul_assoc] using Complex.exp_two_pi_mul_I)
  have h1 : ∀ᶠ t in 𝓝[>] (0:ℝ), uniformBoundaryAngle p t<θ := hl.eventually_lt_const hθ.1
  have h2 : ∀ᶠ t in 𝓝[<] (2*Real.pi), θ<uniformBoundaryAngle p t := hr.eventually_const_lt hθ.2
  have hmid1 : ∀ᶠ t in 𝓝[>] (0:ℝ),t∈Ioo (0:ℝ) Real.pi := Ioo_mem_nhdsGT Real.pi_pos
  have hmid2 : ∀ᶠ t in 𝓝[<] (2*Real.pi),t∈Ioo Real.pi (2*Real.pi) := Ioo_mem_nhdsLT (by linarith [Real.pi_pos])
  obtain ⟨a,ha,ha'⟩ := (h1.and hmid1).exists
  obtain ⟨b,hb,hb'⟩ := (h2.and hmid2).exists
  have hab : a≤b := (ha'.2.trans hb'.1).le
  have hc : ContinuousOn (uniformBoundaryAngle p) (Icc a b) :=
    (actual_uniformBoundaryAngle_continuousOn hp).mono (fun t ht=>⟨ha'.1.trans_le ht.1,ht.2.trans_lt hb'.2⟩)
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc hab hc (show θ∈Icc (uniformBoundaryAngle p a) (uniformBoundaryAngle p b) from ⟨ha.le,hb.le⟩)
  have ht' : t∈Ioo (0:ℝ) (2*Real.pi) := ⟨ha'.1.trans_le ht.1,ht.2.trans_lt hb'.2⟩
  exact ⟨t,ht',by rw [actual_uniform_boundary_arc hp ht',he]⟩

end R552
