module
public import R552.ActualUniformGrowth
public import R552.ActualToothMapProper
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R552
open Set Filter Topology MeasureTheory
open scoped ENNReal BigOperators ComplexConjugate

def uniformToothDomain (p : ℝ) : Set ℂ := {z | ∀ k : ℤ, z∉closedTooth (Real.pi+(k:ℝ)*uniformPeriod p)}

theorem actual_uniformMap_analytic {p : ℝ} (hp : 1<p) :
    AnalyticOnNhd ℂ (uniformToothMap p) upperHalfPlane := by
  apply DifferentiableOn.analyticOnNhd _ actual_upperHalfPlane_open
  intro z hz
  exact (uniformToothMap_derivative hp hz).differentiableAt.differentiableWithinAt

theorem actual_uniformMap_open_image {p : ℝ} (hp : 1<p)
    {U : Set ℂ} (hU : U⊆upperHalfPlane) (ho : IsOpen U) :
    IsOpen (uniformToothMap p '' U) := by
  rcases (actual_uniformMap_analytic hp).is_constant_or_isOpen actual_upperHalfPlane_convex.isPreconnected with h|h
  · obtain ⟨w,hw⟩ := h
    have h1 : Complex.I∈upperHalfPlane := by simp [upperHalfPlane]
    have h2 : 2*Complex.I∈upperHalfPlane := by norm_num [upperHalfPlane,Complex.mul_im]
    have he := uniformToothMap_injOn hp h1 h2 ((hw _ h1).trans (hw _ h2).symm)
    have H := congrArg Complex.im he
    norm_num [Complex.mul_im] at H
  · exact h U hU ho

theorem actual_uniformMap_int_period (p : ℝ) (z : ℂ) (k : ℤ) :
    uniformToothMap p (z+((k:ℝ)*(2*Real.pi):ℝ))=
      uniformToothMap p z+((k:ℝ)*uniformPeriod p:ℝ) := by
  unfold uniformToothMap periodicRootLog uniformPeriod
  rw [periodicExp_int_period]
  push_cast
  ring

theorem actual_uniformMap_boundary_not_image {p : ℝ} (hp : 1<p)
    {t : ℝ} (ht : t∈Ioo (0:ℝ) (2*Real.pi)) :
    uniformBoundaryMap p t∉uniformToothMap p '' upperHalfPlane := by
  rintro ⟨z,hz,he⟩
  let U := upperHalfPlane∩{w : ℂ | z.im/2<w.im}
  have hz0 : 0<z.im := hz
  have hU : U⊆upperHalfPlane := inter_subset_left
  have ho : IsOpen U := actual_upperHalfPlane_open.inter (isOpen_lt continuous_const Complex.continuous_im)
  have hzU : z∈U := ⟨hz,by change z.im/2<z.im; linarith⟩
  have hN : uniformToothMap p '' U∈𝓝 (uniformBoundaryMap p t) :=
    (actual_uniformMap_open_image hp hU ho).mem_nhds ⟨z,hzU,he⟩
  have h1 := (actual_uniformMap_boundary_limit hp ht).eventually_mem hN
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
  have h := uniformToothMap_injOn hp (hU hu) hv'' huv
  have hh : z.im/2<u.im := hu.2
  rw [h] at hh
  exact (not_lt_of_ge hh.le) hv'

theorem actual_uniformMap_avoids_all_arcs {p : ℝ} (hp : 1<p) (k : ℤ) : Disjoint (uniformToothMap p '' upperHalfPlane) (toothArc (Real.pi+(k:ℝ)*uniformPeriod p)) := by
  rw [Set.disjoint_left]
  intro w hw hArc
  rcases hw with ⟨z,hz,rfl⟩
  let T := (k:ℝ)*uniformPeriod p
  let θ := (uniformToothMap p z).re-(Real.pi+T)
  have hθ : θ∈Ioo (-Real.pi/2) (Real.pi/2) := by
    have h : |θ|<Real.pi/2 := hArc.1
    change -Real.pi/2<θ ∧ θ<Real.pi/2
    constructor <;> linarith [(abs_lt.mp h).1,(abs_lt.mp h).2]
  obtain ⟨t,ht,he⟩ := actual_uniform_arc_surjective hp hθ
  have hZ : z-((k:ℝ)*(2*Real.pi):ℝ)∈upperHalfPlane := by
    change 0<(z-((k:ℝ)*(2*Real.pi):ℝ)).im
    change 0<z.im at hz
    simpa [Complex.sub_im] using hz
  have hper := actual_uniformMap_int_period p (z-((k:ℝ)*(2*Real.pi):ℝ)) k
  rw [sub_add_cancel] at hper
  have H : uniformToothMap p (z-((k:ℝ)*(2*Real.pi):ℝ))=uniformBoundaryMap p t := by
    apply Complex.ext
    · have hr := congrArg Complex.re hper
      rw [he]
      simp only [Complex.add_re,Complex.ofReal_re,Complex.mul_re,Complex.I_re,Complex.I_im,Complex.ofReal_im,zero_mul,mul_zero,sub_zero,add_zero] at hr ⊢
      unfold θ T at *
      linarith
    · have hi := congrArg Complex.im hper
      rw [he]
      simp only [Complex.add_im,Complex.ofReal_im,Complex.mul_im,Complex.I_re,Complex.I_im,Complex.ofReal_re,zero_mul,one_mul,zero_add,add_zero] at hi ⊢
      exact hi.symm.trans hArc.2
  exact actual_uniformMap_boundary_not_image hp ht ⟨_,hZ,H⟩
theorem actual_uniformDomain_above {p : ℝ} (hp : 1<p) {z : ℂ} (hz : 0<z.im) :
    z∈uniformToothDomain p := by
  intro k h
  exact (not_le_of_gt hz) (actual_tooth_not_above h)

theorem actual_uniformDomain_upward {p : ℝ} (hp : 1<p) {z w : ℂ} (hz : z∈uniformToothDomain p)
    (hre : w.re=z.re) (him : z.im≤w.im) : w∈uniformToothDomain p := by
  intro k hw
  exact hz k ⟨by simpa [hre] using hw.1,him.trans (by simpa [hre] using hw.2)⟩

theorem actual_uniformMap_image_preconnected {p : ℝ} (hp : 1<p) :
    IsPreconnected (uniformToothMap p '' upperHalfPlane) :=
  actual_upperHalfPlane_convex.isPreconnected.image _ (fun z hz => (uniformToothMap_derivative hp hz).continuousAt.continuousWithinAt)

theorem actual_uniformMap_image_has_high_point {p : ℝ} (hp : 1<p) :
    ∃ w∈uniformToothMap p '' upperHalfPlane,0<w.im := by
  obtain ⟨Y,K,h⟩ := actual_uniformHeight_upper_control hp
  let y := max Y (|K|/uniformSlope p)+1
  have hY : Y<y := by have H := le_max_left Y (|K|/uniformSlope p); dsimp [y]; linarith
  let z := (y:ℂ)*Complex.I
  have hz : z.im=y := by simp [z,Complex.mul_im]
  obtain ⟨hpos,hbound⟩ := h z (hz.symm ▸ hY)
  refine ⟨uniformToothMap p z,⟨z,hpos,rfl⟩,?_⟩
  have h' : |K|/uniformSlope p<z.im := by
    rw [hz]; have H := le_max_right Y (|K|/uniformSlope p); dsimp [y]; linarith
  have h'' := (div_lt_iff₀ (uniformSlope_pos hp)).mp h'
  have hb := (abs_le.mp hbound).1
  nlinarith [le_abs_self K]

theorem actual_uniformMap_image_subset_domain {p : ℝ} (hp : 1<p) :
    uniformToothMap p '' upperHalfPlane⊆uniformToothDomain p := by
  intro z hz k
  let c := Real.pi+(k:ℝ)*uniformPeriod p
  have hdis : Disjoint (closedTooth c)ᶜ (toothBelow c) := by
    rw [Set.disjoint_left]
    intro w hw ht
    exact hw ⟨ht.1,ht.2.le⟩
  have hsubset : uniformToothMap p '' upperHalfPlane⊆(closedTooth c)ᶜ ∪ toothBelow c := by
    intro w hw
    by_cases H : w∈closedTooth c
    · right
      refine ⟨H.1,lt_of_le_of_ne H.2 ?_⟩
      intro he
      exact Set.disjoint_left.mp (actual_uniformMap_avoids_all_arcs hp k) hw ⟨H.1,he⟩
    · exact Or.inl H
  obtain ⟨w,hw,hwpos⟩ := actual_uniformMap_image_has_high_point hp
  exact (actual_uniformMap_image_preconnected hp).subset_left_of_subset_union
    (actual_closedTooth_closed c).isOpen_compl (actual_toothBelow_open c) hdis hsubset
    ⟨w,hw,fun h => (not_le_of_gt hwpos) (actual_tooth_not_above h)⟩ hz
theorem actual_uniformDomain_join_vertical {p : ℝ} (hp : 1<p) {z w : ℂ}
    (hz : z∈uniformToothDomain p) (hre : w.re=z.re) (him : z.im≤w.im) :
    JoinedIn (uniformToothDomain p) z w := by
  apply JoinedIn.of_segment_subset
  rintro v ⟨a,b,ha,hb,hab,rfl⟩
  apply actual_uniformDomain_upward hp hz
  · simp [Complex.add_re,Complex.real_smul,Complex.mul_re,hre]
    linear_combination z.re*hab
  · simp only [Complex.add_im,Complex.real_smul,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero]
    nlinarith [mul_nonneg hb (sub_nonneg.mpr him), congrArg (fun t : ℝ => t*z.im) hab]

theorem actual_uniformDomain_join_above {p : ℝ} (hp : 1<p) {z w : ℂ}
    (hz : 0<z.im) (hw : 0<w.im) :
    JoinedIn (uniformToothDomain p) z w := by
  apply JoinedIn.of_segment_subset
  exact (actual_upperHalfPlane_convex.segment_subset hz hw).trans (fun v hv => actual_uniformDomain_above hp hv)

theorem actual_uniformDomain_pathConnected {p : ℝ} (hp : 1<p) : IsPathConnected (uniformToothDomain p) := by
  rw [isPathConnected_iff]
  refine ⟨⟨Complex.I,actual_uniformDomain_above hp (by norm_num)⟩,?_⟩
  intro z hz w hw
  let Y := max 1 (max z.im w.im)
  let z' : ℂ := ⟨z.re,Y⟩
  let w' : ℂ := ⟨w.re,Y⟩
  have hzY : z.im≤Y := (le_max_left _ _).trans (le_max_right _ _)
  have hwY : w.im≤Y := (le_max_right _ _).trans (le_max_right _ _)
  have hY : 0<Y := zero_lt_one.trans_le (le_max_left _ _)
  exact (actual_uniformDomain_join_vertical hp hz (w:=z') rfl hzY).trans
    ((actual_uniformDomain_join_above hp (z:=z') (w:=w') hY hY).trans
      (actual_uniformDomain_join_vertical hp hw (w:=w') rfl hwY).symm)
theorem actual_uniformMap_boundary_output_in_tooth {p : ℝ} (hp : 1<p) {t : ℝ}
    (ht : t∈Ioo (0:ℝ) (2*Real.pi)) (k : ℤ) :
    uniformBoundaryMap p t+((k:ℝ)*uniformPeriod p:ℝ)∈closedTooth (Real.pi+(k:ℝ)*uniformPeriod p) := by
  rw [actual_uniform_boundary_arc hp ht]
  let θ := uniformBoundaryAngle p t
  have he : ((((Real.pi+θ:ℝ):ℂ)+Complex.I*(Real.log (Real.cos θ):ℂ)+((k:ℝ)*uniformPeriod p:ℝ)).re-
      (Real.pi+(k:ℝ)*uniformPeriod p))=θ := by simp [Complex.add_re,Complex.mul_re]
  change |(((Real.pi+θ:ℝ):ℂ)+Complex.I*(Real.log (Real.cos θ):ℂ)+((k:ℝ)*uniformPeriod p:ℝ)).re-
      (Real.pi+(k:ℝ)*uniformPeriod p)|<Real.pi/2 ∧ _
  rw [he]
  refine ⟨actual_uniformBoundaryAngle_range hp ht,?_⟩
  change (((Real.pi+θ:ℝ):ℂ)+Complex.I*(Real.log (Real.cos θ):ℂ)+((k:ℝ)*uniformPeriod p:ℝ)).im≤Real.log (Real.cos θ)
  simp [Complex.add_im,Complex.mul_im]

theorem actual_uniformMap_no_finite_boundary_limit {p : ℝ} (hp : 1<p)
    {x : ℕ→ℂ} {z w : ℂ} (hx : ∀ i,x i∈upperHalfPlane)
    (hz : z.im=0) (hl : Tendsto x atTop (𝓝 z))
    (hW : Tendsto (fun i => uniformToothMap p (x i)) atTop (𝓝 w))
    (hw : w∈uniformToothDomain p) : False := by
  have hP : 0<2*Real.pi := by positivity
  let t := toIcoMod hP 0 z.re
  let k := toIcoDiv hP 0 z.re
  have ht : t∈Ico 0 (2*Real.pi) := by simpa [t] using toIcoMod_mem_Ico hP 0 z.re
  have he : t+(k:ℝ)*(2*Real.pi)=z.re := by
    simpa [t,k,zsmul_eq_mul] using toIcoMod_add_toIcoDiv_zsmul hP 0 z.re
  let X (i : ℕ) := x i-((k:ℝ)*(2*Real.pi):ℝ)
  have hX (i : ℕ) : X i∈upperHalfPlane := by
    change 0<(x i-((k:ℝ)*(2*Real.pi):ℝ)).im
    have hi : 0<(x i).im := hx i
    simpa [Complex.sub_im] using hi
  have hXL : Tendsto X atTop (𝓝 (t:ℂ)) := by
    have H := hl.sub_const (((k:ℝ)*(2*Real.pi):ℝ):ℂ)
    have hZ : z-(((k:ℝ)*(2*Real.pi):ℝ):ℂ)=(t:ℂ) := by
      apply Complex.ext
      · simp [Complex.sub_re]; linarith
      · simp [Complex.sub_im,hz]
    rw [hZ] at H; exact H
  have hXL' : Tendsto X atTop (𝓝[upperHalfPlane] (t:ℂ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hXL,Eventually.of_forall hX⟩
  have hWL : Tendsto (fun i => uniformToothMap p (X i)) atTop (𝓝 (w-((k:ℝ)*uniformPeriod p:ℝ))) := by
    apply (hW.sub_const (((k:ℝ)*uniformPeriod p:ℝ):ℂ)).congr'
    filter_upwards with i
    have H := actual_uniformMap_int_period p (X i) k
    dsimp [X] at H
    rw [sub_add_cancel] at H
    exact sub_eq_of_eq_add H
  by_cases hroot : periodicExp (t:ℂ)=1
  · have hbot := (actual_uniformMap_endpoint_im_atBot hp hroot).comp hXL'
    exact (not_tendsto_nhds_of_tendsto_atBot hbot _) (Complex.continuous_im.continuousAt.tendsto.comp hWL)
  · have ht0 : 0<t := by
      by_contra! h
      have hz : t=0 := le_antisymm h ht.1
      exact hroot (by rw [hz]; simp [periodicExp])
    have hgap : t∈Ioo (0:ℝ) (2*Real.pi) := ⟨ht0,ht.2⟩
    have hLim := (actual_uniformMap_boundary_limit hp hgap).comp hXL'
    have H := tendsto_nhds_unique hWL hLim
    have hW' : w=uniformBoundaryMap p t+((k:ℝ)*uniformPeriod p:ℝ) := eq_add_of_sub_eq H
    have hj := actual_uniformMap_boundary_output_in_tooth hp hgap k
    exact hw k (hW'.symm ▸ hj)
theorem actual_uniformMap_bounded_preimages {p : ℝ} (hp : 1<p) (L : ℝ) :
    ∃ K : ℝ, ∀ z∈upperHalfPlane, ‖uniformToothMap p z‖≤L → ‖z‖≤K := by
  let b := uniformSlope p
  have hb : 0<b := uniformSlope_pos hp
  let D := |uniformOffset p|+p*Real.pi+Real.pi
  obtain ⟨Y,K,hK⟩ := actual_uniformHeight_upper_control hp
  refine ⟨(L+D)/b+max Y ((L+K)/b),?_⟩
  intro z hz hf
  have hy : 0<z.im := hz
  have hr : |z.re|≤(L+D)/b := by
    have H := actual_uniformMap_real_drift hp z
    have H' : |b*z.re|≤L+D := by
      calc
        _=|(uniformToothMap p z).re-((uniformToothMap p z).re-b*z.re)| := by ring_nf
        _≤|(uniformToothMap p z).re|+|(uniformToothMap p z).re-b*z.re| := abs_sub _ _
        _≤_ := add_le_add ((Complex.abs_re_le_norm _).trans hf) H
    rw [abs_mul,abs_of_pos hb] at H'
    exact (le_div_iff₀ hb).mpr (by simpa [mul_comm] using H')
  have hi : z.im≤max Y ((L+K)/b) := by
    by_cases h : z.im≤Y
    · exact h.trans (le_max_left _ _)
    · have H := (hK z (lt_of_not_ge h)).2
      have hi' : z.im≤(L+K)/b := by
        apply (le_div_iff₀ hb).mpr
        have hp := Complex.im_le_norm (uniformToothMap p z)
        have H' := (abs_le.mp H).1
        linarith
      exact hi'.trans (le_max_right _ _)
  exact (Complex.norm_le_abs_re_add_abs_im z).trans (by rw [abs_of_pos hy]; exact add_le_add hr hi)

theorem actual_uniformMap_image_rel_closed {p : ℝ} (hp : 1<p) :
    closure (uniformToothMap p '' upperHalfPlane)∩uniformToothDomain p⊆uniformToothMap p '' upperHalfPlane := by
  intro w hw
  obtain ⟨y,hy,hl⟩ := mem_closure_iff_seq_limit.mp hw.1
  choose x hx he using hy
  have hW : Tendsto (fun i => uniformToothMap p (x i)) atTop (𝓝 w) := by
    simpa only [he] using hl
  have hW' : ∀ᶠ i in atTop, ‖uniformToothMap p (x i)‖≤‖w‖+1 := by
    have H := (hW.norm.eventually_lt_const (show ‖w‖<‖w‖+1 by linarith))
    exact H.mono (fun i hi => hi.le)
  obtain ⟨K,hK⟩ := actual_uniformMap_bounded_preimages hp (‖w‖+1)
  have hbound : ∀ᶠ i in atTop,x i∈Metric.closedBall 0 K :=
    hW'.mono fun i hi => mem_closedBall_zero_iff.mpr (hK (x i) (hx i) hi)
  obtain ⟨z,hz,φ,hφ,hlim⟩ := (isCompact_closedBall (0:ℂ) K).tendsto_subseq' hbound.frequently
  have hWφ : Tendsto (fun i => uniformToothMap p (x (φ i))) atTop (𝓝 w) :=
    hW.comp hφ.tendsto_atTop
  have hpos : 0≤z.im := ge_of_tendsto ((Complex.continuous_im.tendsto z).comp hlim)
    (Eventually.of_forall (fun i => (show 0<(x (φ i)).im from hx _).le))
  rcases hpos.eq_or_lt with h|h
  · exact False.elim (actual_uniformMap_no_finite_boundary_limit hp (x:=fun i=>x (φ i))
      (fun i => hx _) h.symm hlim hWφ hw.2)
  · refine ⟨z,h,?_⟩
    exact tendsto_nhds_unique ((uniformToothMap_derivative hp h).continuousAt.tendsto.comp hlim) hWφ

theorem actual_uniformMap_image_eq {p : ℝ} (hp : 1<p) :
    uniformToothMap p '' upperHalfPlane=uniformToothDomain p := by
  apply Set.Subset.antisymm (actual_uniformMap_image_subset_domain hp)
  apply (actual_uniformDomain_pathConnected hp).isConnected.isPreconnected.subset_of_closure_inter_subset
    (actual_uniformMap_open_image hp Subset.rfl actual_upperHalfPlane_open)
  · obtain ⟨w,hw,hwpos⟩ := actual_uniformMap_image_has_high_point hp
    exact ⟨w,actual_uniformDomain_above hp hwpos,hw⟩
  · exact actual_uniformMap_image_rel_closed hp

end R552
