module
public import R552.ActualUniformArcDerivative
public import R552.ActualToothInverseBoundaryLimit
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R552
open Classical Set Filter Topology MeasureTheory
open scoped ENNReal BigOperators ComplexConjugate

theorem uniformToothMap_unique_boundary_limit {p : ℝ} (hp : 1<p)
    {x : ℕ→ℂ} {z w : ℂ} (hx : ∀ i,x i∈upperHalfPlane)
    (hz : z.im=0) (hl : Tendsto x atTop (𝓝 z))
    (hW : Tendsto (fun i => uniformToothMap p (x i)) atTop (𝓝 w))
    {u : ℝ} (hu : u∈Ioo (0:ℝ) (2*Real.pi)) (hw : w=uniformBoundaryMap p u) : z=(u:ℂ) := by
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
    exact False.elim ((not_tendsto_nhds_of_tendsto_atBot hbot _) (Complex.continuous_im.continuousAt.tendsto.comp hWL))
  · have ht0 : 0<t := by
      by_contra! h
      have hz : t=0 := le_antisymm h ht.1
      exact hroot (by rw [hz]; simp [periodicExp])
    have hgap : t∈Ioo (0:ℝ) (2*Real.pi) := ⟨ht0,ht.2⟩
    have hLim := (actual_uniformMap_boundary_limit hp hgap).comp hXL'
    have H := tendsto_nhds_unique hWL hLim
    have hW' : w=uniformBoundaryMap p t+((k:ℝ)*uniformPeriod p:ℝ) := eq_add_of_sub_eq H


    have hre := congrArg Complex.re (hW'.symm.trans hw)
    simp only [Complex.add_re,Complex.ofReal_re,actual_uniformBoundaryMap_re hgap,actual_uniformBoundaryMap_re hu] at hre
    have ha : |uniformBoundaryAngle p t|<Real.pi/2 := actual_uniformBoundaryAngle_range hp hgap
    have hb : |uniformBoundaryAngle p u|<Real.pi/2 := actual_uniformBoundaryAngle_range hp hu
    have hk : k=0 := by
      by_contra hne
      have H : 1≤|(k:ℝ)| := by
        rcases lt_or_gt_of_ne hne with h|h
        · have h' : (k:ℝ)≤ -1 := by exact_mod_cast (show k≤ -1 by omega)
          rw [abs_of_nonpos (by linarith)]; linarith
        · have h' : 1≤(k:ℝ) := by exact_mod_cast (show 1≤k by omega)
          rw [abs_of_nonneg (by linarith)]; exact h'
      have HH : |(k:ℝ)*uniformPeriod p|<Real.pi := by
        rw [show (k:ℝ)*uniformPeriod p=uniformBoundaryAngle p u-uniformBoundaryAngle p t by linarith]
        exact (abs_sub _ _).trans_lt (by linarith)
      rw [abs_mul,abs_of_pos (show 0<uniformPeriod p by unfold uniformPeriod; positivity)] at HH
      unfold uniformPeriod at *
      nlinarith [mul_le_mul_of_nonneg_right H (show 0≤Real.pi*p by positivity),Real.pi_pos]
    have htu : uniformBoundaryAngle p t=uniformBoundaryAngle p u := by
      rw [hk,Int.cast_zero,zero_mul,add_zero] at hre
      linarith
    have htU := (actual_uniformBoundaryAngle_strictMono hp).injOn hgap hu htu
    have hRe : z.re=u := by rw [hk,Int.cast_zero,zero_mul,add_zero,htU] at he; exact he.symm
    exact Complex.ext hRe (by simpa using hz)

theorem uniformToothInverse_boundary_limit {p : ℝ} (hp : 1<p) {t : ℝ}
    (ht : t∈Ioo (0:ℝ) (2*Real.pi)) :
    Tendsto (uniformToothInverse p hp) (𝓝[uniformToothDomain p] (uniformBoundaryMap p t)) (𝓝 (t:ℂ)) := by
  rw [tendsto_iff_seq_tendsto]
  intro y hy
  let w := uniformBoundaryMap p t
  obtain ⟨hyL,hyD⟩ := tendsto_nhdsWithin_iff.mp hy
  let x (i : ℕ) := if y i∈uniformToothDomain p then uniformToothInverse p hp (y i) else Complex.I
  have hx (i : ℕ) : x i∈upperHalfPlane := by
    unfold x
    split
    · rename_i H; exact (uniformToothInverse_right hp H).1
    · simp [upperHalfPlane]
  have hxe : x=ᶠ[atTop] (uniformToothInverse p hp) ∘ y := by
    filter_upwards [hyD] with i hi
    simp [x,hi]
  have hW : Tendsto (fun i => uniformToothMap p (x i)) atTop (𝓝 w) := by
    apply hyL.congr'
    filter_upwards [hyD] with i hi
    simp only [x,if_pos hi]
    exact (uniformToothInverse_right hp hi).2.symm
  by_contra! hbad
  have hbad' : ¬Tendsto x atTop (𝓝 (t:ℂ)) := fun h => hbad (h.congr' hxe)
  obtain ⟨V,hV,hfreq⟩ := not_tendsto_iff_exists_frequently_notMem.mp hbad'
  obtain ⟨ε,hε,hsub⟩ := Metric.mem_nhds_iff.mp hV
  have hfar : ∃ᶠ i in atTop,x i∉Metric.ball (t:ℂ) ε := hfreq.mono (fun _ hi h => hi (hsub h))
  have hW' : ∀ᶠ i in atTop, ‖uniformToothMap p (x i)‖≤‖w‖+1 :=
    (hW.norm.eventually_lt_const (show ‖w‖<‖w‖+1 by linarith)).mono (fun i hi => hi.le)
  obtain ⟨K,hK⟩ := actual_uniformMap_bounded_preimages hp (‖w‖+1)
  have hbound : ∀ᶠ i in atTop,x i∈Metric.closedBall 0 K :=
    hW'.mono fun i hi => mem_closedBall_zero_iff.mpr (hK (x i) (hx i) hi)
  have hC : IsCompact (Metric.closedBall (0:ℂ) K∩(Metric.ball (t:ℂ) ε)ᶜ) :=
    (isCompact_closedBall _ _).inter_right Metric.isOpen_ball.isClosed_compl
  obtain ⟨z,hz,φ,hφ,hlim⟩ := hC.tendsto_subseq' (hfar.and_eventually hbound |>.mono (fun i hi => ⟨hi.2,hi.1⟩))
  have hWφ : Tendsto (fun i => uniformToothMap p (x (φ i))) atTop (𝓝 w) :=
    hW.comp hφ.tendsto_atTop
  have hpos : 0≤z.im := ge_of_tendsto ((Complex.continuous_im.tendsto z).comp hlim)
    (Eventually.of_forall (fun i => (show 0<(x (φ i)).im from hx _).le))
  rcases hpos.eq_or_lt with h|h
  · have H := uniformToothMap_unique_boundary_limit hp (x:=fun i=>x (φ i))
      (fun i => hx _) h.symm hlim hWφ ht rfl
    exact hz.2 (H ▸ Metric.mem_ball_self hε)
  · have he := tendsto_nhds_unique ((uniformToothMap_derivative hp h).continuousAt.tendsto.comp hlim) hWφ
    exact actual_uniformMap_boundary_not_image hp ht ⟨z,h,he⟩

end R552
