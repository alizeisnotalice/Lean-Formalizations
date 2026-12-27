module

public import R411.AllLpHilbertTrunc

/-! ## R411.PVAllPFromWeak -/

@[expose] public section
namespace R411
open MeasureTheory Set Filter
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 3800000

lemma actualSplitHigh_L1_le {n : ℕ} (f : DInput n) (b : ℝ) :
    actualInputLp 1 (actualSplitHigh f b)≤actualInputLp 1 f := by
  rw [actualSplitHigh_L1]
  unfold actualInputLp actualOutputLp
  norm_num
  apply lintegral_mono
  intro x
  by_cases h : b<‖f x‖ <;> simp [h,ofReal_norm]

lemma actualSplitHigh_L1_tendsto_zero {n : ℕ} {f : DInput n} (hf : Measurable f)
    (hL : actualInputLp 1 f<⊤) :
    Tendsto (fun j : ℕ=>actualInputLp 1 (actualSplitHigh f ((j:ℝ)+1))) atTop (nhds 0) := by
  let U (j : ℕ) := actualSplitHigh f ((j:ℝ)+1)
  have hN : ∀ j : ℕ,actualInputLp 1 (U j)=∫⁻ x,‖U j x‖ₑ := by intro j; simp [actualInputLp,actualOutputLp]
  have hL' : (∫⁻ x,‖f x‖ₑ)≠⊤ := by simpa [actualInputLp,actualOutputLp] using! hL.ne
  have hM := tendsto_lintegral_of_dominated_convergence (μ:=volume) (f:=fun _ : DVec n=>(0:ℝ≥0∞))
    (fun x=>‖f x‖ₑ) (fun j=>(actualSplitHigh_measurable hf ((j:ℝ)+1)).enorm)
    (fun j=>Eventually.of_forall (fun x=>by
      by_cases h : (j:ℝ)+1<‖f x‖ <;> simp [U,actualSplitHigh,Set.indicator,h]))
    hL' (Eventually.of_forall (fun x=>by
      obtain ⟨j,hj⟩ := exists_nat_ge ‖f x‖
      have H : (fun k : ℕ=>‖U k x‖ₑ)=ᶠ[atTop](fun _=>0) := by
        filter_upwards [eventually_ge_atTop j] with k hk
        have hk' : ‖f x‖≤(k:ℝ)+1 := by
          have HH : (j:ℝ)≤k := by exact_mod_cast hk
          linarith
        simp [U,actualSplitHigh,indicator_of_notMem (show x∉{z|(k:ℝ)+1<‖f z‖} from not_lt.mpr hk')]
      exact tendsto_const_nhds.congr' H.symm))
  simp only [lintegral_zero] at hM
  simpa only [U,hN] using! hM

def actualHilbertStarCap {n : ℕ} (v : DVec n) (f : DInput n) (x : DVec n) : ℝ :=
  (min (actualHilbertMaxTrunc v f x) 1).toReal

lemma actualHilbertStarCap_nonneg {n : ℕ} (v : DVec n) (f : DInput n) (x : DVec n) :
    0≤actualHilbertStarCap v f x := ENNReal.toReal_nonneg

lemma actualHilbertStarCap_small {n : ℕ} (v : DVec n) (f : DInput n) (x : DVec n)
    (h : actualHilbertStarCap v f x<1) :
    actualHilbertMaxTrunc v f x<1 ∧ (actualHilbertMaxTrunc v f x).toReal=actualHilbertStarCap v f x := by
  by_contra! hn
  have H : ¬actualHilbertMaxTrunc v f x<1 := by
    intro h'
    exact hn h' (by rw [actualHilbertStarCap,min_eq_left h'.le])
  have h' : (1:ℝ≥0∞)≤actualHilbertMaxTrunc v f x := le_of_not_gt H
  rw [actualHilbertStarCap,min_eq_right h',ENNReal.toReal_one] at h
  exact (lt_irrefl _ h)

/-- A genuine L1 tail approximant with bounded-amplitude low part.
Weak type forces the capped maximal error to zero in measure; capping
rather than toReal alone prevents infinite errors from being discarded. -/
theorem actualHilbertStar_tail_tendsto_measure {n : ℕ} (v : DVec n) (hv : v≠0)
    (hW : ScalarHilbertWeakOne) {f : DInput n} (hf : Measurable f) (hL : actualInputLp 1 f<⊤) :
    TendstoInMeasure volume (fun j : ℕ=>actualHilbertStarCap v (actualSplitHigh f ((j:ℝ)+1))) atTop
      (fun _ : DVec n=>(0:ℝ)) := by
  obtain ⟨C,hC,hWeak⟩ := actualHilbertStar_weak1_from_scalar hW
  rw [tendstoInMeasure_iff_dist]
  intro ε hε
  let c := ENNReal.ofReal C / ENNReal.ofReal (ε/2)
  have hc : c≠⊤ := (ENNReal.div_lt_top ENNReal.ofReal_ne_top (by positivity)).ne
  let U (j : ℕ) := actualSplitHigh f ((j:ℝ)+1)
  have h0 := actualSplitHigh_L1_tendsto_zero hf hL
  have h1 := ENNReal.Tendsto.const_mul (a:=c) h0 (Or.inr hc)
  rw [mul_zero] at h1
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _=>zero_le) 
  intro j
  have hU : actualInputLp 1 (U j)<⊤ := (actualSplitHigh_L1_le f _).trans_lt hL
  have HH := hWeak n v hv (U j) (actualSplitHigh_measurable hf _) hU (ε/2) (by positivity)
  have H' : volume {x|ENNReal.ofReal (ε/2)<actualHilbertMaxTrunc v (U j) x}≤c*actualInputLp 1 (U j) := by
    have H'' := (ENNReal.le_div_iff_mul_le (b:=ENNReal.ofReal (ε/2)) (Or.inl (by positivity))
      (Or.inl ENNReal.ofReal_ne_top)).mpr (show volume {x|ENNReal.ofReal (ε/2)<actualHilbertMaxTrunc v (U j) x}*
        ENNReal.ofReal (ε/2)≤ENNReal.ofReal C*∫⁻ x,‖U j x‖ₑ from by simpa only [mul_comm] using! HH)
    refine H''.trans_eq ?_
    simp only [c,actualInputLp,actualOutputLp,one_div,inv_one,one_mul,ENNReal.rpow_one,div_eq_mul_inv]
    ac_rfl
  refine (measure_mono (show {x|ε≤dist (actualHilbertStarCap v (U j) x) 0}⊆
    {x|ENNReal.ofReal (ε/2)<actualHilbertMaxTrunc v (U j) x} from ?_)).trans H'
  intro x hx
  change ε≤dist (actualHilbertStarCap v (U j) x) 0 at hx
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (actualHilbertStarCap_nonneg _ _ _)] at hx
  have hh : 0<actualHilbertStarCap v (U j) x := hε.trans_le hx
  have H := (ENNReal.ofReal_lt_ofReal_iff hh).mpr (show ε/2<actualHilbertStarCap v (U j) x by linarith)
  unfold actualHilbertStarCap at H
  rw [ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _))] at H
  exact H.trans_le (min_le_left _ _)

/-- Principal-value convergence by Cauchy completeness if actual
sharp truncations are uniformly approximable at a point by inputs
which have true (all-real-radius) principal values. -/
lemma actualPV_from_uniform_approx {n : ℕ} (v : DVec n) (f : DInput n) (x : DVec n)
    (G U : ℕ→DInput n) (hApp : Tendsto (fun j=>actualHilbertStarCap v (U j) x) atTop (nhds 0))
    (hPV : ∀ j,∃ z,HasActualHilbertPV v (G j) x z)
    (hEq : ∀ j r,0<r→actualHilbertTrunc v r (U j) x=actualHilbertTrunc v r f x-actualHilbertTrunc v r (G j) x) :
    ∃ z,HasActualHilbertPV v f x z := by
  have Hc : Cauchy (Filter.map (fun r=>actualHilbertTrunc v r f x) (nhdsWithin (0:ℝ) (Ioi 0))) := by
    rw [Metric.cauchy_iff]
    refine ⟨inferInstance,?_⟩
    intro ε hε
    have hsmall : min (ε/4) (1/2:ℝ)>0 := by positivity
    obtain ⟨J,hJ⟩ := Metric.tendsto_atTop.mp hApp _ hsmall
    have hJ' := hJ J le_rfl
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (actualHilbertStarCap_nonneg _ _ _)] at hJ'
    have hcap1 : actualHilbertStarCap v (U J) x<1 := hJ'.trans_le (min_le_right _ _) |>.trans_le (by norm_num)
    have hcapε : actualHilbertStarCap v (U J) x<ε/4 := hJ'.trans_le (min_le_left _ _)
    have hcap := actualHilbertStarCap_small v (U J) x hcap1
    have hDist (r : ℝ) (hr : 0<r) : dist (actualHilbertTrunc v r f x) (actualHilbertTrunc v r (G J) x)<ε/4 := by
      have HB := le_iSup (fun r : {r : ℝ//0<r}=>‖actualHilbertTrunc v r.val (U J) x‖ₑ) ⟨r,hr⟩
      have HR := ENNReal.toReal_mono ((hcap.1.trans_le le_top).ne) HB
      rw [hEq J r hr,← ofReal_norm,ENNReal.toReal_ofReal (norm_nonneg _),hcap.2] at HR
      rw [dist_eq_norm]
      exact HR.trans_lt hcapε
    obtain ⟨z,hz⟩ := hPV J
    obtain ⟨δ,hδ,hδb⟩ := Metric.tendsto_nhdsWithin_nhds.mp hz (ε/4) (by positivity)
    let S := Ioo 0 δ
    let A := (fun r=>actualHilbertTrunc v r f x) '' S
    refine ⟨A,?_,?_⟩
    · change (fun r=>actualHilbertTrunc v r f x) ⁻¹' A∈nhdsWithin 0 (Ioi 0)
      apply Filter.mem_of_superset
      · change S∈nhdsWithin 0 (Ioi 0)
        rw [show S=Iio δ∩Ioi 0 by ext r; simp [S,and_comm]]
        exact inter_mem (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hδ)) self_mem_nhdsWithin
      · exact subset_preimage_image _ _
    · rintro a ⟨r,hr,rfl⟩ b ⟨s,hs,rfl⟩
      have hr' : dist r 0<δ := by rw [Real.dist_eq,sub_zero,abs_of_pos hr.1]; exact hr.2
      have hs' : dist s 0<δ := by rw [Real.dist_eq,sub_zero,abs_of_pos hs.1]; exact hs.2
      have R := hδb hr.1 hr'
      have S' := hδb hs.1 hs'
      have H1 := dist_triangle (actualHilbertTrunc v r f x) (actualHilbertTrunc v r (G J) x) z
      have H2 := dist_triangle (actualHilbertTrunc v s f x) (actualHilbertTrunc v s (G J) x) z
      have H3 := dist_triangle (actualHilbertTrunc v r f x) z (actualHilbertTrunc v s f x)
      rw [dist_comm z (actualHilbertTrunc v s f x)] at H3
      linarith [hDist r hr.1,hDist s hs.1]
  exact CompleteSpace.complete Hc

/-- Actual L¹ principal value from the scalar classical weak maximal
truncation estimate and already-proved L² convergence. The proof uses
bounded-amplitude L² approximants, weak convergence in measure, an a.e.
subsequence and complete Cauchy real-radius limits. -/
theorem actualHilbertPV_exists_L1_from_weak {n : ℕ} (v : DVec n) (hv : v≠0)
    (hW : ScalarHilbertWeakOne) {f : DInput n} (hf : Measurable f) (hL : actualInputLp 1 f<⊤) :
    ∀ᵐ x : DVec n ∂volume,∃ z,HasActualHilbertPV v f x z := by
  obtain ⟨ns,hns,hApp⟩ := (actualHilbertStar_tail_tendsto_measure v hv hW hf hL).exists_seq_tendsto_ae
  let U (j : ℕ) := actualSplitHigh f ((ns j:ℝ)+1)
  let G (j : ℕ) := actualSplitLow f ((ns j:ℝ)+1)
  have hU (j : ℕ) : actualInputLp 1 (U j)<⊤ := (actualSplitHigh_L1_le f _).trans_lt hL
  have hG (j : ℕ) : actualInputLp 2 (G j)<⊤ :=
    actualSplitLow_L2_finite f (p:=1) (by norm_num) (by norm_num) (by positivity) hL
  have hMG (j : ℕ) : Measurable (G j) := actualSplitLow_measurable hf _
  have hGL (j : ℕ) : MemLp (G j) 2 volume := memLp_two_of_actualInput (hMG j) (hG j)
  filter_upwards [hApp,actualAllTails_ae_all_p v hv hf (p:=1) le_rfl (by norm_num) hL,
    ae_all_iff.mpr (fun j=>actualAllTails_ae_all_p v hv (hMG j) (p:=2) (by norm_num) le_rfl (hG j)),
    ae_all_iff.mpr (fun j=>actualHilbertPV_exists_measurable_L2 v hv (hMG j) (hGL j))] with x hx hF hGx hZ
  apply actualPV_from_uniform_approx v f x G U hx (fun j=>⟨_,hZ j⟩)
  intro j r hr
  have H := actualHilbertTrunc_sub_all_tails v x hF (hGx j) hr
  have He : f-G j=U j := by
    have := actualSplit_add f ((ns j:ℝ)+1)
    change U j+G j=f at this
    rw [← this,add_sub_cancel_right]
  rw [He] at H
  exact H

/-- All p between one and two, with the exact original PV definition
and arbitrary measurable raw inputs. -/
theorem actualHilbertPV_exists_all_p_from_weak {n : ℕ} (v : DVec n) (hv : v≠0)
    (hW : ScalarHilbertWeakOne) {f : DInput n} (hf : Measurable f) {p : ℝ} (hp : 1≤p) (hp2 : p≤2)
    (hL : actualInputLp p f<⊤) : ∀ᵐ x : DVec n ∂volume,∃ z,HasActualHilbertPV v f x z := by
  rcases hp.eq_or_lt with rfl|hp
  · exact actualHilbertPV_exists_L1_from_weak v hv hW hf hL
  rcases hp2.eq_or_lt with rfl|hp2
  · have hL' : MemLp f 2 volume := memLp_two_of_actualInput hf hL
    filter_upwards [actualHilbertPV_exists_measurable_L2 v hv hf hL'] with x hx
    exact ⟨_,hx⟩
  let U := actualSplitHigh f 1
  let G := actualSplitLow f 1
  have hU := actualSplitHigh_L1_finite f hp zero_lt_one hL
  have hG := actualSplitLow_L2_finite f (by linarith) hp2 zero_lt_one hL
  have hMU := actualSplitHigh_measurable hf 1
  have hMG := actualSplitLow_measurable hf 1
  have hGL : MemLp G 2 volume := memLp_two_of_actualInput hMG hG
  filter_upwards [actualHilbertPV_exists_L1_from_weak v hv hW hMU hU,
    actualHilbertPV_exists_measurable_L2 v hv hMG hGL,
    actualAllTails_ae_all_p v hv hMU (p:=1) le_rfl (by norm_num) hU,
    actualAllTails_ae_all_p v hv hMG (p:=2) (by norm_num) le_rfl hG] with x hx hy hUx hGx
  obtain ⟨z,hz⟩ := hx
  have H := hz.add hy
  refine ⟨_,H.congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin (a:=(0:ℝ)) (s:=Ioi 0)] with r hr
  have H' := actualHilbertTrunc_add_all_tails v x hUx hGx hr
  change actualHilbertTrunc v r (actualSplitHigh f 1+actualSplitLow f 1) x=_ at H'
  rw [actualSplit_add] at H'
  exact H'.symm

/-- All clauses of the actual paper Theorem 1.1: PV existence for all
1<=p<=2, both matching strong bounds for 1<p<=2 and both matching weak
(1,1) bounds, all labels and arbitrary directions/radii. Conditional on
the four explicit classical external ingredients in the original proof. -/
theorem paper_line_theorem_from_external_ingredients
    (P : ActualPositiveBandlimitedKernel) (χ : ActualSmoothCompactLowCutoff)
    (hKatz : ActualKatzPlanarBound)
    (hGeom : ∀ d : ℕ,2≤d→ActualSmoothGeometricDensity d)
    (hDPP : ∀ d : ℕ,2≤d→∀ F : ℕ,ActualFacetSwitchLocalTheorem d F P χ)
    (hW : ScalarHilbertWeakOne) : PaperLineTheorem := by
  have hL2 := paper_line_L2_upper_from_external_theorems P χ hKatz hGeom hDPP
  have hUpper := paper_all_lines_all_p_upper_from_L2_scalar hL2 hW
  obtain ⟨Cw,hCw,hWeak⟩ := paper_hilbertStar_weak_upper_from_scalar hW
  intro n hn
  refine ⟨?_,?_,?_⟩
  · intro v hv f hf p hp hp2 hL
    exact actualHilbertPV_exists_all_p_from_weak v hv hW hf hp hp2 hL
  · intro k p hp hp2
    obtain ⟨c,hc,hcL⟩ := paper_line_strong_lower n hn k p hp hp2
    obtain ⟨C,hC,hCL⟩ := hUpper n hn k p hp hp2
    refine ⟨c,C,hc,hC,?_⟩
    intro N hN
    exact ⟨hCL N hN,hcL N hN⟩
  · intro k
    obtain ⟨c,hc,hLower⟩ := paper_line_weak_lower n hn k
    cases k
    case positive =>
      refine ⟨c,10,hc,by norm_num,?_⟩
      intro N hN
      exact ⟨(fun V hV f hf _=>paper_line_positive_weak_upper n N V hV f hf),hLower N hN⟩
    case Hilbert =>
      refine ⟨c,Cw,hc,hCw,?_⟩
      intro N hN
      exact ⟨(fun V hV f hf hL=>(actualWeakL1_mono (actualFiniteHilbert_le_star V f)).trans (hWeak n N V hV f hf hL)),hLower N hN⟩
    case HilbertStar =>
      exact ⟨c,Cw,hc,hCw,fun N hN=>⟨hWeak n N,hLower N hN⟩⟩

end
end R411

end

/-! ## R411.ThinFiberLift -/

@[expose] public section
namespace R411
open MeasureTheory Set Filter Metric
open scoped ENNReal RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 100000

def thinFrameSlab {a m : ℕ} (L : DVec a→ₗᵢ[ℝ] DVec m) : Set (DVec m) :=
  {x|ContinuousLinearMap.adjoint (L.toContinuousLinearMap) x∈ball 0 1}

lemma thinFrameSlab_measurable {a m : ℕ} (L : DVec a→ₗᵢ[ℝ] DVec m) :
    MeasurableSet (thinFrameSlab L) :=
  measurableSet_ball.preimage (ContinuousLinearMap.adjoint L.toContinuousLinearMap).continuous.measurable

lemma thinFrameSlab_mass {a m : ℕ} (L : DVec a→ₗᵢ[ℝ] DVec m) (x : DVec m) :
    volume {t : DVec a|x+L t∈thinFrameSlab L}=volume (ball (0:DVec a) 1) := by
  let J := ContinuousLinearMap.adjoint L.toContinuousLinearMap
  have hJL : J.comp L.toContinuousLinearMap=1 :=
    (ContinuousLinearMap.norm_map_iff_adjoint_comp_self L.toContinuousLinearMap).mp L.norm_map
  have hJ (t : DVec a) : J (L t)=t := by
    have H := congrArg (fun A : DVec a→L[ℝ] DVec a=>A t) hJL
    exact H
  have He : {t : DVec a|x+L t∈thinFrameSlab L} =
      (fun t : DVec a=>J x+t) ⁻¹' ball (0:DVec a) 1 := by
    ext t
    simp only [thinFrameSlab,mem_setOf_eq,mem_preimage,map_add]
    exact iff_of_eq (congrArg (fun y : DVec a=>y∈ball 0 1) (congrArg (fun y=>J x+y) (hJ t)))
  rw [He]
  exact (measurePreserving_add_left volume (J x)).measure_preimage measurableSet_ball.nullMeasurableSet

/-- Exact affine-fiber Fubini mass identity for an arbitrary isometric
a-frame inside Euclidean m-space. The finite slab is measured by the
actual Euclidean a-ball; no decomposition or Jacobian is assumed. -/
theorem thinFrame_slab_mass_exact {a m : ℕ} (L : DVec a→ₗᵢ[ℝ] DVec m)
    (g : DVec m→ℝ≥0∞) (hg : Measurable g) :
    (∫⁻ x in thinFrameSlab L,∫⁻ t : DVec a,g (x+L t)) =
      volume (ball (0:DVec a) 1)*(∫⁻ x,g x) := by
  classical
  let S := thinFrameSlab L
  have hS : MeasurableSet S := thinFrameSlab_measurable L
  rw [show (∫⁻ x in S,∫⁻ t : DVec a,g (x+L t))=∫⁻ t : DVec a,∫⁻ x in S,g (x+L t) from
    lintegral_lintegral_swap (by exact (hg.comp (by fun_prop : Measurable (fun z : DVec m×DVec a=>z.1+L z.2))).aemeasurable)]
  have ht (t : DVec a) : (∫⁻ x in S,g (x+L t))=
      ∫⁻ y, (fun x=>S.indicator (fun x=>g (x+L t)) x) (y-L t) := by
    rw [← lintegral_indicator hS]
    simp only [sub_eq_add_neg,lintegral_add_right_eq_self]
  simp_rw [ht]
  have H : (fun t : DVec a=>∫⁻ y,(fun x=>S.indicator (fun x=>g (x+L t)) x) (y-L t))=
      fun t=>∫⁻ y,if y-L t∈S then g y else 0 := by
    funext t
    apply lintegral_congr
    intro y
    by_cases h : y-L t∈S <;> simp [Set.indicator,h]
  have hm : Measurable (fun z : DVec m×DVec a=> if z.1-L z.2∈S then g z.1 else 0) :=
    (hg.comp measurable_fst).piecewise (hS.preimage (by fun_prop)) measurable_const
  rw [H,lintegral_lintegral_swap (f:=fun (t : DVec a) (y : DVec m)=>if y-L t∈S then g y else 0) (hm.comp measurable_swap).aemeasurable]
  have hMass (y : DVec m) : volume {t : DVec a|y-L t∈S}=volume (ball (0:DVec a) 1) := by
    have H' : {t : DVec a|y-L t∈S}=(fun t : DVec a=> -t) ⁻¹' {t : DVec a|y+L t∈S} := by
      ext t
      simp [sub_eq_add_neg]
    have hB : MeasurableSet {t : DVec a|y+L t∈S} := hS.preimage (measurable_const.add L.continuous.measurable)
    rw [H',(Measure.measurePreserving_neg (volume:Measure (DVec a))).measure_preimage hB.nullMeasurableSet]
    exact thinFrameSlab_mass L y
  calc
    _ = ∫⁻ y,volume (ball (0:DVec a) 1)*g y := by
      apply lintegral_congr
      intro y
      let A : Set (DVec a) := {t|y-L t∈S}
      have hA : MeasurableSet A := hS.preimage (by fun_prop)
      have he : (fun t : DVec a=>if y-L t∈S then g y else 0)=A.indicator (fun _=>g y) := rfl
      change (∫⁻ t : DVec a,if y-L t∈S then g y else 0)=_
      rw [he,lintegral_indicator_const hA,mul_comm,hMass]
    _ = _ := lintegral_const_mul' _ _ measure_ball_lt_top.ne

def actualLabelPositive {n : ℕ} {Q : Type*} [Fintype Q] (v : Q→DVec n)
    (f : DInput n) (x : DVec n) := ⨆ j : Q,actualLineMax (v j) f x

lemma actualLabelPositive_measurable {n : ℕ} {Q : Type*} [Fintype Q] (v : Q→DVec n)
    {f : DInput n} (hf : Measurable f) : Measurable (actualLabelPositive v f) :=
  Measurable.iSup (fun j=>actualLineMax_measurable (v j) hf)

lemma actualLabelPositive_eq_finset {n : ℕ} {Q : Type*} [Fintype Q] (v : Q→DVec n)
    (f : DInput n) (x : DVec n) :
    actualLabelPositive v f x=actualFiniteMax DirectionalKind.positive (Finset.univ.image v) f x := by
  apply le_antisymm
  · apply iSup_le
    intro j
    exact le_iSup (fun w : {w//w∈Finset.univ.image v}=>actualLineMax w.val f x) ⟨v j,by simp⟩
  · apply iSup_le
    intro w
    obtain ⟨j,_,hj⟩ := Finset.mem_image.mp w.property
    change actualLineMax w.val f x≤_
    rw [← hj]
    exact le_iSup (fun j=>actualLineMax (v j) f x) j

lemma actualLabelPositive_frame_point {a m : ℕ} (L : DVec a→ₗᵢ[ℝ] DVec m)
    {Q : Type*} [Fintype Q] (v : Q→DVec a) (f : DInput m) (x : DVec m) (s : DVec a) :
    actualLabelPositive (fun j=>L (v j)) f (x+L s)=
      actualLabelPositive v (fun t=>f (x+L t)) s := by
  unfold actualLabelPositive
  congr 1
  funext j
  unfold actualLineMax
  congr 1
  funext r
  unfold actualLineAverage
  congr 1
  apply lintegral_congr
  intro t
  simp [map_sub,map_smul,← add_sub_assoc]

/-- Actual positive strong Lp operator lifted from an a-dimensional
frame to all m-dimensional affine fibers, with exactly the same norm. -/
theorem actualLabelPositive_frame_bound {a m : ℕ} (L : DVec a→ₗᵢ[ℝ] DVec m)
    {Q : Type*} [Fintype Q] (v : Q→DVec a) {p K : ℝ} (hp : 0<p) (hK : 0≤K)
    (hB : ∀ f : DInput a,Measurable f→actualInputLp p f<⊤→
      actualOutputLp p (actualLabelPositive v f)≤ENNReal.ofReal K*actualInputLp p f)
    (f : DInput m) (hf : Measurable f) (hL : actualInputLp p f<⊤) :
    actualOutputLp p (actualLabelPositive (fun j=>L (v j)) f)≤ENNReal.ofReal K*actualInputLp p f := by
  let g (x : DVec m) := ENNReal.ofReal (‖f x‖^p)
  let O (x : DVec m) := (actualLabelPositive (fun j=>L (v j)) f x)^p
  have hg : Measurable g := (hf.norm.pow measurable_const).ennreal_ofReal
  have hO : Measurable O := by
    -- ENNReal positive powers preserve measurable real outputs, including infinity.
    exact (show Monotone (fun z : ℝ≥0∞=>z^p) from fun x y h=>ENNReal.rpow_le_rpow h hp.le).measurable.comp (actualLabelPositive_measurable _ hf)
  have hgf : (∫⁻ x,g x)<⊤ := by
    rw [actualInputLp_moment f hp.le,ENNReal.rpow_lt_top_iff_of_pos (by positivity)] at hL
    exact hL
  let S := thinFrameSlab L
  let c := volume (ball (0:DVec a) 1)
  have hc : c≠0 := (measure_ball_pos volume (0:DVec a) zero_lt_one).ne'
  have hct : c≠⊤ := measure_ball_lt_top.ne
  have hF : Measurable (fun x=>∫⁻ t : DVec a,g (x+L t)) :=
    (hg.comp (measurable_fst.add (L.continuous.measurable.comp measurable_snd))).lintegral_prod_right'
  have hAlmost : ∀ᵐ x ∂volume.restrict S,(∫⁻ t : DVec a,g (x+L t))<⊤ := by
    apply ae_lt_top hF
    exact ne_top_of_lt (by rw [show S=thinFrameSlab L from rfl,thinFrame_slab_mass_exact L g hg]; exact ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr hct) hgf)
  have HP : ∀ᵐ x ∂volume.restrict S, (∫⁻ t : DVec a,O (x+L t))≤
      (ENNReal.ofReal K)^p*(∫⁻ t : DVec a,g (x+L t)) := by
    filter_upwards [hAlmost] with x hx
    let F (t : DVec a) := f (x+L t)
    have hmf : Measurable F := hf.comp (measurable_const.add L.continuous.measurable)
    have hLf : actualInputLp p F<⊤ := by
      rw [actualInputLp_moment F hp.le,ENNReal.rpow_lt_top_iff_of_pos (by positivity)]
      exact hx
    have HH := ENNReal.rpow_le_rpow (hB F hmf hLf) hp.le
    unfold actualOutputLp at HH
    rw [actualInputLp_moment F hp.le,ENNReal.mul_rpow_of_nonneg _ _ hp.le,
      ← ENNReal.rpow_mul,← ENNReal.rpow_mul,show 1/p*p=1 by field_simp [hp.ne'],ENNReal.rpow_one,ENNReal.rpow_one] at HH
    simpa [O,g,F,actualLabelPositive_frame_point] using! HH
  have H := lintegral_mono_ae HP
  rw [lintegral_const_mul' _ _ (ENNReal.rpow_lt_top_of_nonneg hp.le ENNReal.ofReal_ne_top).ne,
    show S=thinFrameSlab L from rfl,thinFrame_slab_mass_exact L O hO,thinFrame_slab_mass_exact L g hg] at H
  have H' : c*(∫⁻ x,O x)≤c*((ENNReal.ofReal K)^p*(∫⁻ x,g x)) := by
    simpa only [c,mul_left_comm] using! H
  have HH := ENNReal.rpow_le_rpow ((ENNReal.mul_le_mul_iff_right hc hct).mp H') (show 0≤1/p by positivity)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),← ENNReal.rpow_mul,show p*(1/p)=1 by field_simp [hp.ne'],
    ENNReal.rpow_one] at HH
  rw [actualInputLp_moment f hp.le]
  exact HH

end
end R411

end

/-! ## R411.ThinHaarReceiver -/

@[expose] public section
namespace R411
open MeasureTheory Set Filter Metric
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 3500000

def thinDiskProbability {k m : ℕ} (W : ActualGrassmannian k m) (r : ℝ) : Measure (DVec m) :=
  Measure.map (actualPlaneFrame W) ((volume (ball (0:DVec k) r))⁻¹ • volume.restrict (ball (0:DVec k) r))

def lineIntervalProbability (r : ℝ) : Measure ℝ :=
  ENNReal.ofReal (1/(2*r)) • volume.restrict (Icc (-r) r)

/-- Common Haar geometric measure law. Each parameter chooses one actual
a-dimensional isometric frame (common to the entire finite family).
Every direction is unit and belongs to its own actual plane; the last
field is the geometric probability-distribution domination, independent
of any function or maximal norm inequality. Existence of this structure
is the still-unproved random-intersection and polar-law input. -/
structure ActualCommonThinSlicing (a k m : ℕ) (V : Finset (ActualGrassmannian k m)) where
  Ω : Type
  [mΩ : MeasurableSpace Ω]
  μ : Measure Ω
  [prob : IsProbabilityMeasure μ]
  frame : Ω→(DVec a→ₗᵢ[ℝ] DVec m)
  direction : Ω→{W // W∈V}→DVec a
  unit : ∀ ω j,‖direction ω j‖=1
  belongs : ∀ ω j,frame ω (direction ω j)∈j.val.val
  measurableDirection : ∀ j,Measurable (fun ω=>frame ω (direction ω j))
  domination : ∀ (j : {W // W∈V}) (r : ℝ),0<r→
    thinDiskProbability j.val r ≤ (k:ℝ≥0∞) • Measure.map
      (fun z : Ω×ℝ=> -z.2 • frame z.1 (direction z.1 j)) (μ.prod (lineIntervalProbability r))

/-- This is the finite-family geometric existence assertion from the
common Haar slicing paragraph, in actual linear algebra and measures.
It does not contain a maximal operator or norm estimate. -/
def ActualThinGeometricLaw (a k m : ℕ) : Prop :=
  ∀ V : Finset (ActualGrassmannian k m), Nonempty (ActualCommonThinSlicing a k m V)

lemma thinDiskProbability_integral {k m : ℕ} (W : ActualGrassmannian k m) (r : ℝ)
    {f : DInput m} (hf : Measurable f) (x : DVec m) :
    actualThinAverage W r f x=∫⁻ y,‖f (x+y)‖ₑ ∂thinDiskProbability W r := by
  unfold thinDiskProbability actualThinAverage
  have hG : Measurable (fun y : DVec m=>‖f (x+y)‖ₑ) := hf.enorm.comp (measurable_const.add measurable_id)
  rw [lintegral_map hG (actualPlaneFrame W).continuous.measurable]
  rw [lintegral_smul_measure]
  rfl

lemma actualThinAverage_le_common {a k m : ℕ} {V : Finset (ActualGrassmannian k m)}
    (D : ActualCommonThinSlicing a k m V) (j : {W//W∈V}) {r : ℝ} (hr : 0<r)
    {f : DInput m} (hf : Measurable f) (x : DVec m) :
    actualThinAverage j.val r f x≤(k:ℝ≥0∞)*
      ∫⁻ ω,actualLineAverage (D.frame ω (D.direction ω j)) r f x ∂D.μ := by
  letI := D.mΩ
  letI := D.prob
  have hG : Measurable (fun y : DVec m=>‖f (x+y)‖ₑ) := hf.enorm.comp (measurable_const.add measurable_id)
  rw [thinDiskProbability_integral j.val r hf x]
  refine (lintegral_mono' (D.domination j r hr) (fun _=>le_rfl)).trans_eq ?_
  have hDir : Measurable (fun z : D.Ω×ℝ=> -z.2 • D.frame z.1 (D.direction z.1 j)) := measurable_snd.neg.smul ((D.measurableDirection j).comp measurable_fst)
  rw [lintegral_smul_measure,lintegral_map hG hDir,smul_eq_mul]
  have hM : Measurable (fun z : D.Ω×ℝ=>‖f (x+(-z.2)•D.frame z.1 (D.direction z.1 j))‖ₑ) :=
    hG.comp (measurable_snd.neg.smul ((D.measurableDirection j).comp measurable_fst))
  letI : IsFiniteMeasure (lineIntervalProbability r) := ⟨by
    unfold lineIntervalProbability
    rw [Measure.smul_apply,smul_eq_mul,Measure.restrict_apply MeasurableSet.univ,Set.univ_inter,Real.volume_Icc]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top⟩
  rw [lintegral_prod _ hM.aemeasurable]
  congr 1
  apply lintegral_congr
  intro ω
  unfold lineIntervalProbability actualLineAverage
  rw [lintegral_smul_measure]
  simp [neg_smul,sub_eq_add_neg]

lemma actualLineAverage_joint_measurable {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    (v : Ω→DVec m) (hv : Measurable v) (r : ℝ) {f : DInput m} (hf : Measurable f) :
    Measurable (fun z : Ω×DVec m=>actualLineAverage (v z.1) r f z.2) := by
  unfold actualLineAverage
  apply measurable_const.mul
  have hG : Measurable (fun z : (Ω×DVec m)×ℝ=>‖f (z.1.2-z.2•v z.1.1)‖ₑ) := hf.enorm.comp (by exact (measurable_snd.comp measurable_fst).sub (measurable_snd.smul (hv.comp (measurable_fst.comp measurable_fst))))
  exact hG.lintegral_prod_right'

lemma actualCommonMax_joint_measurable {a k m : ℕ} {V : Finset (ActualGrassmannian k m)}
    (D : ActualCommonThinSlicing a k m V) {f : DInput m} (hf : Measurable f) :
    letI := D.mΩ
    Measurable (fun z : D.Ω×DVec m=>actualLabelPositive (fun j=>D.frame z.1 (D.direction z.1 j)) f z.2) := by
  letI := D.mΩ
  unfold actualLabelPositive
  apply Measurable.iSup
  intro j
  simp_rw [actualLineMax_eq_ratSup]
  apply Measurable.iSup
  intro k
  unfold actualRatLineMaxBounded
  apply Measurable.iSup
  intro q
  exact actualLineAverage_joint_measurable _ (D.measurableDirection j) _ hf

/-- Actual thin maximum dominated pointwise at every positive radius,
by a common expectation of line maxima in one a-frame each. -/
theorem actualThinMax_le_common {a k m : ℕ} {V : Finset (ActualGrassmannian k m)}
    (D : ActualCommonThinSlicing a k m V) {S : Set ℝ} (hS : S⊆Ioi 0)
    {f : DInput m} (hf : Measurable f) (x : DVec m) :
    actualThinMax V S f x≤(k:ℝ≥0∞)*
      ∫⁻ ω,actualLabelPositive (fun j=>D.frame ω (D.direction ω j)) f x ∂D.μ := by
  apply iSup_le
  intro j
  apply iSup_le
  intro r
  refine (actualThinAverage_le_common D j (hS r.property) hf x).trans (mul_le_mul_right (lintegral_mono (fun ω=>?_)) _)
  exact (le_iSup (fun r : {r : ℝ//0<r}=>actualLineAverage (D.frame ω (D.direction ω j)) r.val f x)
    ⟨r.val,hS r.property⟩).trans (le_iSup (fun j=>actualLineMax (D.frame ω (D.direction ω j)) f x) j)

lemma probability_lintegral_rpow_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (g : Ω→ℝ≥0∞) (hg : Measurable g) {p : ℝ} (hp : 1<p) :
    (∫⁻ ω,g ω ∂μ)^p≤∫⁻ ω,g ω^p ∂μ := by
  have H := ENNReal.lintegral_mul_le_Lp_mul_Lq μ ((Real.holderConjugate_iff_eq_conjExponent hp).mpr rfl)
    hg.aemeasurable (measurable_const (a:=(1:ℝ≥0∞))).aemeasurable
  simp only [Pi.mul_apply,mul_one,ENNReal.one_rpow,lintegral_const,measure_univ,mul_one] at H
  have H' := ENNReal.rpow_le_rpow H (show 0≤p by linarith)
  rw [← ENNReal.rpow_mul,show 1/p*p=1 by field_simp [show p≠0 by linarith],ENNReal.rpow_one] at H'
  exact H'

/-- Genuine Minkowski/Jensen receiver for common Haar geometry. All
arbitrary measurable inputs, real radii and actual Euclidean dimensions
are retained, with exactly k times the a-dimensional line norm. -/
theorem actualThin_strong_from_frame_law {a k m : ℕ} {V : Finset (ActualGrassmannian k m)}
    (D : ActualCommonThinSlicing a k m V) {p K : ℝ} (hp : 1<p) (hK : 0≤K)
    (hB : ∀ v : {W // W∈V}→DVec a,(∀ j,v j≠0)→∀ f : DInput a,Measurable f→actualInputLp p f<⊤→
      actualOutputLp p (actualLabelPositive v f)≤ENNReal.ofReal K*actualInputLp p f)
    {S : Set ℝ} (hS : S⊆Ioi 0) (f : DInput m) (hf : Measurable f) (hL : actualInputLp p f<⊤) :
    actualOutputLp p (actualThinMax V S f)≤ENNReal.ofReal (k*K)*actualInputLp p f := by
  letI := D.mΩ
  letI := D.prob
  have hp0 : 0<p := by linarith
  let F (ω : D.Ω) (x : DVec m) := actualLabelPositive (fun j=>D.frame ω (D.direction ω j)) f x
  have hF : Measurable (Function.uncurry F) := actualCommonMax_joint_measurable D hf
  have hpF : Measurable (fun z : D.Ω×DVec m=>(Function.uncurry F z)^p) :=
    (show Monotone (fun z : ℝ≥0∞=>z^p) from fun x y h=>ENNReal.rpow_le_rpow h hp0.le).measurable.comp hF
  let I := ∫⁻ x,‖f x‖ₑ^p
  have hNorm (ω : D.Ω) : (∫⁻ x,F ω x^p)≤(ENNReal.ofReal K)^p*I := by
    have hv : ∀ j,D.direction ω j≠0 := fun j=>by
      intro h
      have H := D.unit ω j
      rw [h,norm_zero] at H
      norm_num at H
    have H := actualLabelPositive_frame_bound (D.frame ω) (D.direction ω) hp0 hK (hB _ hv) f hf hL
    simp only [actualInputLp,actualOutputLp] at H
    have H' := ENNReal.rpow_le_rpow H hp0.le
    rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le,← ENNReal.rpow_mul,← ENNReal.rpow_mul,
      show 1/p*p=1 by field_simp [hp0.ne'],ENNReal.rpow_one,ENNReal.rpow_one] at H'
    exact H'
  have H (x : DVec m) : (actualThinMax V S f x)^p≤(k:ℝ≥0∞)^p*∫⁻ ω,F ω x^p ∂D.μ := by
    have H₀ := ENNReal.rpow_le_rpow (actualThinMax_le_common D hS hf x) hp0.le
    rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le] at H₀
    exact H₀.trans (mul_le_mul_right (probability_lintegral_rpow_le D.μ _ (hF.comp (by fun_prop : Measurable (fun ω : D.Ω=>(ω,x)))) hp) _)
  have H' := lintegral_mono (μ:=(volume:Measure (DVec m))) H
  rw [lintegral_const_mul' _ _ (ENNReal.rpow_lt_top_of_nonneg hp0.le (ENNReal.natCast_ne_top k)).ne,
    lintegral_lintegral_swap (f:=fun (x : DVec m) (ω : D.Ω)=>F ω x^p) (hpF.comp measurable_swap).aemeasurable] at H'
  have HB : (∫⁻ x,(actualThinMax V S f x)^p)≤((k:ℝ≥0∞)*ENNReal.ofReal K)^p*I := by
    refine (H'.trans (mul_le_mul_right (lintegral_mono hNorm) _)).trans_eq ?_
    rw [lintegral_const,measure_univ,mul_one,ENNReal.mul_rpow_of_nonneg _ _ hp0.le,mul_assoc]
  have Hfinal := ENNReal.rpow_le_rpow HB (show 0≤1/p by positivity)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),← ENNReal.rpow_mul,show p*(1/p)=1 by field_simp [hp0.ne'],
    ENNReal.rpow_one,← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (by positivity)] at Hfinal
  exact Hfinal

/-- The complete original Theorem 1.3. The sole additional external
ingredient beyond Theorem 1.1 is the actual geometric common-frame law;
the positive fiber lifting, probability moment estimate, lower witnesses,
and complete weak endpoint have all been proved. -/
theorem paper_thin_theorem_from_common_geom (hLine : PaperLineTheorem)
    (hGeo : ∀ m k : ℕ, 1 ≤ k → k+2 ≤ m →ActualThinGeometricLaw (m-k+1) k m) :
    PaperThinTheorem := by
  intro m k hk hm
  refine ⟨?_,paper_thin_weak_sharp m k hk hm⟩
  intro p hp hp2
  let a := m-k+1
  have ha : 3≤a := by omega
  obtain ⟨cl,C,hcl,hC,hL⟩ := (hLine a ha).2.1 DirectionalKind.positive p hp hp2
  obtain ⟨c,hc,hLower⟩ := paper_thin_strong_lower m k hk hm p hp hp2
  refine ⟨c,k*C,hc,mul_pos (by exact_mod_cast (show 0<k by omega)) hC,?_⟩
  intro N hN S hS hSpos
  refine ⟨?_,hLower N hN S hS hSpos⟩
  intro V hV f hf hfl
  have D := Classical.choice (hGeo m k hk hm V)
  let K := C*(N:ℝ)^(en a p)
  have hK : 0≤K := by positivity
  have hB (v : {W//W∈V}→DVec a) (hv : ∀ j,v j≠0) (g : DInput a)
      (hg : Measurable g) (hgl : actualInputLp p g<⊤) :
      actualOutputLp p (actualLabelPositive v g)≤ENNReal.ofReal K*actualInputLp p g := by
    let A := Finset.univ.image v
    have hA : AdmissibleDirections A N := by
      constructor
      · exact (Finset.card_image_le.trans (by simpa using! hV))
      · intro w hw
        obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hw
        exact hv j
    have H := (hL N hN).1 A hA g hg hgl
    have he : actualLabelPositive v g=actualFiniteMax DirectionalKind.positive A g :=
      funext (actualLabelPositive_eq_finset v g)
    rw [he]
    exact H
  have H := actualThin_strong_from_frame_law D hp hK hB hSpos f hf hfl
  unfold K at H
  rw [show en a p=((m-k+1:ℕ)/p-1)/(m-k:ℕ) by
    unfold en a
    rw [Nat.cast_add,Nat.cast_one]
    congr 1
    ring] at H
  convert H using 2 <;> ring

end
end R411

end

/-! ## R411.MainActualAssembly -/

@[expose] public section
namespace R411
noncomputable section

/-- All three main theorems of R411 Version 3 at their actual objects and
quantifiers. Does not include extra §8 extensions. -/
def PaperR411MainTheorems : Prop :=
  PaperLineTheorem ∧ PaperMikhlinTheorem ∧ PaperThinTheorem

/-- Complete formal reduction of the three principal theorems to the
explicit external ingredients of the original mathematical proof.
These ingredients are not themselves asserted unconditionally here:
Katz, Chan geometry (two formulations), DPP local positive comparison,
scalar weak Hilbert-star, Honzik local Marcinkiewicz, and the common
Haar subspace intersection law. All inequalities and limits in the
actual operator receivers are genuinely Lean-proved. -/
theorem paper_R411_main_from_external_ingredients
    (P : ActualPositiveBandlimitedKernel) (χ : ActualSmoothCompactLowCutoff)
    (hKatz : ActualKatzPlanarBound)
    (hGeom : ∀ d : ℕ, 2 ≤ d → ActualSmoothGeometricDensity d)
    (hDPP : ∀ d : ℕ, 2 ≤ d → ∀ F : ℕ,ActualFacetSwitchLocalTheorem d F P χ)
    (hW : ScalarHilbertWeakOne)
    (hMikhlinGeom : ∀ d : ℕ, 2 ≤ d → ActualMikhlinGeometricDensity d)
    (hHonzik : ∀ d : ℕ, 2 ≤ d → ActualHonzikLocalBound (d+1))
    (hHaar : ∀ m k : ℕ, 1 ≤ k → k+2 ≤ m → ActualThinGeometricLaw (m-k+1) k m) :
    PaperR411MainTheorems := by
  let hLine := paper_line_theorem_from_external_ingredients P χ hKatz hGeom hDPP hW
  exact ⟨hLine,paper_mikhlin_from_geometry_Honzik hMikhlinGeom hHonzik,
    paper_thin_theorem_from_common_geom hLine hHaar⟩

/-- The actual kernel and cutoff choices can be discharged by proven
existence. Only the explicitly stated classical mathematical inputs
remain. -/
theorem paper_R411_main_from_named_ingredients
    (hKatz : ActualKatzPlanarBound)
    (hGeom : ∀ d : ℕ, 2 ≤ d → ActualSmoothGeometricDensity d)
    (hDPP : ∀ (P : ActualPositiveBandlimitedKernel) (χ : ActualSmoothCompactLowCutoff),
      ∀ d : ℕ, 2 ≤ d → ∀ F : ℕ,ActualFacetSwitchLocalTheorem d F P χ)
    (hW : ScalarHilbertWeakOne)
    (hMikhlinGeom : ∀ d : ℕ, 2 ≤ d → ActualMikhlinGeometricDensity d)
    (hHonzik : ∀ d : ℕ, 2 ≤ d → ActualHonzikLocalBound (d+1))
    (hHaar : ∀ m k : ℕ, 1 ≤ k → k+2 ≤ m → ActualThinGeometricLaw (m-k+1) k m) :
    PaperR411MainTheorems := by
  obtain ⟨P⟩ := actualPositiveBandlimitedKernel_exists
  obtain ⟨χ⟩ := actualSmoothCompactLowCutoff_exists
  exact paper_R411_main_from_external_ingredients P χ hKatz hGeom (hDPP P χ) hW hMikhlinGeom hHonzik hHaar

end
end R411

end

/-! ## R411.ThinRandomRank -/

@[expose] public section
namespace R411
open MeasureTheory Set Filter Metric
open scoped ENNReal RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000

lemma thinProjectedRows_measurableSet {r k m : ℕ} (J : DVec m→L[ℝ] DVec k) :
    MeasurableSet {z : Fin r→DVec m|LinearIndependent ℝ (fun i=>J (z i))} := by
  have hC : Continuous (fun z : Fin r→DVec m=>fun i=>J (z i)) :=
    continuous_pi (fun i=>J.continuous.comp (continuous_apply i))
  exact (isOpen_setOf_linearIndependent.preimage hC).measurableSet

lemma thinProjectedRows_one_new {r k m : ℕ} (J : DVec m→L[ℝ] DVec k)
    (hJ : Function.Surjective J) {w : Fin r→DVec m}
    (hInd : LinearIndependent ℝ (fun i=>J (w i))) (hr : r<k) :
    ∀ᵐ x : DVec m ∂volume, LinearIndependent ℝ (fun i=>J ((Fin.cons x w : Fin (r+1)→DVec m) i)) := by
  let S := Submodule.span ℝ (range (fun i=>J (w i)))
  have hS : S≠⊤ := by
    have hfin : Module.finrank ℝ S=r := by
      unfold S
      rw [finrank_span_eq_card hInd,Fintype.card_fin]
    intro H
    rw [H,finrank_top,finrank_euclideanSpace_fin] at hfin
    omega
  let A := S.comap J.toLinearMap
  have hA : A≠⊤ := by
    intro H
    apply hS
    apply Submodule.eq_top_iff'.mpr
    intro y
    obtain ⟨x,rfl⟩ := hJ y
    have hx : x∈A := by rw [H]; trivial
    exact hx
  have hNull : ∀ᵐ x : DVec m ∂volume,x∉A := by
    rw [ae_iff]
    simp only [not_not,setOf_mem_eq]
    exact Measure.addHaar_submodule volume A hA
  filter_upwards [hNull] with x hx
  have H : (fun i : Fin (r+1)=>J ((Fin.cons x w : Fin (r+1)→DVec m) i))=Fin.cons (J x) (fun i=>J (w i)) := by
    funext i
    refine Fin.cases ?_ (fun j=>?_) i <;> simp
  rw [H]
  exact hInd.finCons (show J x∉S from hx)

/-- Actual a.e. full row rank after any surjective linear projection.
Precisely the finite-dimensional probability-null ingredient required
for simultaneous generic Haar intersections, not a symbolic determinant
assumption. Lebesgue product rows can later be replaced by any absolutely
continuous row distribution. -/
theorem thinProjectedRows_independent_ae {r k m : ℕ} (J : DVec m→L[ℝ] DVec k)
    (hJ : Function.Surjective J) (hr : r≤k) :
    ∀ᵐ w : Fin r→DVec m ∂Measure.pi (fun _ : Fin r=>(volume:Measure (DVec m))),
      LinearIndependent ℝ (fun i=>J (w i)) := by
  induction r with
  | zero =>
    filter_upwards with w
    exact linearIndependent_empty_type
  | succ r IH =>
    let μ : Measure (Fin r→DVec m) := Measure.pi (fun _ : Fin r=>(volume:Measure (DVec m)))
    have hTail := IH (by omega)
    have hInd : ∀ᵐ w ∂μ,∀ᵐ x : DVec m ∂volume,LinearIndependent ℝ (fun i=>J ((Fin.cons x w : Fin (r+1)→DVec m) i)) := by
      filter_upwards [hTail] with w hw
      exact thinProjectedRows_one_new J hJ hw (by omega)
    have hMeas : MeasurableSet {z : DVec m×(Fin r→DVec m)|LinearIndependent ℝ (fun i=>J ((Fin.cons z.1 z.2 : Fin (r+1)→DVec m) i))} := by
      have HC : Continuous (fun z : DVec m×(Fin r→DVec m)=>(Fin.cons z.1 z.2 : Fin (r+1)→DVec m)) := by
        apply continuous_pi
        intro i
        refine Fin.cases ?_ (fun j=>?_) i
        · exact continuous_fst
        · exact (continuous_apply j).comp continuous_snd
      exact (thinProjectedRows_measurableSet J).preimage HC.measurable
    have hProd : ∀ᵐ z : DVec m×(Fin r→DVec m) ∂(volume:Measure (DVec m)).prod μ,
        LinearIndependent ℝ (fun i=>J ((Fin.cons z.1 z.2 : Fin (r+1)→DVec m) i)) :=
      (Measure.ae_prod_iff_ae_ae hMeas).mpr ((Measure.ae_ae_comm hMeas).mpr hInd)
    have hMap := measurePreserving_piFinSuccAbove (fun _ : Fin (r+1)=>(volume:Measure (DVec m))) (0:Fin (r+1))
    have hMapEq := hMap.map_eq
    rw [← hMapEq] at hProd
    have hAE := ae_of_ae_map hMap.measurable.aemeasurable hProd
    filter_upwards [hAE] with w hw
    have H : (Fin.cons ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (r+1)=>DVec m) 0) w).1
        ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (r+1)=>DVec m) 0) w).2 : Fin (r+1)→DVec m)=w := by
      funext i
      refine Fin.cases ?_ (fun j=>?_) i <;> simp [MeasurableEquiv.piFinSuccAbove,Fin.succAbove_zero,Fin.tail]
    change LinearIndependent ℝ (fun i=>J ((Fin.cons ((MeasurableEquiv.piFinSuccAbove _ 0) w).1
        ((MeasurableEquiv.piFinSuccAbove _ 0) w).2 : Fin (r+1)→DVec m) i)) at hw
    rw [H] at hw
    exact hw

lemma thinOrthogonal_span_rows {r m : ℕ} (w : Fin r→DVec m) (y : DVec m) :
    y∈(Submodule.span ℝ (range w))ᗮ ↔ ∀ i,inner ℝ (w i) y=0 := by
  constructor
  · intro h i
    exact Submodule.inner_right_of_mem_orthogonal (Submodule.subset_span (mem_range_self i)) h
  · intro h
    have H : Submodule.span ℝ (range w)≤(Submodule.span ℝ {y})ᗮ := by
      apply Submodule.span_le.mpr
      rintro u ⟨i,rfl⟩
      exact Submodule.mem_orthogonal_singleton_iff_inner_left.mpr (h i)
    apply (Submodule.mem_orthogonal _ y).mpr
    intro u hu
    exact Submodule.mem_orthogonal_singleton_iff_inner_left.mp (H hu)

lemma thinFrame_adjoint_left_inverse {k m : ℕ} (L : DVec k→ₗᵢ[ℝ] DVec m) (x : DVec k) :
    ContinuousLinearMap.adjoint L.toContinuousLinearMap (L x)=x := by
  have h := (ContinuousLinearMap.norm_map_iff_adjoint_comp_self L.toContinuousLinearMap).mp L.norm_map
  exact congrArg (fun A : DVec k→L[ℝ] DVec k=>A x) h

/-- Exact intersection dimension and row-space orthogonal nullspace transfer
for a genuine a priori fixed k-plane. No general position assumption is
hidden: all it needs is linear independence of the projected rows. -/
theorem thinIntersection_dimension_of_rank {r k m : ℕ} (W : ActualGrassmannian k m)
    (w : Fin r→DVec m)
    (hInd : LinearIndependent ℝ (fun i=>ContinuousLinearMap.adjoint (actualPlaneFrame W).toContinuousLinearMap (w i))) :
    Module.finrank ℝ ↥(W.val ⊓ (Submodule.span ℝ (range w))ᗮ)=k-r := by
  let L := actualPlaneFrame W
  let J := ContinuousLinearMap.adjoint L.toContinuousLinearMap
  let P := Submodule.span ℝ (range (fun i=>J (w i)))
  have hD : Module.finrank ℝ Pᗮ=k-r := by
    have H := P.finrank_add_finrank_orthogonal
    rw [show Module.finrank ℝ P=r by unfold P; rw [finrank_span_eq_card hInd,Fintype.card_fin],
      finrank_euclideanSpace_fin] at H
    omega
  have hEq : Pᗮ.map L.toLinearMap=W.val ⊓ (Submodule.span ℝ (range w))ᗮ := by
    ext y
    constructor
    · rintro ⟨z,hz,rfl⟩
      refine ⟨?_,?_⟩
      · rw [← actualPlaneFrame_range W]
        exact ⟨z,rfl⟩
      · apply (thinOrthogonal_span_rows w _).mpr
        intro i
        have H := (thinOrthogonal_span_rows (fun i=>J (w i)) z).mp hz i
        rw [ContinuousLinearMap.adjoint_inner_left] at H
        exact H
    · rintro ⟨hW,hU⟩
      rw [← actualPlaneFrame_range W] at hW
      obtain ⟨z,rfl⟩ := hW
      refine ⟨z,?_,rfl⟩
      apply (thinOrthogonal_span_rows (fun i=>J (w i)) z).mpr
      intro i
      have H := (thinOrthogonal_span_rows w (L z)).mp hU i
      change inner ℝ (ContinuousLinearMap.adjoint L.toContinuousLinearMap (w i)) z=0
      rw [ContinuousLinearMap.adjoint_inner_left]
      exact H
  rw [← hEq]
  exact (LinearEquiv.finrank_eq (Pᗮ.equivMapOfInjective L.toLinearMap L.injective)).symm.trans hD

/-- Genuine simultaneously full-rank common intersection for every
fixed finite k-plane family. The random rows are Lebesgue product
variables; every absolutely continuous finite law inherits this full
measure event. In the paper r=k−1, every resulting intersection is a line. -/
theorem thinCommon_intersections_ae {r k m : ℕ} (hr : r≤k)
    (V : Finset (ActualGrassmannian k m)) :
    ∀ᵐ w : Fin r→DVec m ∂Measure.pi (fun _ : Fin r=>(volume:Measure (DVec m))),
      ∀ W∈V,Module.finrank ℝ ↥(W.val ⊓ (Submodule.span ℝ (range w))ᗮ)=k-r := by
  have hW (W : {W//W∈V}) :
      ∀ᵐ w : Fin r→DVec m ∂Measure.pi (fun _ : Fin r=>(volume:Measure (DVec m))),
      Module.finrank ℝ ↥(W.val.val ⊓ (Submodule.span ℝ (range w))ᗮ)=k-r := by
    let L := actualPlaneFrame W.val
    let J := ContinuousLinearMap.adjoint L.toContinuousLinearMap
    have hJ : Function.Surjective J := fun x=>⟨L x,thinFrame_adjoint_left_inverse L x⟩
    filter_upwards [thinProjectedRows_independent_ae J hJ hr] with w hw
    exact thinIntersection_dimension_of_rank W.val w hw
  filter_upwards [ae_all_iff.mpr hW] with w hw
  exact fun W hW=>hw ⟨W,hW⟩

def thinRandomRowsBall (r m : ℕ) : Set (Fin r→DVec m) :=
  Set.univ.pi (fun _=>ball (0:DVec m) 1)

def thinRandomRowsMeasure (r m : ℕ) : Measure (Fin r→DVec m) :=
  let μ := Measure.pi (fun _ : Fin r=>(volume:Measure (DVec m)))
  (μ (thinRandomRowsBall r m))⁻¹ • μ.restrict (thinRandomRowsBall r m)

lemma thinRandomRowsBall_mass (r m : ℕ) :
    Measure.pi (fun _ : Fin r=>(volume:Measure (DVec m))) (thinRandomRowsBall r m)=
      volume (ball (0:DVec m) 1)^r := by
  unfold thinRandomRowsBall
  rw [Measure.pi_pi]
  simp

instance thinRandomRowsMeasure_prob (r m : ℕ) : IsProbabilityMeasure (thinRandomRowsMeasure r m) := by
  constructor
  unfold thinRandomRowsMeasure
  rw [Measure.smul_apply,smul_eq_mul,Measure.restrict_apply MeasurableSet.univ,univ_inter,thinRandomRowsBall_mass]
  exact ENNReal.inv_mul_cancel (pow_ne_zero _ ((measure_ball_pos volume (0:DVec m) zero_lt_one).ne'))
    (ENNReal.pow_ne_top measure_ball_lt_top.ne)

theorem thinRandomRowsMeasure_ac (r m : ℕ) :
    thinRandomRowsMeasure r m≪Measure.pi (fun _ : Fin r=>(volume:Measure (DVec m))) := by
  intro s hs
  unfold thinRandomRowsMeasure
  rw [Measure.smul_apply,smul_eq_mul]
  have H := (Measure.restrict_le_self (s:=thinRandomRowsBall r m) (μ:=Measure.pi (fun _ : Fin r=>(volume:Measure (DVec m)))) ) s
  rw [hs] at H
  rw [le_zero_iff.mp H,mul_zero]

/-- The paper's common random subspace has the stated dimension and its
intersection with every actual fixed k-plane is a line almost surely,
under a rotationally natural normalized bounded product of full-volume
row balls. This is a genuine probability measure, not an unspecified
generic-position premise. Direction marginal law remains separate. -/
theorem thinRandomRows_common_line_ae {k m : ℕ} (hk : 1 ≤ k) (hm : k ≤ m)
    (V : Finset (ActualGrassmannian k m)) :
    ∀ᵐ w : Fin (k-1)→DVec m ∂thinRandomRowsMeasure (k-1) m,
      Module.finrank ℝ ↥((Submodule.span ℝ (range w))ᗮ)=m-k+1 ∧
      ∀ W∈V,Module.finrank ℝ ↥(W.val ⊓ (Submodule.span ℝ (range w))ᗮ)=1 := by
  have hR : k-1 ≤ m := by omega
  let J : DVec m→L[ℝ] DVec m := ContinuousLinearMap.id ℝ _
  have hJ : Function.Surjective J := fun x=>⟨x,rfl⟩
  apply (thinRandomRowsMeasure_ac (k-1) m).ae_le
  filter_upwards [thinProjectedRows_independent_ae J hJ hR,
    thinCommon_intersections_ae (r:=k-1) (by omega : k-1≤k) V] with w hw hW
  have hw' : LinearIndependent ℝ w := hw
  refine ⟨?_,?_⟩
  · have H := (Submodule.span ℝ (range w)).finrank_add_finrank_orthogonal
    rw [finrank_span_eq_card hw',Fintype.card_fin,finrank_euclideanSpace_fin] at H
    omega
  · intro W hWV
    have H := hW W hWV
    rw [show k-(k-1)=1 by omega] at H
    exact H

end
end R411

end

/-! ## R411.ThinUniformCapLaw -/

@[expose] public section
namespace R411
open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal
noncomputable section
set_option maxHeartbeats 1500000

lemma common_ball_mass_probability {X : Type*} [MetricSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {r : ℝ} {c d : ℝ≥0∞}
    (hμ : ∀ x,μ (ball x r)=c) (hν : ∀ x,ν (ball x r)=d) : c=d := by
  let F (x y : X) : ℝ≥0∞ := if dist x y<r then 1 else 0
  have hF : Measurable (Function.uncurry F) := Measurable.ite (measurableSet_lt measurable_dist measurable_const) measurable_const measurable_const
  have h1 (x : X) : (∫⁻ y,F x y ∂ν)=d := by
    have H : F x=(ball x r).indicator (1:X→ℝ≥0∞) := by
      funext y
      simp [F,Set.indicator,dist_comm]
    rw [H,lintegral_indicator_one measurableSet_ball,hν]
  have h2 (y : X) : (∫⁻ x,F x y ∂μ)=c := by
    have H : (fun x=>F x y)=(ball y r).indicator (1:X→ℝ≥0∞) := by
      funext x
      simp [F,Set.indicator,mem_ball]
    rw [H,lintegral_indicator_one measurableSet_ball,hμ]
  have H := lintegral_lintegral_swap (μ:=μ) (ν:=ν) hF.aemeasurable
  simp_rw [h1,h2,lintegral_const,measure_univ,mul_one] at H
  exact H.symm

/-- True quantitative uniqueness of cap-uniform probability measures on
a compact metric homogeneous space. Invariance under a transitive
isometry group implies the hypotheses on ball masses; no Haar uniqueness
theorem is required. A local smoothing comparison uses the SAME cap
radius and the two positive measures. -/
theorem unique_probability_constant_balls {X : Type*} [MetricSpace X] [CompactSpace X]
    [Nonempty X] [MeasurableSpace X] [BorelSpace X]
    (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : ∀ r>0,∃ c : ℝ≥0∞,∀ x,μ (ball x r)=c)
    (hν : ∀ r>0,∃ c : ℝ≥0∞,0<c ∧ ∀ x,ν (ball x r)=c) :
    μ=ν := by
  apply ext_of_forall_lintegral_eq_of_IsFiniteMeasure
  intro f
  have hC : UniformContinuous f := CompactSpace.uniformContinuous_of_continuous f.continuous
  have hM : Measurable (fun x=>(f x:ℝ≥0∞)) := f.continuous.measurable.coe_nnreal_ennreal
  have hDiff : ∀ ε : ℝ≥0,0<ε→(∫⁻ x,(f x:ℝ≥0∞) ∂μ)≤(∫⁻ y,(f y:ℝ≥0∞) ∂ν)+ε ∧
       (∫⁻ y,(f y:ℝ≥0∞) ∂ν)≤(∫⁻ x,(f x:ℝ≥0∞) ∂μ)+ε := by
    intro ε hε
    obtain ⟨r,hr,hR⟩ := Metric.uniformContinuous_iff.mp hC (ε:ℝ) (by exact_mod_cast hε)
    obtain ⟨c,hc⟩ := hμ r hr
    obtain ⟨d,hd,hdLaw⟩ := hν r hr
    have he := common_ball_mass_probability μ ν hc hdLaw
    subst d
    have hcTop : c≠⊤ := by
      rw [← hc (Classical.choice (inferInstance : Nonempty X))]
      exact measure_ne_top _ _
    have hc0 : c≠0 := hd.ne'
    let K (x y : X) : ℝ≥0∞ := if dist x y<r then 1 else 0
    have hK : Measurable (Function.uncurry K) := Measurable.ite (measurableSet_lt measurable_dist measurable_const) measurable_const measurable_const
    have hKrow (x : X) : (∫⁻ y,K x y ∂ν)=c := by
      have H : K x=(ball x r).indicator (1:X→ℝ≥0∞) := by funext y; simp [K,Set.indicator,dist_comm]
      rw [H,lintegral_indicator_one measurableSet_ball,hdLaw]
    have hKcol (y : X) : (∫⁻ x,K x y ∂μ)=c := by
      have H : (fun x=>K x y)=(ball y r).indicator (1:X→ℝ≥0∞) := by funext x; simp [K,Set.indicator,mem_ball]
      rw [H,lintegral_indicator_one measurableSet_ball,hc]
    have hL (x y : X) : K x y*(f x:ℝ≥0∞)≤K x y*((f y:ℝ≥0∞)+(ε:ℝ≥0∞)) ∧
        K x y*(f y:ℝ≥0∞)≤K x y*((f x:ℝ≥0∞)+(ε:ℝ≥0∞)) := by
      by_cases h : dist x y<r
      · have H := hR h
        have H' : |(f x:ℝ)-(f y:ℝ)|<ε := by exact H
        have H1 : f x≤f y+ε := by exact_mod_cast (show (f x:ℝ)≤(f y:ℝ)+ε by linarith [(abs_lt.mp H').2])
        have H2 : f y≤f x+ε := by exact_mod_cast (show (f y:ℝ)≤(f x:ℝ)+ε by linarith [(abs_lt.mp H').1])
        simp [K,h,← ENNReal.coe_add,H1,H2]
      · simp [K,h]
    have hAx (x : X) : (∫⁻ y,K x y*(f x:ℝ≥0∞) ∂ν)=c*(f x:ℝ≥0∞) := by
      rw [lintegral_mul_const' _ _ ENNReal.coe_ne_top,hKrow]
    have hAy (y : X) : (∫⁻ x,K x y*(f y:ℝ≥0∞) ∂μ)=c*(f y:ℝ≥0∞) := by
      rw [lintegral_mul_const' _ _ ENNReal.coe_ne_top,hKcol]
    have hBx (x : X) : (∫⁻ y,K x y*((f x:ℝ≥0∞)+(ε:ℝ≥0∞)) ∂ν)=c*((f x:ℝ≥0∞)+(ε:ℝ≥0∞)) := by
      rw [lintegral_mul_const' _ _ (ENNReal.add_ne_top.mpr ⟨ENNReal.coe_ne_top,ENNReal.coe_ne_top⟩),hKrow]
    have hBy (y : X) : (∫⁻ x,K x y*((f y:ℝ≥0∞)+(ε:ℝ≥0∞)) ∂μ)=c*((f y:ℝ≥0∞)+(ε:ℝ≥0∞)) := by
      rw [lintegral_mul_const' _ _ (ENNReal.add_ne_top.mpr ⟨ENNReal.coe_ne_top,ENNReal.coe_ne_top⟩),hKcol]
    have HA := lintegral_mono (μ:=μ) (fun x=>lintegral_mono (μ:=ν) (fun y=>(hL x y).1))
    rw [lintegral_congr hAx,lintegral_lintegral_swap (hK.mul ((hM.comp measurable_snd).add measurable_const)).aemeasurable,
      lintegral_congr hBy,lintegral_const_mul' _ _ hcTop,lintegral_const_mul' _ _ hcTop,
      lintegral_add_left hM,lintegral_const,measure_univ,mul_one] at HA
    have HB := lintegral_mono (μ:=ν) (fun y=>lintegral_mono (μ:=μ) (fun x=>(hL x y).2))
    rw [lintegral_congr hAy,lintegral_lintegral_swap ((hK.comp measurable_swap).mul ((hM.comp measurable_snd).add measurable_const)).aemeasurable,
      lintegral_congr hBx,lintegral_const_mul' _ _ hcTop,lintegral_const_mul' _ _ hcTop,
      lintegral_add_left hM,lintegral_const,measure_univ,mul_one] at HB
    exact ⟨(ENNReal.mul_le_mul_iff_right hc0 hcTop).mp HA,(ENNReal.mul_le_mul_iff_right hc0 hcTop).mp HB⟩
  exact le_antisymm (ENNReal.le_of_forall_pos_le_add (fun ε hε _=>(hDiff ε hε).1))
    (ENNReal.le_of_forall_pos_le_add (fun ε hε _=>(hDiff ε hε).2))

end
end R411

end

/-! ## R411.ThinMeasurableResidual -/

@[expose] public section
namespace R411
open MeasureTheory Set Filter
open scoped ENNReal RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 1200000

/-- Remove the component parallel to u (if u=0 the map is the identity).
The actual finite-dimensional construction is measurable and equivariant,
not an unspecified choice of a nullspace direction. -/
def thinRemoveProjection {m : ℕ} (u x : DVec m) : DVec m :=
  x-(inner ℝ u x/‖u‖^2)•u

lemma thinRemoveProjection_inner {m : ℕ} (u x : DVec m) : inner ℝ u (thinRemoveProjection u x)=0 := by
  by_cases h : u=0
  · simp [h,thinRemoveProjection]
  · have hu : ‖u‖^2≠0 := by positivity
    rw [thinRemoveProjection,inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq]
    rw [div_mul_cancel₀ _ hu,sub_self]

/-- Recursive residual after removing the span of a finite family of
vectors, without any division on a nonzero assumption. -/
def thinResidual {m : ℕ} : (r : ℕ)→(Fin r→DVec m)→DVec m→DVec m
  | 0,_,x=>x
  | r+1,w,x=>thinRemoveProjection (thinResidual r (Fin.tail w) (w 0)) (thinResidual r (Fin.tail w) x)

lemma thinResidual_measurable {m : ℕ} (r : ℕ) :
    Measurable (fun z : (Fin r→DVec m)×DVec m=>thinResidual r z.1 z.2) := by
  induction r with
  | zero => exact measurable_snd
  | succ r IH =>
    have hTail : Measurable (fun w : Fin (r+1)→DVec m=>Fin.tail w) :=
      measurable_pi_iff.mpr (fun i=>measurable_pi_apply (i.succ))
    have h1 : Measurable (fun z : (Fin (r+1)→DVec m)×DVec m=>thinResidual r (Fin.tail z.1) (z.1 0)) :=
      IH.comp ((hTail.comp measurable_fst).prodMk ((measurable_pi_apply 0).comp measurable_fst))
    have h2 : Measurable (fun z : (Fin (r+1)→DVec m)×DVec m=>thinResidual r (Fin.tail z.1) z.2) :=
      IH.comp ((hTail.comp measurable_fst).prodMk measurable_snd)
    change Measurable (fun z : (Fin (r+1)→DVec m)×DVec m=>
      thinRemoveProjection (thinResidual r (Fin.tail z.1) (z.1 0)) (thinResidual r (Fin.tail z.1) z.2))
    unfold thinRemoveProjection
    fun_prop

/-- Residual characterization: it is perpendicular to every original row,
and the part removed lies in their actual span. This covers dependent
or zero rows as well. -/
theorem thinResidual_characterization {m : ℕ} (r : ℕ) (w : Fin r→DVec m) (x : DVec m) :
    thinResidual r w x∈(Submodule.span ℝ (range w))ᗮ ∧ x-thinResidual r w x∈Submodule.span ℝ (range w) := by
  induction r generalizing x with
  | zero =>
    constructor
    · exact (thinOrthogonal_span_rows w x).mpr (fun i=>Fin.elim0 i)
    · simp [thinResidual]
  | succ r IH =>
    let S := Submodule.span ℝ (range w)
    let T := Submodule.span ℝ (range (Fin.tail w))
    let u := thinResidual r (Fin.tail w) (w 0)
    let z := thinResidual r (Fin.tail w) x
    have hu := IH (Fin.tail w) (w 0)
    have hz := IH (Fin.tail w) x
    have hT : T≤S := Submodule.span_mono (by rintro y ⟨i,rfl⟩; exact ⟨i.succ,rfl⟩)
    have huS : u∈S := by
      have H := S.sub_mem (Submodule.subset_span (mem_range_self 0)) (hT hu.2)
      simpa [u] using! H
    have huT : u∈Tᗮ := hu.1
    have hzT : z∈Tᗮ := hz.1
    let y := thinRemoveProjection u z
    have hyT : y∈Tᗮ := (Tᗮ).sub_mem hzT ((Tᗮ).smul_mem _ huT)
    have h0 : inner ℝ (w 0) y=0 := by
      have H := Submodule.inner_right_of_mem_orthogonal hu.2 hyT
      have H' := thinRemoveProjection_inner u z
      change inner ℝ u y=0 at H'
      have E : w 0=(w 0-u)+u := by abel
      rw [E,inner_add_left,H,H',zero_add]
    have hyS : y∈Sᗮ := by
      apply (thinOrthogonal_span_rows w y).mpr
      intro i
      refine Fin.cases h0 (fun j=>?_) i
      exact (thinOrthogonal_span_rows (Fin.tail w) y).mp hyT j
    have hRemoved : x-y∈S := by
      change x-(z-(inner ℝ u z/‖u‖^2)•u)∈S
      rw [sub_sub_eq_add_sub,add_comm,add_sub_assoc]
      exact S.add_mem (S.smul_mem _ huS) (hT hz.2)
    exact ⟨hyS,hRemoved⟩

lemma thinResidual_eq_zero_iff_span {m : ℕ} (r : ℕ) (w : Fin r→DVec m) (x : DVec m) :
    thinResidual r w x=0 ↔ x∈Submodule.span ℝ (range w) := by
  have H := thinResidual_characterization r w x
  constructor
  · intro h
    simpa [h] using! H.2
  · intro h
    have hY := (Submodule.span ℝ (range w)).sub_mem h H.2
    have hY' : thinResidual r w x∈Submodule.span ℝ (range w) := by
      simpa only [sub_sub_cancel] using! hY
    exact inner_self_eq_zero.mp (Submodule.inner_right_of_mem_orthogonal hY' H.1)

lemma thinRemoveProjection_equivariant {m n : ℕ} (L : DVec m→ₗᵢ[ℝ] DVec n) (u x : DVec m) :
    thinRemoveProjection (L u) (L x)=L (thinRemoveProjection u x) := by
  rw [thinRemoveProjection,thinRemoveProjection,L.inner_map_map,L.norm_map,map_sub,map_smul]

theorem thinResidual_equivariant {m n : ℕ} (L : DVec m→ₗᵢ[ℝ] DVec n)
    (r : ℕ) (w : Fin r→DVec m) (x : DVec m) :
    thinResidual r (fun i=>L (w i)) (L x)=L (thinResidual r w x) := by
  induction r generalizing x with
  | zero => rfl
  | succ r IH =>
    simp only [thinResidual]
    change thinRemoveProjection (thinResidual r (fun i=>L (Fin.tail w i)) (L (w 0)))
      (thinResidual r (fun i=>L (Fin.tail w i)) (L x))=_
    rw [IH,IH,thinRemoveProjection_equivariant]

end
end R411

end

/-! ## R411.ThinReflectionLaw -/

@[expose] public section
namespace R411
open MeasureTheory Set Filter Metric
open scoped ENNReal RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 1800000

def thinReflection {m : ℕ} (u : DVec m) : DVec m ≃ₗᵢ[ℝ] DVec m :=
  (Submodule.span ℝ {u})ᗮ.reflection

lemma thinReflection_formula {m : ℕ} (u x : DVec m) :
    thinReflection u x=x-(2*(inner ℝ u x/‖u‖^2))•u := by
  rw [thinReflection,Submodule.reflection_orthogonal_apply,Submodule.reflection_singleton_apply]
  rw [neg_sub]
  congr 1
  rw [← smul_smul]
  norm_cast

/-- Reflections act transitively on each genuine unit sphere. -/
lemma thinReflection_transitive {m : ℕ} (x y : DVec m) (hx : ‖x‖=1) (hy : ‖y‖=1) :
    thinReflection (x-y) x=y := by
  by_cases h : x=y
  · subst y
    simp [thinReflection_formula]
  have hp : 0<‖x-y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h)
  have H : 2*inner ℝ (x-y) x=‖x-y‖^2 := by
    rw [inner_sub_left,real_inner_self_eq_norm_sq,norm_sub_sq_real,hx,hy,real_inner_comm y x]
    ring
  rw [thinReflection_formula]
  have H' : 2*(inner ℝ (x-y) x/‖x-y‖^2)=1 := by
    rw [← mul_div_assoc,H,div_self (by positivity)]
  rw [H',one_smul,sub_sub_cancel]

lemma thinReflection_frame_adjoint {k m : ℕ} (L : DVec k→ₗᵢ[ℝ] DVec m)
    (u : DVec k) (x : DVec m) :
    ContinuousLinearMap.adjoint L.toContinuousLinearMap (thinReflection (L u) x)=
      thinReflection u (ContinuousLinearMap.adjoint L.toContinuousLinearMap x) := by
  let J := ContinuousLinearMap.adjoint L.toContinuousLinearMap
  change J (thinReflection (L u) x)=thinReflection u (J x)
  rw [thinReflection_formula,thinReflection_formula,map_sub,map_smul,thinFrame_adjoint_left_inverse,L.norm_map]
  have hI : inner ℝ (L u) x=inner ℝ u (J x) := by
    exact (ContinuousLinearMap.adjoint_inner_right L.toContinuousLinearMap u x).symm
  rw [hI]

/-- True measure preservation of simultaneous isometric rotation of every
row, for normalized product ball measure. -/
theorem thinRandomRows_rotation_preserving {r m : ℕ} (L : DVec m ≃ₗᵢ[ℝ] DVec m) :
    MeasurePreserving (fun w : Fin r→DVec m=>fun i=>L (w i)) (thinRandomRowsMeasure r m) (thinRandomRowsMeasure r m) := by
  let μ := Measure.pi (fun _ : Fin r=>(volume:Measure (DVec m)))
  let A := thinRandomRowsBall r m
  let R (w : Fin r→DVec m) := fun i=>L (w i)
  have hR : MeasurePreserving R μ μ := by
    exact measurePreserving_pi _ _ (fun _=>L.measurePreserving)
  have hA : MeasurableSet A := (measurableSet_pi countable_univ).mpr (Or.inl (fun _ _=>measurableSet_ball))
  have hpre : R ⁻¹' A=A := by
    ext z
    simp only [mem_preimage,A,thinRandomRowsBall,mem_univ_pi,mem_ball,dist_zero_right,R,L.norm_map]
  have hR' := hR.restrict_preimage hA
  rw [hpre] at hR'
  refine ⟨hR.measurable,?_⟩
  change Measure.map R ((μ A)⁻¹ • μ.restrict A)=(μ A)⁻¹ • μ.restrict A
  rw [Measure.map_smul,hR'.map_eq] <;> exact hR.measurable.aemeasurable

end
end R411

end

/-! ## R411.ThinSphereMarginal -/

@[expose] public section
namespace R411
open MeasureTheory Set Filter Metric
open scoped ENNReal RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 2000000

abbrev ThinSphere (k : ℕ) := sphere (0:DVec k) 1

lemma thinSphere_norm {k : ℕ} (x : ThinSphere k) : ‖(x:DVec k)‖=1 := by simpa using! x.property

instance thinSphere_compact (k : ℕ) : CompactSpace (ThinSphere k) :=
  isCompact_iff_compactSpace.mp (isCompact_sphere _ _)

def thinNormalize {k : ℕ} (base : ThinSphere k) (z : DVec k) : ThinSphere k :=
  if h : z=0 then base else ⟨‖z‖⁻¹•z,by
    rw [mem_sphere,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]⟩

lemma thinNormalize_val {k : ℕ} (base : ThinSphere k) (z : DVec k) (hz : z≠0) :
    (thinNormalize base z:DVec k)=‖z‖⁻¹•z := by rw [thinNormalize,dif_neg hz]

lemma thinNormalize_measurable {k : ℕ} (base : ThinSphere k) : Measurable (thinNormalize base) := by
  apply Measurable.subtype_mk
  have H : (fun z : DVec k=>(thinNormalize base z:DVec k)) = fun z=>if z=0 then (base:DVec k) else ‖z‖⁻¹•z := by
    funext z
    by_cases h : z=0 <;> simp [thinNormalize,h]
  change Measurable (fun z : DVec k=>(thinNormalize base z:DVec k))
  rw [H]
  exact Measurable.ite (measurableSet_singleton 0) measurable_const (measurable_norm.inv.smul measurable_id)

def thinSphereAction {k : ℕ} (L : DVec k ≃ₗᵢ[ℝ] DVec k) (x : ThinSphere k) : ThinSphere k :=
  ⟨L (x:DVec k),by rw [mem_sphere,dist_zero_right,L.norm_map,thinSphere_norm]⟩

lemma thinSphereAction_isometry {k : ℕ} (L : DVec k ≃ₗᵢ[ℝ] DVec k) :
    Isometry (thinSphereAction L) := by
  apply Isometry.of_dist_eq
  intro x y
  exact L.dist_map x.val y.val

lemma thinNormalize_equivariant {k : ℕ} (base : ThinSphere k) (L : DVec k ≃ₗᵢ[ℝ] DVec k)
    (x : DVec k) (hx : x≠0) :
    thinNormalize base (L x)=thinSphereAction L (thinNormalize base x) := by
  apply Subtype.ext
  have H : L x≠0 := fun h=>hx (L.injective (by simpa using! h))
  rw [thinNormalize_val base _ H]
  change ‖L x‖⁻¹•L x=L (thinNormalize base x:DVec k)
  rw [L.norm_map,thinNormalize_val base x hx,map_smul]

def thinBallProbability (m : ℕ) : Measure (DVec m) :=
  (volume (ball (0:DVec m) 1))⁻¹ • volume.restrict (ball 0 1)

instance thinBallProbability_prob (m : ℕ) : IsProbabilityMeasure (thinBallProbability m) := by
  constructor
  unfold thinBallProbability
  rw [Measure.smul_apply,smul_eq_mul,Measure.restrict_apply MeasurableSet.univ,univ_inter]
  exact ENNReal.inv_mul_cancel (measure_ball_pos volume _ zero_lt_one).ne' measure_ball_lt_top.ne

lemma thinBallProbability_ac (m : ℕ) : thinBallProbability m≪(volume:Measure (DVec m)) := by
  intro s hs
  unfold thinBallProbability
  rw [Measure.smul_apply,smul_eq_mul]
  have H := (Measure.restrict_le_self (s:=ball 0 1) (μ:=(volume:Measure (DVec m)))) s
  rw [hs] at H
  rw [le_zero_iff.mp H,mul_zero]

lemma thinBallProbability_preserving {m : ℕ} (L : DVec m ≃ₗᵢ[ℝ] DVec m) :
    MeasurePreserving L (thinBallProbability m) (thinBallProbability m) := by
  have H := L.measurePreserving.restrict_preimage (s:=ball (0:DVec m) 1) measurableSet_ball
  have hp : L ⁻¹' ball (0:DVec m) 1=ball 0 1 := by ext x; simp [mem_ball,dist_zero_right,L.norm_map]
  rw [hp] at H
  refine ⟨L.continuous.measurable,?_⟩
  unfold thinBallProbability
  rw [Measure.map_smul,H.map_eq] <;> exact L.continuous.measurable.aemeasurable

def thinSphereReference {k : ℕ} (base : ThinSphere k) : Measure (ThinSphere k) :=
  Measure.map (thinNormalize base) (thinBallProbability k)

instance thinSphereReference_prob {k : ℕ} (base : ThinSphere k) : IsProbabilityMeasure (thinSphereReference base) :=
  by unfold thinSphereReference; infer_instance

lemma thinNontrivial_of_sphere {k : ℕ} (base : ThinSphere k) : Nontrivial (DVec k) :=
  ⟨⟨base.val,0,fun h=>by have H := thinSphere_norm base; rw [h,norm_zero] at H; norm_num at H⟩⟩

lemma thinSphereReference_invariant {k : ℕ} (base : ThinSphere k) (L : DVec k ≃ₗᵢ[ℝ] DVec k) :
    Measure.map (thinSphereAction L) (thinSphereReference base)=thinSphereReference base := by
  letI := thinNontrivial_of_sphere base
  have hL := thinSphereAction_isometry L
  unfold thinSphereReference
  rw [Measure.map_map hL.continuous.measurable (thinNormalize_measurable base)]
  have hAE : (fun x=>thinSphereAction L (thinNormalize base x))=ᵐ[thinBallProbability k] (fun x=>thinNormalize base (L x)) := by
    have h0 : ∀ᵐ x : DVec k ∂volume,x≠0 := by
      rw [ae_iff]
      simpa using! (measure_singleton (0:DVec k) : volume ({0}:Set (DVec k))=0)
    filter_upwards [(thinBallProbability_ac k).ae_le h0] with x hx
    exact (thinNormalize_equivariant base L x hx).symm
  change Measure.map (fun x=>thinSphereAction L (thinNormalize base x)) (thinBallProbability k)=_
  rw [Measure.map_congr hAE]
  change Measure.map (thinNormalize base ∘ L) (thinBallProbability k)=_
  rw [← Measure.map_map (thinNormalize_measurable base) L.continuous.measurable,
    (thinBallProbability_preserving L).map_eq]

/-- Reflection-invariant sphere law gives exactly constant mass on each
radius's caps. -/
lemma thinSphere_invariant_constant_balls {k : ℕ} (μ : Measure (ThinSphere k))
    (hInv : ∀ u : DVec k,Measure.map (thinSphereAction (thinReflection u)) μ=μ)
    (x y : ThinSphere k) (r : ℝ) : μ (ball x r)=μ (ball y r) := by
  let L := thinReflection (x.val-y.val)
  have hXY : thinSphereAction L x=y := Subtype.ext (thinReflection_transitive x.val y.val (thinSphere_norm x) (thinSphere_norm y))
  have hIso := thinSphereAction_isometry L
  have hE : thinSphereAction L ⁻¹' ball y r=ball x r := by
    ext z
    rw [mem_preimage,mem_ball,mem_ball,← hXY,hIso.dist_eq]
  rw [← hE,← Measure.map_apply hIso.continuous.measurable measurableSet_ball,hInv]

lemma thinNormalize_continuousAt {k : ℕ} (base : ThinSphere k) {x : DVec k} (hx : x≠0) :
    ContinuousAt (thinNormalize base) x := by
  have H : (fun z : DVec k=> (thinNormalize base z:DVec k))=ᶠ[nhds x](fun z=>‖z‖⁻¹•z) := by
    filter_upwards [isOpen_ne.mem_nhds hx] with z hz
    exact thinNormalize_val base z hz
  have HC : ContinuousAt (fun z : DVec k=>(thinNormalize base z:DVec k)) x :=
    ((continuous_norm.continuousAt.inv₀ (norm_ne_zero_iff.mpr hx)).smul continuousAt_id).congr H.symm
  exact HC.codRestrict (fun z=>(thinNormalize base z).property)

lemma thinSphereReference_positive_balls {k : ℕ} (base x : ThinSphere k) {r : ℝ} (hr : 0<r) :
    0<thinSphereReference base (ball x r) := by
  let z : DVec k := (1/2:ℝ)•x.val
  have hZ : ‖z‖=1/2 := by simp [z,norm_smul,thinSphere_norm,Real.norm_eq_abs,abs_of_nonneg]
  have hz : z≠0 := by intro h; rw [h,norm_zero] at hZ; norm_num at hZ
  have hN : thinNormalize base z=x := by
    apply Subtype.ext
    rw [thinNormalize_val base z hz,hZ]
    unfold z
    rw [smul_smul]
    norm_num
  have hAt := thinNormalize_continuousAt base hz
  have H : thinNormalize base ⁻¹' ball x r∈nhds z := by
    apply hAt
    rw [hN]
    exact ball_mem_nhds _ hr
  have H' : ball (0:DVec k) 1∈nhds z := isOpen_ball.mem_nhds (by simp [mem_ball,hZ]; norm_num)
  obtain ⟨δ,hδ,hSub⟩ := Metric.mem_nhds_iff.mp (inter_mem H H')
  rw [thinSphereReference,Measure.map_apply (thinNormalize_measurable base) measurableSet_ball,thinBallProbability,
    Measure.smul_apply,smul_eq_mul,Measure.restrict_apply (measurableSet_ball.preimage (thinNormalize_measurable base))]
  exact ENNReal.mul_pos (ENNReal.inv_pos.mpr measure_ball_lt_top.ne).ne' ((measure_ball_pos volume z hδ).trans_le (measure_mono hSub)).ne'

/-- The normalized unit-ball direction law is the unique sphere law
invariant under all hyperplane reflections. -/
theorem thinSphere_eq_reference_of_reflections {k : ℕ} (base : ThinSphere k) (μ : Measure (ThinSphere k))
    [IsProbabilityMeasure μ]
    (hInv : ∀ u : DVec k, Measure.map (thinSphereAction (thinReflection u)) μ=μ) :
    μ=thinSphereReference base := by
  letI : Nonempty (ThinSphere k) := ⟨base⟩
  refine unique_probability_constant_balls μ (thinSphereReference base) ?_ ?_
  · intro r hr
    exact ⟨μ (ball base r),fun x=>thinSphere_invariant_constant_balls μ hInv x base r⟩
  · intro r hr
    exact ⟨thinSphereReference base (ball base r),thinSphereReference_positive_balls base base hr,
      fun x=>thinSphere_invariant_constant_balls (thinSphereReference base) (fun u=>thinSphereReference_invariant base _) x base r⟩

/-- Actual random intersection direction: use one extra row (the head),
project it perpendicular to the span of the projected remaining rows.
Its nonzero probability law is derived, not postulated. -/
def thinRandomWResidual {k m r : ℕ} (W : ActualGrassmannian k m) (w : Fin (r+1)→DVec m) : DVec k :=
  let J := ContinuousLinearMap.adjoint (actualPlaneFrame W).toContinuousLinearMap
  thinResidual r (fun i=>J (w i.succ)) (J (w 0))

def thinRandomWDirection {k m r : ℕ} (W : ActualGrassmannian k m) (base : ThinSphere k)
    (w : Fin (r+1)→DVec m) : ThinSphere k :=
  thinNormalize base (thinRandomWResidual W w)

lemma thinRandomWResidual_measurable {k m r : ℕ} (W : ActualGrassmannian k m) :
    Measurable (thinRandomWResidual (r:=r) W) := by
  let J := ContinuousLinearMap.adjoint (actualPlaneFrame W).toContinuousLinearMap
  have hTail : Measurable (fun w : Fin (r+1)→DVec m=>fun i : Fin r=>J (w i.succ)) :=
    measurable_pi_iff.mpr (fun i=>J.continuous.measurable.comp (measurable_pi_apply i.succ))
  have hHead : Measurable (fun w : Fin (r+1)→DVec m=>J (w 0)) := J.continuous.measurable.comp (measurable_pi_apply 0)
  exact (thinResidual_measurable r).comp (hTail.prodMk hHead)

lemma thinRandomWDirection_measurable {k m r : ℕ} (W : ActualGrassmannian k m) (base : ThinSphere k) :
    Measurable (thinRandomWDirection (r:=r) W base) := (thinNormalize_measurable base).comp (thinRandomWResidual_measurable W)

lemma thinRandomWResidual_nonzero_ae {k m r : ℕ} (W : ActualGrassmannian k m) (hr : r+1≤k) :
    ∀ᵐ w : Fin (r+1)→DVec m ∂thinRandomRowsMeasure (r+1) m,thinRandomWResidual W w≠0 := by
  let L := actualPlaneFrame W
  let J := ContinuousLinearMap.adjoint L.toContinuousLinearMap
  have hJ : Function.Surjective J := fun x=>⟨L x,thinFrame_adjoint_left_inverse L x⟩
  filter_upwards [(thinRandomRowsMeasure_ac (r+1) m).ae_le (thinProjectedRows_independent_ae J hJ hr)] with w hw
  have H := (linearIndependent_finSucc.mp hw).2
  change thinResidual r (fun i=>J (w i.succ)) (J (w 0))≠0
  exact fun h=>H ((thinResidual_eq_zero_iff_span r _ _).mp h)

lemma thinRandomWResidual_reflection {k m r : ℕ} (W : ActualGrassmannian k m) (u : DVec k)
    (w : Fin (r+1)→DVec m) :
    thinRandomWResidual W (fun i=>thinReflection (actualPlaneFrame W u) (w i))=
      thinReflection u (thinRandomWResidual W w) := by
  unfold thinRandomWResidual
  simp_rw [thinReflection_frame_adjoint]
  exact thinResidual_equivariant (thinReflection u).toLinearIsometry r _ _

/-- The actual random W-direction is invariant under every reflection
on W, by simultaneous ambient-row reflection and exact equivariance
of the measurable residual. Exceptional zero directions are null. -/
theorem thinRandomWDirection_invariant {k m r : ℕ} (W : ActualGrassmannian k m) (base : ThinSphere k)
    (hr : r+1≤k) (u : DVec k) :
    Measure.map (thinSphereAction (thinReflection u))
      (Measure.map (thinRandomWDirection W base) (thinRandomRowsMeasure (r+1) m))=
    Measure.map (thinRandomWDirection W base) (thinRandomRowsMeasure (r+1) m) := by
  let J := thinRandomWDirection (r:=r) W base
  let R (w : Fin (r+1)→DVec m) := fun i=>thinReflection (actualPlaneFrame W u) (w i)
  have hR := thinRandomRows_rotation_preserving (r:=r+1) (thinReflection (actualPlaneFrame W u))
  have hJ := thinRandomWDirection_measurable (r:=r) W base
  have hS := (thinSphereAction_isometry (thinReflection u)).continuous.measurable
  rw [Measure.map_map hS hJ]
  have hAE : (thinSphereAction (thinReflection u) ∘ J)=ᵐ[thinRandomRowsMeasure (r+1) m] (J ∘ R) := by
    filter_upwards [thinRandomWResidual_nonzero_ae W hr] with w hw
    change thinSphereAction (thinReflection u) (thinNormalize base (thinRandomWResidual W w)) =
      thinNormalize base (thinRandomWResidual W (R w))
    rw [show thinRandomWResidual W (R w)=thinReflection u (thinRandomWResidual W w) from thinRandomWResidual_reflection W u w]
    exact (thinNormalize_equivariant base (thinReflection u) _ hw).symm
  rw [Measure.map_congr hAE,← Measure.map_map hJ hR.measurable,hR.map_eq]

/-- Full actual marginal direction law for the common random row
construction. In particular r=k−1 yields true uniform unoriented lines
in every fixed W simultaneously (with the orientation selected by the
extra random row). This proves the rotational-invariance portion of the
paper's Haar argument without a nonconstructive Haar uniqueness premise. -/
theorem thinRandomWDirection_marginal {k m r : ℕ} (W : ActualGrassmannian k m) (base : ThinSphere k)
    (hr : r+1≤k) :
    Measure.map (thinRandomWDirection W base) (thinRandomRowsMeasure (r+1) m)=thinSphereReference base := by
  let μ := Measure.map (thinRandomWDirection W base) (thinRandomRowsMeasure (r+1) m)
  letI : IsProbabilityMeasure μ := by unfold μ; infer_instance
  exact thinSphere_eq_reference_of_reflections base μ (thinRandomWDirection_invariant W base hr)

end
end R411

end

/-! ## R411.ThinPolarProbability -/

@[expose] public section
namespace R411
open MeasureTheory Set Filter Metric
open scoped ENNReal Pointwise
noncomputable section
set_option maxHeartbeats 2200000

lemma thinNormalize_pos_smul {k : ℕ} (base : ThinSphere k) {t : ℝ} (ht : 0<t) (z : DVec k) :
    thinNormalize base (t•z)=thinNormalize base z := by
  by_cases hz : z=0
  · simp [hz]
  · have htz : t•z≠0 := smul_ne_zero ht.ne' hz
    apply Subtype.ext
    rw [thinNormalize_val base _ htz,thinNormalize_val base _ hz,norm_smul,Real.norm_eq_abs,abs_of_pos ht,smul_smul]
    congr 1
    field_simp [ht.ne',norm_ne_zero_iff.mpr hz]

def thinRadiusDirectionLaw {k : ℕ} (base : ThinSphere k) : Measure (ℝ×ThinSphere k) :=
  Measure.map (fun z : DVec k=>(‖z‖,thinNormalize base z)) (thinBallProbability k)

instance thinRadiusDirectionLaw_prob {k : ℕ} (base : ThinSphere k) : IsProbabilityMeasure (thinRadiusDirectionLaw base) :=
  by unfold thinRadiusDirectionLaw; infer_instance

def thinRadiusCDF (k : ℕ) (t : ℝ) : ℝ≥0∞ := ENNReal.ofReal ((max 0 (min 1 t))^k)

lemma thinRadiusDirectionLaw_rectangle {k : ℕ} (base : ThinSphere k) (t : ℝ)
    {A : Set (ThinSphere k)} (hA : MeasurableSet A) :
    thinRadiusDirectionLaw base (Iic t ×ˢ A)=thinRadiusCDF k t*thinSphereReference base A := by
  have hk : 0<k := by
    by_contra! H
    haveI : Subsingleton (DVec k) := by
      have h : k=0 := by omega
      subst k
      infer_instance
    have H' := thinSphere_norm base
    rw [Subsingleton.elim base.val 0,norm_zero] at H'
    norm_num at H'
  letI := thinNontrivial_of_sphere base
  let C := thinNormalize base ⁻¹' A
  have hC : MeasurableSet C := (thinNormalize_measurable base) hA
  have Hmass : thinSphereReference base A=(volume (ball (0:DVec k) 1))⁻¹*volume (C∩ball 0 1) := by
    rw [thinSphereReference,Measure.map_apply (thinNormalize_measurable base) hA,thinBallProbability,
      Measure.smul_apply,smul_eq_mul,Measure.restrict_apply hC]
  have Hjoint : thinRadiusDirectionLaw base (Iic t ×ˢ A)=
      thinBallProbability k (closedBall 0 t∩C) := by
    unfold thinRadiusDirectionLaw
    rw [Measure.map_apply (measurable_norm.prodMk (thinNormalize_measurable base)) (measurableSet_Iic.prod hA)]
    congr 1
    ext z
    simp [mem_preimage,C,mem_closedBall,dist_zero_right]
  rw [Hjoint,Hmass]
  by_cases ht : t≤0
  · rw [thinRadiusCDF,max_eq_left ((min_le_right _ _).trans ht),zero_pow hk.ne',ENNReal.ofReal_zero,zero_mul]
    have hsub : closedBall (0:DVec k) t∩C⊆{0} := by
      rintro z ⟨hz,_⟩
      have HH : ‖z‖≤0 := by rw [mem_closedBall,dist_zero_right] at hz; exact hz.trans ht
      exact mem_singleton_iff.mpr (norm_eq_zero.mp (le_antisymm HH (norm_nonneg _)))
    exact le_antisymm ((measure_mono hsub).trans (by
      have H := thinBallProbability_ac k (show volume ({0}:Set (DVec k))=0 from measure_singleton _)
      rw [H])) (zero_le)
  have ht' : 0<t := lt_of_not_ge ht
  by_cases h1 : 1≤t
  · have H : (closedBall (0:DVec k) t∩C)∩ball 0 1=C∩ball 0 1 := by
      ext z
      constructor
      · rintro ⟨⟨hz,hc⟩,hb⟩; exact ⟨hc,hb⟩
      · rintro ⟨hc,hb⟩
        exact ⟨⟨ball_subset_closedBall.trans (closedBall_subset_closedBall h1) hb,hc⟩,hb⟩
    rw [thinRadiusCDF,min_eq_left h1,max_eq_right zero_le_one,one_pow,ENNReal.ofReal_one,one_mul,
      thinBallProbability,Measure.smul_apply,smul_eq_mul,Measure.restrict_apply (measurableSet_closedBall.inter hC),H]
  have h1' : t<1 := lt_of_not_ge h1
  have hNull : thinBallProbability k (sphere (0:DVec k) t)=0 :=
    thinBallProbability_ac k (Measure.addHaar_sphere volume 0 t)
  have hAE : (closedBall (0:DVec k) t∩C : Set (DVec k))=ᵐ[thinBallProbability k] (ball 0 t∩C : Set (DVec k)) := by
    have hh : ∀ᵐ z : DVec k ∂thinBallProbability k,z∉sphere 0 t := by rw [ae_iff]; simp only [not_not]; exact hNull
    filter_upwards [hh] with z hz
    change (z∈closedBall 0 t ∧ z∈C) ↔ (z∈ball 0 t ∧ z∈C)
    simp only [mem_closedBall,mem_ball,dist_zero_right] at *
    have hne : ‖z‖≠t := by simpa using! hz
    rw [le_iff_lt_or_eq,or_iff_left hne]
  rw [measure_congr hAE,thinBallProbability,Measure.smul_apply,smul_eq_mul,
    Measure.restrict_apply (measurableSet_ball.inter hC)]
  have H : (ball (0:DVec k) t∩C)∩ball 0 1=ball 0 t∩C :=
    inter_eq_left.mpr (Set.inter_subset_left.trans (ball_subset_ball h1'.le))
  have hScale : ball (0:DVec k) t∩C=t • (ball (0:DVec k) 1∩C) := by
    ext z
    rw [mem_smul_set_iff_inv_smul_mem₀ ht'.ne']
    simp only [mem_inter_iff,mem_ball,dist_zero_right,C,mem_preimage]
    rw [thinNormalize_pos_smul base (inv_pos.mpr ht'),norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr ht'),
      inv_mul_lt_iff₀ ht',mul_one]
  rw [H,hScale,Measure.addHaar_smul_of_nonneg volume ht'.le,finrank_euclideanSpace_fin,
    thinRadiusCDF,min_eq_right h1'.le,max_eq_right ht'.le]
  rw [inter_comm (ball (0:DVec k) 1) C]
  ac_rfl

def thinRadiusDensity (k : ℕ) (t : ℝ) := ENNReal.ofReal ((k:ℝ)*t^(k-1))

def thinRadiusLaw (k : ℕ) : Measure ℝ :=
  (volume.restrict (Ioo 0 1)).withDensity (thinRadiusDensity k)

lemma thinRadiusDensity_Ioc {k : ℕ} (hk : 0<k) {b : ℝ} (hb : 0≤b) :
    (∫⁻ t in Ioc 0 b,thinRadiusDensity k t)=ENNReal.ofReal (b^k) := by
  unfold thinRadiusDensity
  have hIntegrable : IntegrableOn (fun t : ℝ=>(k:ℝ)*t^(k-1)) (Ioc 0 b) :=
    (continuous_const.mul (continuous_id.pow (k-1))).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  rw [← ofReal_integral_eq_lintegral_ofReal hIntegrable]
  · rw [← intervalIntegral.integral_of_le hb,intervalIntegral.integral_const_mul,integral_pow]
    congr 1
    have hk' : 1≤k := by omega
    rw [show k-1+1=k by omega,Nat.cast_sub hk']
    simp [zero_pow hk.ne',show (k:ℝ)≠0 by positivity]
    field_simp
  · filter_upwards [self_mem_ae_restrict (measurableSet_Ioc : MeasurableSet (Ioc (0:ℝ) b))] with t ht
    exact mul_nonneg (by positivity) (pow_nonneg ht.1.le _)

lemma thinRadiusLaw_Iic {k : ℕ} (hk : 0<k) (t : ℝ) :
    thinRadiusLaw k (Iic t)=thinRadiusCDF k t := by
  unfold thinRadiusLaw thinRadiusCDF
  rw [withDensity_apply _ measurableSet_Iic,Measure.restrict_restrict measurableSet_Iic]
  by_cases ht : t≤0
  · rw [show Iic t∩Ioo (0:ℝ) 1=∅ by ext z; simp only [mem_inter_iff,mem_Iic,mem_Ioo,mem_empty_iff_false]; exact ⟨fun h=>not_lt_of_ge (h.1.trans ht) h.2.1,False.elim⟩,
      Measure.restrict_empty,lintegral_zero_measure,max_eq_left ((min_le_right _ _).trans ht),zero_pow hk.ne',ENNReal.ofReal_zero]
  have ht' : 0<t := lt_of_not_ge ht
  by_cases h1 : 1≤t
  · rw [show Iic t∩Ioo (0:ℝ) 1=Ioo 0 1 from inter_eq_right.mpr (fun z hz=>hz.2.le.trans h1),
      Measure.restrict_congr_set (Ioo_ae_eq_Ioc (μ:=(volume:Measure ℝ))),thinRadiusDensity_Ioc hk (by norm_num),
      min_eq_left h1,max_eq_right zero_le_one]
  have h1' : t<1 := lt_of_not_ge h1
  rw [show Iic t∩Ioo (0:ℝ) 1=Ioc 0 t by
    ext z; simp only [mem_inter_iff,mem_Iic,mem_Ioo,mem_Ioc]
    exact ⟨fun h=>⟨h.2.1,h.1⟩,fun h=>⟨h.2,h.1,h.2.trans_lt h1'⟩⟩,
    thinRadiusDensity_Ioc hk ht'.le,min_eq_right h1'.le,max_eq_right ht'.le]

lemma thinRadiusLaw_prob {k : ℕ} (hk : 0<k) : IsProbabilityMeasure (thinRadiusLaw k) := by
  constructor
  unfold thinRadiusLaw
  rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    Measure.restrict_congr_set (Ioo_ae_eq_Ioc (μ:=volume)),thinRadiusDensity_Ioc hk (by norm_num)]
  simp

lemma thinRadiusLaw_le_uniform (k : ℕ) : thinRadiusLaw k≤(k:ℝ≥0∞) • volume.restrict (Icc 0 1) := by
  apply Measure.le_iff.mpr
  intro A hA
  unfold thinRadiusLaw
  rw [withDensity_apply _ hA,Measure.restrict_restrict hA,Measure.smul_apply,smul_eq_mul,
    Measure.restrict_apply hA]
  have hB : (∫⁻ t in A∩Ioo (0:ℝ) 1,thinRadiusDensity k t)≤∫⁻ _ in A∩Ioo (0:ℝ) 1,(k:ℝ≥0∞) := by
    apply lintegral_mono_ae
    filter_upwards [self_mem_ae_restrict (hA.inter measurableSet_Ioo)] with t ht
    unfold thinRadiusDensity
    rw [← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal (by nlinarith [pow_le_one₀ (n:=k-1) ht.2.1.le ht.2.2.le])
  refine hB.trans ?_
  rw [lintegral_const,Measure.restrict_apply MeasurableSet.univ,univ_inter]
  exact mul_le_mul_right (measure_mono (inter_subset_inter_right _ Ioo_subset_Icc_self)) _

/-- Actual product probability law of radius and direction in the
uniform unit Euclidean ball. All Borel sets, not merely continuous
functions: compare radial distribution functions for each spherical
Borel set and use product measure uniqueness. -/
theorem thinRadiusDirectionLaw_product {k : ℕ} (base : ThinSphere k) :
    thinRadiusDirectionLaw base=(thinRadiusLaw k).prod (thinSphereReference base) := by
  have hk : 0<k := by
    by_contra! H
    haveI : Subsingleton (DVec k) := by
      have h : k=0 := by omega
      subst k
      infer_instance
    have H' := thinSphere_norm base
    rw [Subsingleton.elim base.val 0,norm_zero] at H'
    norm_num at H'
  letI := thinRadiusLaw_prob hk
  symm
  apply Measure.prod_eq
  intro B A hB hA
  let μ := thinRadiusDirectionLaw base
  let F : ℝ×ThinSphere k→ℝ := Prod.fst
  let ν := Measure.map F (μ.restrict (univ×ˢ A))
  let muA := thinSphereReference base A • thinRadiusLaw k
  have hF : Measurable F := measurable_fst
  have hRect (D : Set ℝ) (hD : MeasurableSet D) : ν D=μ (D×ˢ A) := by
    rw [show ν=Measure.map F (μ.restrict (univ×ˢ A)) from rfl,Measure.map_apply hF hD,
      Measure.restrict_apply (hF hD)]
    congr 1
    ext z; simp [F]
  have hν : ν=muA := by
    apply Measure.ext_of_Iic
    intro t
    rw [hRect _ measurableSet_Iic,show μ=thinRadiusDirectionLaw base from rfl,thinRadiusDirectionLaw_rectangle base t hA,
      show muA=thinSphereReference base A • thinRadiusLaw k from rfl,Measure.smul_apply,smul_eq_mul,thinRadiusLaw_Iic hk,mul_comm]
  change μ (B×ˢ A)=_
  rw [← hRect B hB,hν]
  simp [muA,Measure.smul_apply,smul_eq_mul,mul_comm]

lemma thinSphere_reconstruction {k : ℕ} (base : ThinSphere k) (x : DVec k) :
    ‖x‖•(thinNormalize base x:DVec k)=x := by
  by_cases hx : x=0
  · simp [hx]
  · rw [thinNormalize_val base x hx,smul_smul,mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx),one_smul]

lemma thinBallProbability_polar {k : ℕ} (base : ThinSphere k) :
    thinBallProbability k=Measure.map (fun z : ℝ×ThinSphere k=>z.1•(z.2:DVec k))
      ((thinRadiusLaw k).prod (thinSphereReference base)) := by
  rw [← thinRadiusDirectionLaw_product base,thinRadiusDirectionLaw,Measure.map_map (by fun_prop)
    (measurable_norm.prodMk (thinNormalize_measurable base))]
  have H : (fun z : ℝ×ThinSphere k=>z.1•(z.2:DVec k)) ∘ (fun z : DVec k=>(‖z‖,thinNormalize base z))=id :=
    funext (thinSphere_reconstruction base)
  rw [H,Measure.map_id]

lemma thinRadius_prod_le {k : ℕ} (base : ThinSphere k) :
    (thinRadiusLaw k).prod (thinSphereReference base) ≤
      (k:ℝ≥0∞) • ((volume.restrict (Icc 0 1)).prod (thinSphereReference base)) := by
  rw [← Measure.prod_smul_left]
  apply Measure.le_iff.mpr
  intro S hS
  rw [Measure.prod_apply hS,Measure.prod_apply hS]
  exact lintegral_mono' (thinRadiusLaw_le_uniform k) (fun _=>le_rfl)

lemma thinBallProbability_polar_le {k : ℕ} (base : ThinSphere k) :
    thinBallProbability k≤(k:ℝ≥0∞) • Measure.map (fun z : ℝ×ThinSphere k=>z.1•(z.2:DVec k))
      ((volume.restrict (Icc 0 1)).prod (thinSphereReference base)) := by
  rw [thinBallProbability_polar base,← Measure.map_smul]
  · exact Measure.map_mono (thinRadius_prod_le base) (by fun_prop)
  · exact (show Measurable (fun z : ℝ×ThinSphere k => z.1 • (z.2:DVec k)) by fun_prop).aemeasurable

lemma thinLineInterval_unit_split :
    lineIntervalProbability 1=(2:ℝ≥0∞)⁻¹ • ((volume.restrict (Icc (0:ℝ) 1))+
      Measure.map Neg.neg (volume.restrict (Icc (0:ℝ) 1))) := by
  have hN : Measure.map Neg.neg (volume.restrict (Icc (0:ℝ) 1))=volume.restrict (Icc (-1) 0) := by
    have H := (Measure.measurePreserving_neg (volume:Measure ℝ)).restrict_preimage (s:=Icc (-1:ℝ) 0) measurableSet_Icc
    rw [show Neg.neg ⁻¹' Icc (-1:ℝ) 0=Icc 0 1 by ext t; simp] at H
    exact H.map_eq
  rw [hN,lineIntervalProbability,show ENNReal.ofReal (1/(2*(1:ℝ)))=(2:ℝ≥0∞)⁻¹ by rw [ENNReal.ofReal_div_of_pos (by positivity)]; norm_num [one_div]]
  congr 1
  rw [← Measure.restrict_union₀ (show AEDisjoint volume (Icc (0:ℝ) 1) (Icc (-1) 0) from by
    unfold AEDisjoint
    have H : Icc (0:ℝ) 1∩Icc (-1) 0={0} := by ext t; simp; constructor <;> intro h <;> aesop (add safe forward le_antisymm)
    rw [H,measure_singleton]) measurableSet_Icc.nullMeasurableSet]
  congr 1
  ext t
  simp
  constructor
  · intro h
    by_cases ht : 0≤t <;> [exact Or.inl ⟨ht,h.2⟩; exact Or.inr ⟨h.1,le_of_lt (not_le.mp ht)⟩]
  · rintro (h|h) <;> constructor <;> linarith [h.1,h.2]

/-- For a reflection-invariant direction probability, radial uniform
[0,1] and signed uniform [-1,1] induce the same actual vector law. -/
lemma thinPositiveRadius_eq_signed {k : ℕ} (base : ThinSphere k) :
    Measure.map (fun z : ℝ×ThinSphere k=>z.1•(z.2:DVec k)) ((volume.restrict (Icc 0 1)).prod (thinSphereReference base))=
      Measure.map (fun z : ℝ×ThinSphere k=> -z.1•(z.2:DVec k)) ((lineIntervalProbability 1).prod (thinSphereReference base)) := by
  let σ := thinSphereReference base
  let μ := volume.restrict (Icc (0:ℝ) 1)
  let F (z : ℝ×ThinSphere k) := z.1•(z.2:DVec k)
  let G (z : ℝ×ThinSphere k) := -z.1•(z.2:DVec k)
  let N := thinSphereAction ((LinearIsometryEquiv.neg ℝ : DVec k ≃ₗᵢ[ℝ] DVec k))
  have hN : Measure.map N σ=σ := thinSphereReference_invariant base _
  have hNM : Measurable N := (thinSphereAction_isometry _).continuous.measurable
  have hF : Measurable F := by fun_prop
  have hG : Measurable G := by fun_prop
  have hMF : Measure.map G (μ.prod σ)=Measure.map F (μ.prod σ) := by
    have H := Measure.map_prod_map μ σ measurable_id hNM
    rw [Measure.map_id,hN] at H
    rw [H,Measure.map_map hG (measurable_id.prodMap hNM)]
    have He : G ∘ Prod.map id N=F := by
      funext z
      change -(z.1)•(-(z.2:DVec k))=_
      simp [F]
    rw [He,← H]
  have hMG : Measure.map G ((Measure.map Neg.neg μ).prod σ)=Measure.map F (μ.prod σ) := by
    have H := Measure.map_prod_map μ σ measurable_neg measurable_id
    rw [Measure.map_id] at H
    rw [H,Measure.map_map hG (measurable_neg.prodMap measurable_id)]
    have He : G ∘ Prod.map Neg.neg id=F := by funext z; simp [G,F]
    rw [He]
  change Measure.map F (μ.prod σ)=Measure.map G ((lineIntervalProbability 1).prod σ)
  rw [thinLineInterval_unit_split,Measure.prod_smul_left,Measure.add_prod,Measure.map_smul,Measure.map_add _ _ hG,hMF,hMG] <;> try exact hG.aemeasurable
  rw [← two_smul ℝ≥0∞,smul_smul,ENNReal.inv_mul_cancel (by norm_num) (by norm_num),one_smul]

/-- Exact unit-radius polar domination by the actual signed line
probability and uniform sphere direction. This is the measure-level
version of the original paper's polar k factor. -/
theorem thinBallProbability_signed_le {k : ℕ} (base : ThinSphere k) :
    thinBallProbability k≤(k:ℝ≥0∞) •
      Measure.map (fun z : ℝ×ThinSphere k=> -z.1•(z.2:DVec k))
        ((lineIntervalProbability 1).prod (thinSphereReference base)) := by
  rw [← thinPositiveRadius_eq_signed base]
  exact thinBallProbability_polar_le base

lemma thinBallProbability_scale {k : ℕ} {r : ℝ} (hr : 0<r) :
    Measure.map (fun z : DVec k=>r•z) (thinBallProbability k)=
      (volume (ball (0:DVec k) r))⁻¹ • volume.restrict (ball 0 r) := by
  ext S hS
  rw [thinBallProbability,Measure.map_apply (measurable_const_smul r) hS,
    Measure.smul_apply,smul_eq_mul,Measure.restrict_apply (hS.preimage (measurable_const_smul r)),
    Measure.smul_apply,smul_eq_mul,Measure.restrict_apply hS]
  have hE : ((fun z : DVec k=>r•z) ⁻¹' S)∩ball 0 1=
      (fun z : DVec k=>r•z) ⁻¹' (S∩ball 0 r) := by
    ext z
    simp only [mem_inter_iff,mem_preimage,mem_ball,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos hr]
    rw [mul_lt_iff_lt_one_right hr]
  rw [hE,Measure.addHaar_preimage_smul volume hr.ne',finrank_euclideanSpace_fin,
    abs_of_nonneg (by positivity),Measure.addHaar_ball_of_pos volume 0 hr,finrank_euclideanSpace_fin,
    ENNReal.mul_inv (Or.inl (by positivity)) (Or.inl ENNReal.ofReal_ne_top),
    ENNReal.ofReal_inv_of_pos (by positivity)]
  ac_rfl

lemma lineIntervalProbability_scale {r : ℝ} (hr : 0<r) :
    Measure.map (fun t : ℝ=>r*t) (lineIntervalProbability 1)=lineIntervalProbability r := by
  ext S hS
  have hm : Measurable (fun t : ℝ=>r*t) := measurable_const.mul measurable_id
  rw [Measure.map_apply hm hS,lineIntervalProbability,lineIntervalProbability,
    Measure.smul_apply,smul_eq_mul,Measure.restrict_apply (hS.preimage hm),
    Measure.smul_apply,smul_eq_mul,Measure.restrict_apply hS]
  have hE : ((fun t : ℝ=>r*t) ⁻¹' S)∩Icc (-1) 1=(fun t : ℝ=>r•t) ⁻¹' (S∩Icc (-r) r) := by
    ext t
    simp only [mem_inter_iff,mem_preimage,mem_Icc,smul_eq_mul]
    constructor
    · rintro ⟨hS',h1,h2⟩
      refine ⟨hS',?_,?_⟩ <;> nlinarith [mul_le_mul_of_nonneg_left h1 hr.le,mul_le_mul_of_nonneg_left h2 hr.le]
    · rintro ⟨hS',h1,h2⟩
      refine ⟨hS',?_,?_⟩
      · exact le_of_mul_le_mul_left (by simpa using! h1) hr
      · exact le_of_mul_le_mul_left (by simpa using! h2) hr
  rw [hE,Measure.addHaar_preimage_smul volume hr.ne',Module.finrank_self, pow_one,abs_of_nonneg (by positivity),
    ← mul_assoc,← ENNReal.ofReal_mul (by positivity)]
  congr 2
  field_simp [hr.ne']

/-- Actual arbitrary-radius normalized disk measure is dominated by the
signed line parameter with the proven uniform sphere direction law.
No external polar-coordinate theorem is used. -/
theorem thinDiskProbability_polar_signed {k m : ℕ} (W : ActualGrassmannian k m) (base : ThinSphere k)
    {r : ℝ} (hr : 0<r) :
    thinDiskProbability W r≤(k:ℝ≥0∞) • Measure.map
      (fun z : ℝ×ThinSphere k=> -z.1•actualPlaneFrame W z.2.val)
      ((lineIntervalProbability r).prod (thinSphereReference base)) := by
  let L := actualPlaneFrame W
  let R (z : DVec k) := r•z
  let F (z : ℝ×ThinSphere k) : DVec k := -z.1•z.2.val
  let G (z : ℝ×ThinSphere k) : DVec m := -z.1•L z.2.val
  have hmR : Measurable R := measurable_const_smul r
  have hmL : Measurable L := L.continuous.measurable
  have hmF : Measurable F := by fun_prop
  have hmG : Measurable G := by fun_prop
  have H := Measure.map_mono (thinBallProbability_signed_le base) hmR
  rw [Measure.map_smul _ hmR.aemeasurable,thinBallProbability_scale hr] at H
  have H' := Measure.map_mono H hmL
  rw [Measure.map_map hmR hmF,Measure.map_smul (k:ℝ≥0∞) hmL.aemeasurable,
    Measure.map_map hmL (hmR.comp hmF),
    Measure.map_smul ((volume (ball (0:DVec k) r))⁻¹) hmL.aemeasurable] at H'
  unfold thinDiskProbability
  rw [Measure.map_smul _ hmL.aemeasurable]
  letI : IsFiniteMeasure (lineIntervalProbability 1) := ⟨by
    rw [lineIntervalProbability,Measure.smul_apply,smul_eq_mul,Measure.restrict_apply MeasurableSet.univ,univ_inter,Real.volume_Icc]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top⟩
  have hmS : Measurable (fun t : ℝ=>r*t) := measurable_const.mul measurable_id
  change (volume (ball (0:DVec k) r))⁻¹ • Measure.map L (volume.restrict (ball 0 r))≤
    (k:ℝ≥0∞) • Measure.map G ((lineIntervalProbability r).prod (thinSphereReference base))
  rw [← lineIntervalProbability_scale hr,← Measure.map_id (μ:=thinSphereReference base),
    Measure.map_prod_map _ _ hmS measurable_id,Measure.map_map hmG (hmS.prodMap measurable_id)]
  have He : G ∘ Prod.map (fun t : ℝ=>r*t) id = L ∘ R ∘ F := by
    funext z
    change -(r*z.1)•L z.2.val=L (r•(-z.1•z.2.val))
    rw [map_smul,map_smul,smul_smul]
    congr 1
    ring
  rw [He]
  exact H'

end
end R411

end

/-! ## R411.ThinCommonSlicingProof -/

@[expose] public section
namespace R411
open MeasureTheory Set Filter Metric
open scoped ENNReal RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 2500000

def thinSphereBase (k : ℕ) (hk : 0<k) : ThinSphere k :=
  ⟨EuclideanSpace.single ⟨0,hk⟩ (1:ℝ),by simp [mem_sphere,dist_zero_right,PiLp.norm_single]⟩

def thinRowsGood {k m r : ℕ} (V : Finset (ActualGrassmannian k m)) (w : Fin (r+1)→DVec m) : Prop :=
  LinearIndependent ℝ w ∧
    ∀ j : {W//W∈V},LinearIndependent ℝ (fun i=>ContinuousLinearMap.adjoint (actualPlaneFrame j.val).toContinuousLinearMap (w i))

lemma thinRowsGood_measurableSet {k m r : ℕ} (V : Finset (ActualGrassmannian k m)) :
    MeasurableSet {w : Fin (r+1)→DVec m|thinRowsGood V w} := by
  have H : {w : Fin (r+1)→DVec m|thinRowsGood V w} =
      {w|LinearIndependent ℝ w} ∩ ⋂ j : {W//W∈V},
        {w|LinearIndependent ℝ (fun i=>ContinuousLinearMap.adjoint (actualPlaneFrame j.val).toContinuousLinearMap (w i))} := by
    ext w; simp [thinRowsGood]
  rw [H]
  exact isOpen_setOf_linearIndependent.measurableSet.inter (MeasurableSet.iInter (fun j=>thinProjectedRows_measurableSet _))

theorem thinRowsGood_ae {k m r : ℕ} (V : Finset (ActualGrassmannian k m)) (hr : r+1≤k) (hm : k ≤ m) :
    ∀ᵐ w : Fin (r+1)→DVec m ∂thinRandomRowsMeasure (r+1) m,thinRowsGood V w := by
  have hI := (thinRandomRowsMeasure_ac (r+1) m).ae_le
    (thinProjectedRows_independent_ae (ContinuousLinearMap.id ℝ (DVec m)) Function.surjective_id (hr.trans hm))
  have hW (j : {W//W∈V}) :
      ∀ᵐ w : Fin (r+1)→DVec m ∂thinRandomRowsMeasure (r+1) m,
        LinearIndependent ℝ (fun i=>ContinuousLinearMap.adjoint (actualPlaneFrame j.val).toContinuousLinearMap (w i)) := by
    let L := actualPlaneFrame j.val
    let J := ContinuousLinearMap.adjoint L.toContinuousLinearMap
    exact (thinRandomRowsMeasure_ac (r+1) m).ae_le (thinProjectedRows_independent_ae J
      (fun x=>⟨L x,thinFrame_adjoint_left_inverse L x⟩) hr)
  filter_upwards [hI,ae_all_iff.mpr hW] with w hw hR
  exact ⟨hw,hR⟩

lemma thinRowsGood_U_rank {k m r : ℕ} {V : Finset (ActualGrassmannian k m)} {w : Fin (r+1)→DVec m}
    (hw : thinRowsGood V w) :
    Module.finrank ℝ ↥((Submodule.span ℝ (range (Fin.tail w)))ᗮ)=m-r := by
  have hTail := (linearIndependent_finSucc.mp hw.1).1
  have H := (Submodule.span ℝ (range (Fin.tail w))).finrank_add_finrank_orthogonal
  rw [finrank_span_eq_card hTail,Fintype.card_fin,finrank_euclideanSpace_fin] at H
  omega

lemma thinRowsGood_physical_direction_mem {k m r : ℕ} {V : Finset (ActualGrassmannian k m)}
    {w : Fin (r+1)→DVec m} (hw : thinRowsGood V w) (j : {W//W∈V}) (base : ThinSphere k) :
    actualPlaneFrame j.val (thinRandomWDirection j.val base w).val∈
      (Submodule.span ℝ (range (Fin.tail w)))ᗮ := by
  let L := actualPlaneFrame j.val
  let J := ContinuousLinearMap.adjoint L.toContinuousLinearMap
  let u := thinRandomWResidual j.val w
  have H := (linearIndependent_finSucc.mp (hw.2 j)).2
  have hu : u≠0 := fun h=>H ((thinResidual_eq_zero_iff_span r _ _).mp h)
  have hP := (thinResidual_characterization r (fun i=>J ((Fin.tail w) i)) (J (w 0))).1
  change L (thinNormalize base u).val∈_
  rw [thinNormalize_val base u hu,map_smul]
  apply Submodule.smul_mem
  apply (thinOrthogonal_span_rows (Fin.tail w) _).mpr
  intro i
  have HH := (thinOrthogonal_span_rows (fun i=>J ((Fin.tail w) i)) u).mp hP i
  change inner ℝ (ContinuousLinearMap.adjoint L.toContinuousLinearMap ((Fin.tail w) i)) u=0 at HH
  rw [ContinuousLinearMap.adjoint_inner_left] at HH
  exact HH

/-- All genuine common-frame Haar measure fields are constructed from
a single row-ball probability. A measurable full-measure sanitization
replaces only rank-degenerate exceptional rows, enabling totalized
choices without changing any marginal distribution. -/
theorem actualThinGeometricLaw_proved {m k : ℕ} (hk : 1 ≤ k) (hm : k ≤ m) :
    ActualThinGeometricLaw (m-k+1) k m := by
  classical
  intro V
  let r := k-1
  let a := m-k+1
  let Ω := Fin (r+1)→DVec m
  let μ := thinRandomRowsMeasure (r+1) m
  letI : IsProbabilityMeasure μ := thinRandomRowsMeasure_prob (r+1) m
  have hr : r+1=k := by omega
  have hGood := thinRowsGood_ae V hr.le hm
  obtain ⟨w0,hw0⟩ := hGood.exists
  let clean (w : Ω) := if thinRowsGood V w then w else w0
  have hClean (w : Ω) : thinRowsGood V (clean w) := by unfold clean; split_ifs <;> assumption
  have hMclean : Measurable clean := Measurable.ite (thinRowsGood_measurableSet V) measurable_id measurable_const
  have hAE : clean=ᵐ[μ]id := by filter_upwards [hGood] with w hw; simp [clean,hw]
  let U (w : Ω) : ActualGrassmannian a m :=
    ⟨(Submodule.span ℝ (range (Fin.tail (clean w))))ᗮ,by
      have H := thinRowsGood_U_rank (hClean w)
      rw [show m-r=a by omega] at H
      exact H⟩
  let L (w : Ω) := actualPlaneFrame (U w)
  let base := thinSphereBase k (by omega)
  let d (w : Ω) (j : {W//W∈V}) := actualPlaneFrame j.val (thinRandomWDirection j.val base (clean w)).val
  have hU (w : Ω) (j : {W//W∈V}) : d w j∈(U w).val := thinRowsGood_physical_direction_mem (hClean w) j base
  let v (w : Ω) (j : {W//W∈V}) : DVec a :=
    ContinuousLinearMap.adjoint (L w).toContinuousLinearMap (d w j)
  have hEval (w : Ω) (j : {W//W∈V}) : L w (v w j)=d w j := by
    have H := hU w j
    rw [← actualPlaneFrame_range (U w)] at H
    obtain ⟨x,hx⟩ := H
    have h : L w x=d w j := hx
    change L w (ContinuousLinearMap.adjoint (L w).toContinuousLinearMap (d w j))=d w j
    rw [← h,thinFrame_adjoint_left_inverse]
  have hNorm (w : Ω) (j : {W//W∈V}) : ‖v w j‖=1 := by
    rw [← (L w).norm_map (v w j),hEval]
    exact ((actualPlaneFrame j.val).norm_map _).trans (thinSphere_norm _)
  have hBel (w : Ω) (j : {W//W∈V}) : L w (v w j)∈j.val.val := by
    rw [hEval,← actualPlaneFrame_range j.val]
    exact ⟨_,rfl⟩
  have hMd (j : {W//W∈V}) : Measurable (fun w=>L w (v w j)) := by
    simp_rw [hEval]
    exact ((actualPlaneFrame j.val).continuous.measurable.comp measurable_subtype_coe).comp
      ((thinRandomWDirection_measurable j.val base).comp hMclean)
  refine ⟨{ Ω := Ω
            mΩ := inferInstance
            μ := μ
            prob := inferInstance
            frame := L
            direction := v
            unit := hNorm
            belongs := hBel
            measurableDirection := hMd
            domination := ?_ }⟩
  intro j s hs
  have H := thinDiskProbability_polar_signed j.val base hs
  let dir (w : Ω) := thinRandomWDirection j.val base (clean w)
  have hDirM : Measurable dir := (thinRandomWDirection_measurable j.val base).comp hMclean
  have hMarg : Measure.map dir μ=thinSphereReference base := by
    have he : dir=ᵐ[μ]thinRandomWDirection j.val base := by
      filter_upwards [hAE] with w hw
      exact congrArg (thinRandomWDirection j.val base) hw
    rw [Measure.map_congr he]
    exact thinRandomWDirection_marginal j.val base hr.le
  letI : IsFiniteMeasure (lineIntervalProbability s) := ⟨by
    rw [lineIntervalProbability,Measure.smul_apply,smul_eq_mul,
      Measure.restrict_apply MeasurableSet.univ,univ_inter,Real.volume_Icc]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top⟩
  let P (z : ℝ×ThinSphere k) := -z.1•actualPlaneFrame j.val z.2.val
  have hPM : Measurable P := by fun_prop
  change thinDiskProbability j.val s≤(k:ℝ≥0∞) • Measure.map P ((lineIntervalProbability s).prod (thinSphereReference base)) at H
  rw [← hMarg,← Measure.map_id (μ:=lineIntervalProbability s),
    Measure.map_prod_map _ _ measurable_id hDirM,Measure.map_map hPM (measurable_id.prodMap hDirM)] at H
  rw [← Measure.prod_swap (μ:=μ) (ν:=lineIntervalProbability s),Measure.map_map (hPM.comp (measurable_id.prodMap hDirM)) measurable_swap] at H
  refine H.trans_eq ?_
  congr 2
  funext z
  change -z.2•d z.1 j = -z.2•L z.1 (v z.1 j)
  rw [hEval]

end
end R411

end

/-! ## R411.SharedGeometry -/

@[expose] public section
namespace R411
open Set
noncomputable section
set_option maxHeartbeats 1000000

/-- The original common geometry hypothesis supplies the Mikhlin
triangulation as well. There is no independent duplicate external
assumption: the stored simplex index for a nonempty configuration
forces S>0. -/
theorem actualMikhlinGeometricDensity_of_smooth {d : ℕ}
    (h : ActualSmoothGeometricDensity d) : ActualMikhlinGeometricDensity d := by
  obtain ⟨b,bcap,S,B,F,Ccross,hb,hcap,hC,hG⟩ := h
  have hS : 0<S := by
    have H := hG (Q:=PUnit) (1:ℝ) le_rfl (by simp) (fun _=>0) (by intro a j; simp)
    by_contra! h0
    have hE : {z : PUnit→DVec d | (∀ a j,|z a j|≤2) ∧ Nonempty (ActualSmoothTreeGeometry d b bcap S B F Ccross 1 PUnit z)}=∅ := by
      ext z
      constructor
      · rintro ⟨_,⟨T⟩⟩
        have hFin := (T.D.tri PUnit.unit 0).isLt
        omega
      · simp
    rw [hE,closure_empty] at H
    exact H
  refine ⟨b,bcap,S,B,Ccross,hb,hcap,hS,hC,?_⟩
  intro Q instQ q hq hc y hy
  apply closure_mono _ (hG q hq hc y hy)
  intro z hz
  exact ⟨(Classical.choice hz.2).D⟩

end
end R411

end

/-! ## R411.MainFiveIngredients -/

@[expose] public section
namespace R411
noncomputable section

/-- Actual whole Theorem 1.3 is obtained from actual Theorem 1.1,
without any remaining geometric probability-law hypothesis. Generic
true subspace intersections, measurable rotation-equivariant directional
law, exact polar product measure, arbitrary radii and actual positivity
transfer are all proved in Lean. -/
theorem paper_thin_from_actual_line (hLine : PaperLineTheorem) : PaperThinTheorem :=
  paper_thin_theorem_from_common_geom hLine (fun m k hk hm=>actualThinGeometricLaw_proved hk (by omega))

/-- All three original main theorems, with the external dependency list
reduced to five precisely scoped author's classical geometric/analytic
ingredients. In particular, Haar geometry is proved and the common
Chan geometry supplies both the positive and Mikhlin branches. -/
theorem paper_R411_main_from_five_ingredients
    (hKatz : ActualKatzPlanarBound)
    (hGeom : ∀ d : ℕ, 2 ≤ d → ActualSmoothGeometricDensity d)
    (hDPP : ∀ (P : ActualPositiveBandlimitedKernel) (χ : ActualSmoothCompactLowCutoff),
      ∀ d : ℕ, 2 ≤ d → ∀ F : ℕ,ActualFacetSwitchLocalTheorem d F P χ)
    (hW : ScalarHilbertWeakOne)
    (hHonzik : ∀ d : ℕ, 2 ≤ d → ActualHonzikLocalBound (d+1)) :
    PaperR411MainTheorems := by
  obtain ⟨P⟩ := actualPositiveBandlimitedKernel_exists
  obtain ⟨χ⟩ := actualSmoothCompactLowCutoff_exists
  let hLine := paper_line_theorem_from_external_ingredients P χ hKatz hGeom (hDPP P χ) hW
  exact ⟨hLine,paper_mikhlin_from_geometry_Honzik
    (fun d hd=>actualMikhlinGeometricDensity_of_smooth (hGeom d hd)) hHonzik,
    paper_thin_from_actual_line hLine⟩

end
end R411

end

/-! ## R411.FacetRadialCutoff -/

@[expose] public section
namespace R411
open MeasureTheory Set Filter
open scoped ENNReal RealInnerProductSpace FourierTransform SchwartzMap Classical
noncomputable section
set_option maxHeartbeats 2600000

def facetCutoff (t : ℝ) : ℂ := Complex.ofReal (1-Real.smoothTransition ((t^2-1)/3))

lemma facetCutoff_contDiff : ContDiff ℝ (↑(⊤ : ℕ∞)) facetCutoff := by
  unfold facetCutoff
  apply Complex.ofRealCLM.contDiff.comp
  exact contDiff_const.sub (Real.smoothTransition.contDiff.comp (by fun_prop))

lemma facetCutoff_zero (t : ℝ) (ht : 2≤|t|) : facetCutoff t=0 := by
  unfold facetCutoff
  rw [Real.smoothTransition.one_of_one_le (by nlinarith [sq_abs t, sq_nonneg (|t|-2)] : 1≤(t^2-1)/3)]
  norm_num

lemma facetCutoff_one (t : ℝ) (ht : |t|≤1) : facetCutoff t=1 := by
  unfold facetCutoff
  rw [Real.smoothTransition.zero_of_nonpos (by nlinarith [sq_abs t,abs_nonneg t,mul_nonneg (sub_nonneg.mpr ht) (show 0≤1+|t| by positivity)] : (t^2-1)/3≤0)]
  norm_num

def facetRadialCutoff : ActualSmoothCompactLowCutoff where
  χ := facetCutoff
  measurable := facetCutoff_contDiff.continuous.measurable
  bound t := by
    unfold facetCutoff
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr (Real.smoothTransition.le_one _))]
    linarith [Real.smoothTransition.nonneg ((t^2-1)/3)]
  one t ht ht0 := facetCutoff_one t (by rwa [abs_of_nonneg ht0])
  smooth := facetCutoff_contDiff
  compact := by
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:ℝ) 2)
    intro t ht
    rw [Metric.mem_closedBall,dist_zero_right,Real.norm_eq_abs]
    by_contra! H
    exact (Function.mem_support.mp ht) (facetCutoff_zero t H.le)
  even t := by unfold facetCutoff; rw [neg_sq]

def facetAmbientCutoff (n : ℕ) (x : DVec n) : ℂ := facetCutoff ‖x‖

lemma facetAmbientCutoff_contDiff (n : ℕ) : ContDiff ℝ (↑(⊤ : ℕ∞)) (facetAmbientCutoff n) := by
  have H : facetAmbientCutoff n = fun x : DVec n=>Complex.ofReal (1-Real.smoothTransition ((inner ℝ x x-1)/3)) := by
    funext x
    unfold facetAmbientCutoff facetCutoff
    rw [real_inner_self_eq_norm_sq]
  rw [H]
  apply Complex.ofRealCLM.contDiff.comp
  exact contDiff_const.sub (Real.smoothTransition.contDiff.comp ((contDiff_id.inner ℝ contDiff_id).sub contDiff_const |>.div_const 3))

lemma facetAmbientCutoff_compact (n : ℕ) : HasCompactSupport (facetAmbientCutoff n) := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:DVec n) 2)
  intro x hx
  rw [Metric.mem_closedBall,dist_zero_right]
  by_contra! H
  exact (Function.mem_support.mp hx) (facetCutoff_zero ‖x‖ (by rw [abs_of_nonneg (norm_nonneg x)]; exact H.le))

def facetAmbientSchwartz (n : ℕ) : 𝓢(DVec n,ℂ) where
  toFun := facetAmbientCutoff n
  smooth' := facetAmbientCutoff_contDiff n
  decay' k j := by
    let g : DVec n→ℝ := fun x=>‖x‖^k*‖iteratedFDeriv ℝ j (facetAmbientCutoff n) x‖
    have hg : Continuous g := (continuous_norm.pow k).mul (((facetAmbientCutoff_contDiff n).continuous_iteratedFDeriv (m:=j) (by exact_mod_cast (le_top:(j:ℕ∞)≤⊤))).norm)
    have hcs' : HasCompactSupport (iteratedFDeriv ℝ j (facetAmbientCutoff n)) := (facetAmbientCutoff_compact n).iteratedFDeriv j
    obtain ⟨C,hC⟩ := hcs'.isCompact.bddAbove_image hg.continuousOn
    refine ⟨max C 0,fun x=>?_⟩
    by_cases hx : x∈tsupport (iteratedFDeriv ℝ j (facetAmbientCutoff n))
    · exact (hC ⟨x,hx,rfl⟩).trans (le_max_left _ _)
    · have hzero : iteratedFDeriv ℝ j (facetAmbientCutoff n) x=0 := Function.notMem_support.mp (fun hh=>hx (subset_tsupport _ hh))
      simp [hzero]

def facetAmbientInverse (n : ℕ) : 𝓢(DVec n,ℂ) :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (LinearIsometryEquiv.neg ℝ (E:=DVec n)) (SchwartzMap.fourierTransformCLM ℂ (facetAmbientSchwartz n))

lemma facetAmbientInverse_fourier (n : ℕ) (ξ : DVec n) :
    𝓕 (facetAmbientInverse n : DVec n→ℂ) ξ=facetAmbientCutoff n ξ := by
  have H : (facetAmbientInverse n : DVec n→ℂ)=𝓕⁻ (facetAmbientSchwartz n : DVec n→ℂ) := by
    funext x
    exact (Real.fourierInv_eq_fourier_neg (facetAmbientSchwartz n : DVec n→ℂ) x).symm
  rw [H,Continuous.fourier_fourierInv_eq (facetAmbientSchwartz n).continuous (facetAmbientSchwartz n).integrable (SchwartzMap.fourierTransformCLM ℂ (facetAmbientSchwartz n)).integrable]
  rfl

end
end R411

end
