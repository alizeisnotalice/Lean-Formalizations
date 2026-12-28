module
public import R552.ActualCapacityCutMap
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R552
open Set Filter Topology MeasureTheory
open scoped ENNReal BigOperators ComplexConjugate

theorem capacityCut_bottom {n:ℕ}(hn:0<n)(p:StrictExponent)(hp:(p:ℝ)≤2)(i:CapacityCutIndex n)
    {eps:ℝ}(he:0<eps):∃ c∈Ioo (0:ℝ) 1,∀ x∈Icc (capacityCutA i) (capacityCutB i),
      (capacityCutMap hn p i ((x:ℂ)+(c:ℂ)*Complex.I)).im<eps:=by
  by_contra! h
  let c(k:ℕ):ℝ:=1/((k:ℝ)+2)
  have hc(k:ℕ):c k∈Ioo (0:ℝ) 1:=by
    dsimp[c];constructor
    · positivity
    · rw [div_lt_iff₀ (by positivity : 0<(k:ℝ)+2)]; nlinarith [show 0≤(k:ℝ) by positivity]
  choose x hx hlow using fun k:ℕ=>h (c k) (hc k)
  let z(k:ℕ):ℂ:=(x k:ℂ)+(c k:ℂ)*Complex.I
  have hz(k:ℕ):z k∈upperHalfPlane:=by simpa [z,upperHalfPlane,Complex.add_im,Complex.mul_im] using (hc k).1
  have hzr(k:ℕ):(z k).re∈Icc (capacityCutA i) (capacityCutB i):=by simpa [z,Complex.add_re,Complex.mul_re] using hx k
  let w(k:ℕ):ℂ:=capacityCutPhysical p i (z k)
  have hw(k:ℕ):w k∈actualToothDomain n p:=capacityCutPhysical_domain p hp i (hz k) (hzr k)
  have hwr(k:ℕ):0≤(w k).re ∧ (w k).re≤toothPeriod n p:=by
    have H:=capacityCut_physical_range p i (hz k) (hzr k)
    have HB:=capacityCut_left_right_bounds p i
    exact ⟨HB.1.trans H.1,H.2.trans HB.2.2⟩
  let A:=max |capacityCutA i| |capacityCutB i|
  have hA(k:ℕ):|(z k).re|≤A:=by
    rw [abs_le]
    exact ⟨(neg_le_neg (le_max_left _ _)).trans ((neg_abs_le _).trans (hzr k).1),
      (hzr k).2.trans ((le_abs_self _).trans (le_max_right _ _))⟩
  obtain ⟨K,hK⟩:=uniformToothMap_height_bounded (capacityCutQ_gt_one p i) A 1
  have hwi(k:ℕ):(w k).im≤K:=by
    have H:=hK (z k) (hz k) (hA k) (by simpa [z,Complex.add_im,Complex.mul_im] using (hc k).2.le)
    simpa [w,capacityCutPhysical,Complex.add_im] using H
  obtain ⟨H₀,hH⟩:=actualCapacityInverse_upper hn p (eps:=1) zero_lt_one
  let H:=max K H₀
  let v(k:ℕ):ℂ:=actualToothInverse n hn p (w k)
  have hv(k:ℕ):v k∈upperHalfPlane:=(actualToothInverse_right hn p (hw k)).1
  have hvr(k:ℕ):0≤(v k).re∧(v k).re≤2*Real.pi:=actualToothInverse_strip_closed hn p (hw k) (hwr k).1 (hwr k).2
  have hb:=toothSlope_pos n p
  have hvi(k:ℕ):(v k).im≤(H+actualToothD n p+1)/toothSlope n p:=by
    have HH:=hH H (le_max_right _ _) (w k) (hw k) (hwr k).1 (hwr k).2 ((hwi k).trans (le_max_left _ _))
    change ((toothSlope n p:ℂ)*v k).im≤_ at HH
    simp only [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero] at HH
    exact (le_div_iff₀ hb).mpr (by simpa [mul_comm] using HH)
  have hvl(k:ℕ):eps/toothSlope n p≤(v k).im:=by
    have hl:=hlow k
    change eps≤((toothSlope n p:ℂ)*v k).im at hl
    simp only [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero] at hl
    exact (div_le_iff₀ hb).mpr (by simpa [mul_comm] using hl)
  have hvB(k:ℕ):v k∈Metric.closedBall 0 (2*Real.pi+(H+actualToothD n p+1)/toothSlope n p):=by
    apply mem_closedBall_zero_iff.mpr
    exact (Complex.norm_le_abs_re_add_abs_im _).trans (by rw [abs_of_nonneg (hvr k).1,abs_of_pos (hv k)];linarith[hvr k,hvi k])
  obtain ⟨v₀,hv₀,φ,hφ,hvlim⟩:=(isCompact_closedBall (0:ℂ) _).tendsto_subseq' (Frequently.of_forall hvB)
  have hv₀H:v₀∈upperHalfPlane:= (div_pos he hb).trans_le (ge_of_tendsto (Complex.continuous_im.tendsto v₀ |>.comp hvlim) (Eventually.of_forall fun k=>hvl (φ k)))
  let w₀:=actualToothMap n p v₀
  have hw₀:w₀∈actualToothDomain n p:=actualToothMap_image_subset_domain hn p ⟨v₀,hv₀H,rfl⟩
  have hwlim:Tendsto (w∘φ) atTop (𝓝 w₀):=by
    apply ((actualToothMap_derivative hn p hv₀H).continuousAt.tendsto.comp hvlim).congr'
    filter_upwards with k
    exact (actualToothInverse_right hn p (hw (φ k))).2
  have hwL:capacityCutL p i≤w₀.re:=ge_of_tendsto (Complex.continuous_re.tendsto w₀ |>.comp hwlim)
    (Eventually.of_forall fun k=>(capacityCut_physical_range p i (hz (φ k)) (hzr (φ k))).1)
  have hwR:w₀.re≤capacityCutR p i:=le_of_tendsto (Complex.continuous_re.tendsto w₀ |>.comp hwlim)
    (Eventually.of_forall fun k=>(capacityCut_physical_range p i (hz (φ k)) (hzr (φ k))).2)
  have hU:w₀-(capacityCutShift p i:ℝ)∈uniformToothDomain (capacityCutQ p i):=(capacityCut_domain_iff p hp i hwL hwR).mp hw₀
  have hzB(k:ℕ):z (φ k)∈Metric.closedBall 0 (A+1):=by
    apply mem_closedBall_zero_iff.mpr
    exact (Complex.norm_le_abs_re_add_abs_im _).trans (by rw [abs_of_pos (show 0<(z (φ k)).im from hz (φ k))];linarith[hA (φ k),show (z (φ k)).im<1 by simpa [z,Complex.add_im,Complex.mul_im] using (hc (φ k)).2])
  obtain ⟨z₀,hz₀,ψ,hψ,hzlim⟩:=(isCompact_closedBall (0:ℂ) _).tendsto_subseq' (Frequently.of_forall hzB)
  have hcLim:Tendsto c atTop (𝓝 0):=by
    have hT : Tendsto (fun k:ℕ=>(k:ℝ)+2) atTop atTop := tendsto_atTop_mono (fun k : ℕ => by linarith : ∀ k : ℕ, (k:ℝ)≤(k:ℝ)+2) tendsto_natCast_atTop_atTop
    simpa [c,one_div,Function.comp_def] using tendsto_inv_atTop_zero.comp hT
  have hz0:z₀.im=0:=tendsto_nhds_unique (Complex.continuous_im.tendsto z₀ |>.comp hzlim) (by
    have HH:=hcLim.comp (hφ.tendsto_atTop.comp hψ.tendsto_atTop)
    simpa [z,Function.comp_def,Complex.add_im,Complex.mul_im] using HH)
  have hWL:Tendsto (fun k=>uniformToothMap (capacityCutQ p i) (z (φ (ψ k)))) atTop (𝓝 (w₀-(capacityCutShift p i:ℝ))):=by
    apply ((hwlim.comp hψ.tendsto_atTop).sub_const (capacityCutShift p i:ℝ)).congr'
    filter_upwards with k
    change w (φ (ψ k))-(capacityCutShift p i:ℝ)=_
    simp [w,capacityCutPhysical]
  exact actual_uniformMap_no_finite_boundary_limit (capacityCutQ_gt_one p i) (fun k=>hz (φ (ψ k))) hz0 hzlim hWL hU

end R552
