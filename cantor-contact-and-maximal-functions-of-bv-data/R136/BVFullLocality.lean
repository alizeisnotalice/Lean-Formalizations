module

public import R136.ActualWeakType
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import R136.DensityEndpoint
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd
public import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
public import R136.ActualBlowupContradiction

/-! ## R136.BVUpperDensityHausdorff -/

@[expose] public section
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1600000

def codimUpperDensitySet {d:ℕ} (μ:Measure (X d)) (c:ℝ≥0∞) (n:ℕ):Set (X d):=
  {x|∀ ε:ℝ,0<ε→∃ r:ℝ,0< r ∧ r≤ε ∧ c*(ENNReal.ofReal r)^n≤μ (ball x r)}

lemma density_disjoint_cover {d:ℕ} (μ:Measure (X d)) (c:ℝ≥0∞) (n:ℕ) {ε:ℝ} (hε:0<ε):
    ∃ U:Set (X d×ℝ),U.Countable ∧
      (∀ a∈U,0< a.2 ∧ a.2≤ε ∧ c*(ENNReal.ofReal a.2)^n≤μ (ball a.1 a.2)) ∧
      U.PairwiseDisjoint (fun a=>ball a.1 a.2) ∧
      codimUpperDensitySet μ c n⊆⋃a∈U,ball a.1 (3*a.2):=by
  let T:Set (X d×ℝ):={a|0< a.2 ∧ a.2≤ε ∧ c*(ENNReal.ofReal a.2)^n≤μ (ball a.1 a.2)}
  obtain ⟨U,hUT,hdisj,hcov⟩:=Vitali.exists_disjoint_subfamily_covering_enlargement
    (fun a:X d×ℝ=>ball a.1 a.2) T Prod.snd 2 (by norm_num)
    (fun a ha=>ha.1.le) ε
    (fun a ha=>ha.2.1) (fun a ha=>⟨a.1,mem_ball_self ha.1⟩)
  have hcount:U.Countable:=hdisj.countable_of_isOpen (fun _ _=>isOpen_ball)
    (fun a ha=>⟨a.1,mem_ball_self (hUT ha).1⟩)
  refine ⟨U,hcount,fun a ha=>hUT ha,hdisj,?_⟩
  intro x hx
  obtain ⟨r,hr,hrε,hμ⟩:=hx ε hε
  obtain ⟨b,hb,hint,hR⟩:=hcov (x,r) ⟨hr,hrε,hμ⟩
  obtain ⟨z,hzx,hzb⟩:=hint
  refine mem_iUnion.mpr ⟨b,mem_iUnion.mpr ⟨hb,?_⟩⟩
  change dist x b.1<3*b.2
  have H:=dist_triangle x z b.1
  rw [dist_comm x z] at H
  change dist z x< r at hzx
  change dist z b.1< b.2 at hzb
  change r≤2*b.2 at hR
  linarith only [H,hzx,hzb,hR]

/-- A positive upper n-density of a finite measure lies in a set of finite
n-dimensional Hausdorff measure. Quantitative bound via actual countable
Vitali coverings, including n=0. -/
theorem codimUpperDensitySet_hausdorff_le {d:ℕ} (μ:Measure (X d)) [IsFiniteMeasure μ]
    {c:ℝ≥0∞} (hc:0< c) (hct:c≠⊤) (n:ℕ):
    μH[(n:ℝ)] (codimUpperDensitySet μ c n) ≤ (6:ℝ≥0∞)^n*μ univ/c:=by
  let r(k:ℕ):ℝ:=1/((k:ℝ)+1)
  have hR(k:ℕ):0< r k:=by unfold r;positivity
  choose U hcount hU hD hcov using (fun k:ℕ=>density_disjoint_cover μ c n (hR k))
  letI(k:ℕ):Countable (U k):=hcount k
  let D(k:ℕ)(a:U k):Set (X d):=ball a.1.1 (3*a.1.2)
  have hDiam(k:ℕ)(a:U k):Metric.ediam (D k a)≤6*ENNReal.ofReal a.1.2:=by
    unfold D
    refine Metric.ediam_ball_le.trans_eq ?_
    rw [ENNReal.ofReal_mul (by norm_num:0≤(3:ℝ)),ENNReal.ofReal_ofNat]
    ring
  have hRD:Tendsto (fun k=>6*ENNReal.ofReal (r k)) atTop (𝓝 0):=by
    simpa [r,Function.comp_def] using ((ENNReal.continuous_const_mul (a:=6) (by norm_num)).continuousAt.tendsto.comp
      (ENNReal.continuous_ofReal.continuousAt.tendsto.comp tendsto_one_div_add_atTop_nhds_zero_nat))
  have HC:=hausdorffMeasure_le_liminf_tsum (n:ℝ) (codimUpperDensitySet μ c n)
    (fun k=>6*ENNReal.ofReal (r k)) hRD D
    (Eventually.of_forall (fun k a=>(hDiam k a).trans (mul_le_mul_right (ENNReal.ofReal_le_ofReal (hU k a.1 a.2).2.1) _)))
    (Eventually.of_forall (fun k=>by simpa only [iUnion_subtype] using hcov k))
  refine HC.trans (liminf_le_of_frequently_le' (Eventually.of_forall fun k=>?_).frequently)
  have Hbudget:(∑' a:U k,c*(ENNReal.ofReal a.1.2)^n)≤μ univ:=by
    have H:(∑' a:U k,c*(ENNReal.ofReal a.1.2)^n)≤∑' a:U k,μ (ball a.1.1 a.1.2):=
      ENNReal.tsum_le_tsum (fun a=>(hU k a.1 a.2).2.2)
    rw [←measure_biUnion (hcount k) (hD k) (fun _ _=>measurableSet_ball)] at H
    exact H.trans (measure_mono (subset_univ _))
  rw [ENNReal.tsum_mul_left] at Hbudget
  have Hsmall:(∑' a:U k,(ENNReal.ofReal a.1.2)^n)≤μ univ/c:=
    (ENNReal.le_div_iff_mul_le (Or.inl hc.ne') (Or.inl hct)).mpr (by simpa only [mul_comm] using Hbudget)
  calc
    _ ≤ ∑' a:U k,((6:ℝ≥0∞)*ENNReal.ofReal a.1.2)^n:=by
      simp only [ENNReal.rpow_natCast]
      exact ENNReal.tsum_le_tsum fun a=>pow_le_pow_left' (hDiam k a) n
    _ = (6:ℝ≥0∞)^n*(∑' a:U k,(ENNReal.ofReal a.1.2)^n):=by simp_rw [mul_pow,ENNReal.tsum_mul_left]
    _ ≤ _:=by rw [mul_div_assoc];exact mul_le_mul_right Hsmall _

end
end R136

end

/-! ## R136.BVIndicatorApprox -/

@[expose] public section
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical Convolution
noncomputable section
set_option maxHeartbeats 1900000

lemma posBallAvg_real_local {d:ℕ} {u:BVSpace d→ℝ} (hu:LocallyIntegrable u volume)
    (hn:∀ x,0≤ u x) (x:BVSpace d) {r:ℝ} (hr:0< r):
    posBallAvg (fun y=>ENNReal.ofReal (u y)) x r=ENNReal.ofReal (realBallMean u x r):=by
  let μ:=volume.restrict (ball x r)
  let V:=volume (ball x r)
  have hV0:V≠0:=(measure_ball_pos volume x hr).ne'
  have hVt:V≠⊤:=measure_ball_lt_top.ne
  have hv:0< V.toReal:=ENNReal.toReal_pos hV0 hVt
  have hI:Integrable u μ:=localIntegrable_ball hu x r
  unfold posBallAvg realBallMean
  change (∫⁻ y,ENNReal.ofReal (u y) ∂μ)/V=ENNReal.ofReal (V.toReal⁻¹*(∫ y,u y ∂μ))
  rw [←ofReal_integral_eq_lintegral_ofReal hI (Eventually.of_forall hn),
    ENNReal.ofReal_mul (inv_nonneg.mpr hv.le),ENNReal.ofReal_inv_of_pos hv,ENNReal.ofReal_toReal hVt,div_eq_mul_inv,mul_comm]

lemma setIndicator_complement_mean {d:ℕ} {E:Set (BVSpace d)} (hE:MeasurableSet E)
    (x:BVSpace d) {r:ℝ} (hr:0< r):
    realBallMean (fun y=>1-setIndicator E y) x r=1-realBallMean (setIndicator E) x r:=by
  let μ:=volume.restrict (ball x r)
  let V:ℝ:=(volume (ball x r)).toReal
  have hV:0< V:=ENNReal.toReal_pos (measure_ball_pos volume x hr).ne' measure_ball_lt_top.ne
  letI:IsFiniteMeasure μ:=⟨by unfold μ;rw [Measure.restrict_apply_univ];exact measure_ball_lt_top⟩
  have hI:Integrable (setIndicator E) μ:=localIntegrable_ball (setIndicator_localIntegrable hE) x r
  unfold realBallMean
  change V⁻¹*(∫ y,1-setIndicator E y ∂μ)=1-V⁻¹*(∫ y,setIndicator E y ∂μ)
  rw [integral_sub (integrable_const _) hI,integral_const,smul_eq_mul,Measure.real_def,Measure.restrict_apply_univ,mul_one]
  field_simp [hV.ne']
  rfl

lemma setIndicator_strong_of_endpoint {d:ℕ} {E:Set (BVSpace d)} (hE:MeasurableSet E)
    (x:BVSpace d)
    (H:Tendsto (realBallMean (setIndicator E) x) (𝓝[>] (0:ℝ)) (𝓝 0) ∨
      Tendsto (realBallMean (setIndicator E) x) (𝓝[>] (0:ℝ)) (𝓝 1)):
    strongApproxValue (setIndicator E) x 0 ∨ strongApproxValue (setIndicator E) x 1:=by
  have hu:=setIndicator_localIntegrable hE
  rcases H with H|H
  · left
    unfold strongApproxValue
    have hEq:∀ᶠ r:ℝ in 𝓝[>] (0:ℝ),posBallAvg (fun y=>ENNReal.ofReal |setIndicator E y-0|) x r=
      ENNReal.ofReal (realBallMean (setIndicator E) x r):=by
      filter_upwards [self_mem_nhdsWithin] with r hr
      simp_rw [_root_.sub_zero,abs_of_nonneg (setIndicator_bounds E _).1]
      exact posBallAvg_real_local hu (fun y=>(setIndicator_bounds E y).1) x hr
    have HT:Tendsto (fun r=>ENNReal.ofReal (realBallMean (setIndicator E) x r)) (𝓝[>] (0:ℝ)) (𝓝 0):=by
      simpa [Function.comp_def] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp H
    exact HT.congr' (hEq.mono fun _ h=>h.symm)
  · right
    unfold strongApproxValue
    have hu':LocallyIntegrable (fun y=>1-setIndicator E y) volume:=(locallyIntegrable_const (1:ℝ)).sub hu
    have hn(y:BVSpace d):0≤1-setIndicator E y:=sub_nonneg.mpr (setIndicator_bounds E y).2
    have hEq:∀ᶠ r:ℝ in 𝓝[>] (0:ℝ),posBallAvg (fun y=>ENNReal.ofReal |setIndicator E y-1|) x r=
      ENNReal.ofReal (1-realBallMean (setIndicator E) x r):=by
      filter_upwards [self_mem_nhdsWithin] with r hr
      simp_rw [abs_of_nonpos (sub_nonpos.mpr (setIndicator_bounds E _).2),neg_sub]
      rw [posBallAvg_real_local hu' hn x hr,setIndicator_complement_mean hE x hr]
    have HT:Tendsto (fun r=>1-realBallMean (setIndicator E) x r) (𝓝[>] (0:ℝ)) (𝓝 0):=by
      simpa using (tendsto_const_nhds (x:=(1:ℝ))).sub H
    have HH:Tendsto (fun r=>ENNReal.ofReal (1-realBallMean (setIndicator E) x r)) (𝓝[>] (0:ℝ)) (𝓝 0):=by
      simpa [Function.comp_def] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp HT
    exact HH.congr' (hEq.mono fun _ h=>h.symm)

/-- All failure points of genuine finite-perimeter indicator approximate
continuity lie in a countable union of finite H^n-measure sets.
This uses real BV Poincare and positive upper-density Vitali covers; no
rectifiability or geometric structure theorem is hidden in the statement. -/
theorem actualPerimeter_indicator_bad_cover {n:ℕ} {E:Set (BVSpace (n+1))} (hE:MeasurableSet E)
    (G:PolarGradient univ (setIndicator E)):
    ∃ A:ℕ→Set (BVSpace (n+1)),(∀ k,μH[(n:ℝ)] (A k)<⊤) ∧
      ∀ x∉⋃k,A k,strongApproxValue (setIndicator E) x 0 ∨ strongApproxValue (setIndicator E) x 1:=by
  letI:IsFiniteMeasure G.mass:=⟨G.finite⟩
  let V:ℝ:=(unitVolume (n+1)).toReal
  have hV:0< V:=ENNReal.toReal_pos (unitVolume_pos _).ne' (unitVolume_ne_top _)
  let a(k:ℕ):ℝ:=1/((k:ℝ)+1)
  let c(k:ℕ):ℝ≥0∞:=ENNReal.ofReal (a k*V/((2:ℝ)^(n+1)*2^n))
  let A(k:ℕ):Set (BVSpace (n+1)):=codimUpperDensitySet G.mass (c k) n
  have hk(k:ℕ):0< c k:=ENNReal.ofReal_pos.mpr (by unfold a;positivity)
  refine ⟨A,fun k=> (codimUpperDensitySet_hausdorff_le G.mass (hk k) ENNReal.ofReal_ne_top n).trans_lt
    (ENNReal.div_lt_top (ENNReal.mul_lt_top (ENNReal.pow_lt_top (by norm_num)) G.finite).ne (hk k).ne'),?_⟩
  intro x hx
  let p:=realBallMean (setIndicator E) x
  have hVar:Tendsto (fun r=>p r*(1-p r)) (𝓝[>] (0:ℝ)) (𝓝 0):=by
    refine tendsto_order.mpr ⟨?_,?_⟩
    · intro b hb
      filter_upwards [self_mem_nhdsWithin] with r hr
      exact hb.trans_le (mul_nonneg (setIndicator_mean_bounds hE x hr).1 (sub_nonneg.mpr (setIndicator_mean_bounds hE x hr).2))
    · intro b hb
      obtain ⟨k,hk'⟩:=exists_nat_one_div_lt hb
      have hk'' : a k < b:=hk'
      have hxk:x∉A k:=fun h=>hx (mem_iUnion.mpr ⟨k,h⟩)
      change ¬(∀ ε:ℝ,0<ε→∃r:ℝ,0< r ∧ r≤ε ∧ c k*(ENNReal.ofReal r)^n≤ G.mass (ball x r)) at hxk
      push_neg at hxk
      obtain ⟨ε,hε,hNo⟩:=hxk
      filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show 0<ε/2 by positivity))] with r hr hrε
      have hmid:p r*(1-p r)< a k:=by
        by_contra hn
        have hn':a k≤ p r*(1-p r):=le_of_not_gt hn
        have H:=setIndicator_density_midpoint hE G x hr (show 0< a k by unfold a;positivity) hn'
        exact (not_le_of_gt (hNo (2*r) (mul_pos (by norm_num) (show 0< r from hr)) (by linarith [show r<ε/2 from hrε]))) H
      exact hmid.trans hk''
  apply setIndicator_strong_of_endpoint hE x
  exact continuous_density_endpoint (realBallMean_radius_continuousOn (setIndicator_localIntegrable hE) x)
    (fun r hr=>setIndicator_mean_bounds hE x hr) hVar

end
end R136

end

/-! ## R136.BVVanishingDensityBudget -/

@[expose] public section
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1500000
lemma fixedScale_density_disjoint_cover {d:ℕ} (μ:Measure (X d)) (c:ℝ≥0∞) (n:ℕ) {ε:ℝ} (hε:0<ε) (S:Set (X d))
    (hw:∀x∈S,∃ r:ℝ,0< r ∧ r≤ε ∧ c*(ENNReal.ofReal r)^n≤μ (ball x r)):
    ∃ U:Set (X d×ℝ),U.Countable ∧
      (∀ a∈U,0< a.2 ∧ a.2≤ε ∧ c*(ENNReal.ofReal a.2)^n≤μ (ball a.1 a.2)) ∧
      U.PairwiseDisjoint (fun a=>ball a.1 a.2) ∧
      S⊆⋃a∈U,ball a.1 (3*a.2):=by
  let T:Set (X d×ℝ):={a|0< a.2 ∧ a.2≤ε ∧ c*(ENNReal.ofReal a.2)^n≤μ (ball a.1 a.2)}
  obtain ⟨U,hUT,hdisj,hcov⟩:=Vitali.exists_disjoint_subfamily_covering_enlargement
    (fun a:X d×ℝ=>ball a.1 a.2) T Prod.snd 2 (by norm_num)
    (fun a ha=>ha.1.le) ε
    (fun a ha=>ha.2.1) (fun a ha=>⟨a.1,mem_ball_self ha.1⟩)
  have hcount:U.Countable:=hdisj.countable_of_isOpen (fun _ _=>isOpen_ball)
    (fun a ha=>⟨a.1,mem_ball_self (hUT ha).1⟩)
  refine ⟨U,hcount,fun a ha=>hUT ha,hdisj,?_⟩
  intro x hx
  obtain ⟨r,hr,hrε,hμ⟩:=hw x hx
  obtain ⟨b,hb,hint,hR⟩:=hcov (x,r) ⟨hr,hrε,hμ⟩
  obtain ⟨z,hzx,hzb⟩:=hint
  refine mem_iUnion.mpr ⟨b,mem_iUnion.mpr ⟨hb,?_⟩⟩
  change dist x b.1<3*b.2
  have H:=dist_triangle x z b.1
  rw [dist_comm x z] at H
  change dist z x< r at hzx
  change dist z b.1< b.2 at hzb
  change r≤2*b.2 at hR
  linarith only [H,hzx,hzb,hR]

/-- A set admitting shrinking-radius density certificates with vanishing
total variation budgets has zero Hausdorff measure. -/
theorem hausdorff_null_of_vanishing_density_budget {d:ℕ} (μ:ℕ→Measure (X d))
    (hM:Tendsto (fun k=>(μ k) univ) atTop (𝓝 0)) (r:ℕ→ℝ) (hR:∀ k,0< r k)
    (hRt:Tendsto r atTop (𝓝 0)) (S:Set (X d)) {c:ℝ≥0∞} (hc:0< c) (hct:c≠⊤) (n:ℕ)
    (hw:∀ k (x:X d),x∈S→∃ s:ℝ,0< s ∧ s≤ r k ∧ c*(ENNReal.ofReal s)^n≤(μ k) (ball x s)):
    μH[(n:ℝ)] S=0:=by
  choose U hcount hU hD hcov using (fun k:ℕ=>fixedScale_density_disjoint_cover (μ k) c n (hR k) S (hw k))
  letI(k:ℕ):Countable (U k):=hcount k
  let D(k:ℕ)(a:U k):Set (X d):=ball a.1.1 (3*a.1.2)
  have hDiam(k:ℕ)(a:U k):Metric.ediam (D k a)≤6*ENNReal.ofReal a.1.2:=by
    unfold D
    refine Metric.ediam_ball_le.trans_eq ?_
    rw [ENNReal.ofReal_mul (by norm_num:0≤(3:ℝ)),ENNReal.ofReal_ofNat]
    ring
  have hRD:Tendsto (fun k=>6*ENNReal.ofReal (r k)) atTop (𝓝 0):=by
    simpa [Function.comp_def] using ((ENNReal.continuous_const_mul (a:=6) (by norm_num)).continuousAt.tendsto.comp
      (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hRt))
  have HC:=hausdorffMeasure_le_liminf_tsum (n:ℝ) S
    (fun k=>6*ENNReal.ofReal (r k)) hRD D
    (Eventually.of_forall (fun k a=>(hDiam k a).trans (mul_le_mul_right (ENNReal.ofReal_le_ofReal (hU k a.1 a.2).2.1) _)))
    (Eventually.of_forall (fun k=>by simpa only [iUnion_subtype] using hcov k))
  have hcost(k:ℕ):(∑' a:U k,Metric.ediam (D k a)^(n:ℝ))≤(6:ℝ≥0∞)^n*(μ k) univ/c:=by
    have Hbudget:(∑' a:U k,c*(ENNReal.ofReal a.1.2)^n)≤(μ k) univ:=by
      have H:(∑' a:U k,c*(ENNReal.ofReal a.1.2)^n)≤∑' a:U k,(μ k) (ball a.1.1 a.1.2):=
        ENNReal.tsum_le_tsum (fun a=>(hU k a.1 a.2).2.2)
      rw [←measure_biUnion (hcount k) (hD k) (fun _ _=>measurableSet_ball)] at H
      exact H.trans (measure_mono (subset_univ _))
    rw [ENNReal.tsum_mul_left] at Hbudget
    have Hsmall:(∑' a:U k,(ENNReal.ofReal a.1.2)^n)≤(μ k) univ/c:=
      (ENNReal.le_div_iff_mul_le (Or.inl hc.ne') (Or.inl hct)).mpr (by simpa only [mul_comm] using Hbudget)
    calc
      _ ≤ ∑' a:U k,((6:ℝ≥0∞)*ENNReal.ofReal a.1.2)^n:=by
        simp only [ENNReal.rpow_natCast]
        exact ENNReal.tsum_le_tsum fun a=>pow_le_pow_left' (hDiam k a) n
      _ = (6:ℝ≥0∞)^n*(∑' a:U k,(ENNReal.ofReal a.1.2)^n):=by simp_rw [mul_pow,ENNReal.tsum_mul_left]
      _ ≤ _:=by rw [mul_div_assoc];exact mul_le_mul_right Hsmall _
  have HT:Tendsto (fun k=> (6:ℝ≥0∞)^n*(μ k) univ/c) atTop (𝓝 0):=by
    have HB:Tendsto (fun k=> (6:ℝ≥0∞)^n*(μ k) univ) atTop (𝓝 0):=by
      simpa [Function.comp_def] using ((ENNReal.continuous_const_mul (a:=(6:ℝ≥0∞)^n) (by simp)).continuousAt.tendsto.comp hM)
    simpa only [div_eq_mul_inv,zero_mul,Function.comp_def] using ((ENNReal.continuous_mul_const (a:=c⁻¹) (ENNReal.inv_ne_top.mpr hc.ne')).continuousAt.tendsto.comp HB)
  have hlim:liminf (fun k=>∑' a:U k,Metric.ediam (D k a)^(n:ℝ)) atTop≤0:=
    (liminf_le_liminf (Eventually.of_forall hcost)).trans_eq HT.liminf_eq
  exact le_antisymm (HC.trans hlim) (zero_le)

end
end R136

end

/-! ## R136.BVUpperDensityReverse -/

@[expose] public section
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1500000

/-- On any positive upper density stratum, a null set of the actual finite
measure is Hausdorff-null. Localized outer regularity and the already proved
vanishing-density Vitali budget give the reverse absolute continuity, not
just a global density estimate. -/
theorem hausdorff_null_of_measure_null_on_density {d:ℕ} (μ:Measure (X d))
    [IsFiniteMeasure μ] {c:ℝ≥0∞} (hc:0< c) (hct:c≠⊤) (n:ℕ)
    {S:Set (X d)} (hS:S⊆codimUpperDensitySet μ c n) (hN:μ S=0):μH[(n:ℝ)] S=0:=by
  let r(k:ℕ):ℝ:=1/((k:ℝ)+1)
  have hr(k:ℕ):0< r k:=by unfold r;positivity
  have H(k:ℕ):∃ O:Set (X d),S⊆O ∧ IsOpen O ∧ μ O< ENNReal.ofReal (r k):=by
    obtain ⟨O,hSO,hO,hμO⟩:=S.exists_isOpen_lt_of_lt (μ:=μ) (ENNReal.ofReal (r k))
      (show μ S< ENNReal.ofReal (r k) by rw [hN];exact ENNReal.ofReal_pos.mpr (hr k))
    exact ⟨O,hSO,hO,hμO⟩
  choose O hSO hO hμO using H
  let μ'(k:ℕ):Measure (X d):=μ.restrict (O k)
  have hM:Tendsto (fun k=>(μ' k) univ) atTop (𝓝 0):=by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (h:=fun k=>ENNReal.ofReal (r k)) ?_ (fun _=>zero_le) 
      (fun k=>by unfold μ';rw [Measure.restrict_apply_univ];exact (hμO k).le)
    simpa [r,Function.comp_def] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp tendsto_one_div_add_atTop_nhds_zero_nat
  apply hausdorff_null_of_vanishing_density_budget μ' hM r hr tendsto_one_div_add_atTop_nhds_zero_nat S hc hct n
  intro k x hx
  obtain ⟨ε,hε,hB⟩:=Metric.mem_nhds_iff.mp ((hO k).mem_nhds (hSO k hx))
  obtain ⟨s,hs,hsR,hsD⟩:=hS hx (min ε (r k)) (lt_min hε (hr k))
  refine ⟨s,hs,hsR.trans (min_le_right _ _),?_⟩
  unfold μ'
  rw [Measure.restrict_apply measurableSet_ball,inter_eq_left.mpr ((ball_subset_ball (hsR.trans (min_le_left _ _))).trans hB)]
  exact hsD

end
end R136

end

/-! ## R136.BVCoordinateFubini -/

@[expose] public section
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1200000

/-- Genuine coordinate splitting of Euclidean Lebesgue measure. -/
def coordSplit {n:ℕ} (i:Fin (n+1)):BVSpace (n+1) ≃ᵐ ℝ × (Fin n→ℝ):=
  ((MeasurableEquiv.toLp 2 ((Fin (n+1)) → ℝ)).symm).trans (MeasurableEquiv.piFinSuccAbove (fun _=>ℝ) i)

lemma coordSplit_preserving {n:ℕ} (i:Fin (n+1)):MeasurePreserving (coordSplit i):=
  (volume_preserving_piFinSuccAbove (fun _=>ℝ) i).comp (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp _)

def dropCoord {n:ℕ} (i:Fin (n+1)):BVSpace (n+1)→L[ℝ] BVSpace n:=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _:Fin n=>ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi (fun j:Fin n=> (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _:Fin (n+1)=>ℝ) (i.succAbove j)).comp
      (PiLp.continuousLinearEquiv 2 ℝ (fun _:Fin (n+1)=>ℝ)).toContinuousLinearMap))

lemma dropCoord_apply {n:ℕ} (i:Fin (n+1)) (x:BVSpace (n+1)) (j:Fin n):
    (dropCoord i x) j=x (i.succAbove j):=rfl

lemma coordSplit_drop {n:ℕ} (i:Fin (n+1)) (x:BVSpace (n+1)):
    (coordSplit i x).2=((MeasurableEquiv.toLp 2 ((Fin n) → ℝ)).symm) (dropCoord i x):=rfl

lemma dropCoord_quasiPreserving {n:ℕ} (i:Fin (n+1)):
    QuasiMeasurePreserving (dropCoord i) volume volume:=by
  have H:QuasiMeasurePreserving (fun x:BVSpace (n+1)=>(coordSplit i x).2) volume volume:=
    (quasiMeasurePreserving_snd (μ:=volume) (ν:=volume)).comp (coordSplit_preserving i).quasiMeasurePreserving
  have H':QuasiMeasurePreserving (((MeasurableEquiv.toLp 2 ((Fin n) → ℝ)).symm).symm ∘
      fun x:BVSpace (n+1)=>(coordSplit i x).2) volume volume:=
    (((EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin n)).symm _).quasiMeasurePreserving).comp H
  have he:(((MeasurableEquiv.toLp 2 ((Fin n) → ℝ)).symm).symm ∘ fun x:BVSpace (n+1)=>(coordSplit i x).2)=dropCoord i:=by
    funext x
    rw [Function.comp_apply,coordSplit_drop,MeasurableEquiv.symm_apply_apply]
  rwa [he] at H'

lemma dropCoord_null_preimage {n:ℕ} (i:Fin (n+1)) {S:Set (BVSpace n)}
    (hS:MeasurableSet S) (h0:volume S=0):
    volume (dropCoord i ⁻¹' S)=0:=
  (dropCoord_quasiPreserving i).preimage_null h0

lemma dropCoord_basis_zero {n:ℕ} (i:Fin (n+1)):
    dropCoord i (EuclideanSpace.single i (1:ℝ))=0:=by
  ext j
  rw [dropCoord_apply]
  simp [PiLp.single_apply,Fin.succAbove_ne i j]

lemma dropCoord_Hausdorff_null {n:ℕ} (i:Fin (n+1)) {K:Set (BVSpace (n+1))}
    (hK:μH[(n:ℝ)] K=0):volume (dropCoord i '' K)=0:=by
  let f:BVSpace (n+1)→L[ℝ] (Fin n→ℝ):=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _:Fin n=>ℝ)).toContinuousLinearMap.comp (dropCoord i)
  have H:=f.lipschitz.hausdorffMeasure_image_le (by positivity:0≤(n:ℝ)) K
  rw [hK,mul_zero] at H
  have h0:μH[(n:ℝ)] (f '' K)=0:=le_antisymm H (zero_le)
  have hV:volume (f '' K)=0:=by
    rwa [show (n:ℝ)=Fintype.card (Fin n) by simp,hausdorffMeasure_pi_real] at h0
  have hE:((MeasurableEquiv.toLp 2 ((Fin n) → ℝ)).symm) '' (dropCoord i '' K)=f '' K:=by
    rw [Set.image_image];rfl
  have H2:volume (((MeasurableEquiv.toLp 2 ((Fin n) → ℝ)).symm) ⁻¹' (f '' K))=0:=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin n)).quasiMeasurePreserving.preimage_null hV
  rw [←hE,((MeasurableEquiv.toLp 2 ((Fin n) → ℝ)).symm).injective.preimage_image] at H2
  exact H2

end
end R136

end

/-! ## R136.BVCoordinateLine -/

@[expose] public section
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1200000

def coordinateLine {n:ℕ} (i:Fin (n+1)) (z:Fin n→ℝ) (t:ℝ):BVSpace (n+1):=
  (coordSplit i).symm (t,z)

lemma coordinateLine_same {n:ℕ} (i:Fin (n+1)) (z:Fin n→ℝ) (t:ℝ):
    coordinateLine i z t i=t:=by
  change (i.insertNth (α:=fun _=>ℝ) t z) i=t
  exact i.insertNth_apply_same (α:=fun _=>ℝ) t z

lemma coordinateLine_other {n:ℕ} (i:Fin (n+1)) (z:Fin n→ℝ) (t:ℝ) (j:Fin n):
    coordinateLine i z t (i.succAbove j)=z j:=by
  change (i.insertNth (α:=fun _=>ℝ) t z) (i.succAbove j)=z j
  exact i.insertNth_apply_succAbove (α:=fun _=>ℝ) t z j

lemma coordinateLine_affine {n:ℕ} (i:Fin (n+1)) (z:Fin n→ℝ) (t:ℝ):
    coordinateLine i z t=coordinateLine i z 0+t • EuclideanSpace.single i (1:ℝ):=by
  ext j
  refine Fin.succAboveCases i ?_ (fun k=>?_) j
  · simp [coordinateLine_same,PiLp.single_apply]
  · simp [coordinateLine_other,PiLp.single_apply,Fin.succAbove_ne i _]

lemma coordinateLine_deriv {n:ℕ} (i:Fin (n+1)) (z:Fin n→ℝ) (t:ℝ):
    HasDerivAt (coordinateLine i z) (EuclideanSpace.single i 1:BVSpace (n+1)) t:=by
  rw [show coordinateLine i z=(fun t=>coordinateLine i z 0+t • EuclideanSpace.single i (1:ℝ)) from funext (coordinateLine_affine i z)]
  simpa using (((hasDerivAt_id t).smul_const (EuclideanSpace.single i (1:ℝ))).const_add (coordinateLine i z 0))

lemma coordinateLine_test_deriv {n:ℕ} (i:Fin (n+1)) (z:Fin n→ℝ)
    {φ:BVSpace (n+1)→ℝ} (hφ:ContDiff ℝ 1 φ) (t:ℝ):
    HasDerivAt (fun s=>φ (coordinateLine i z s)) (fderiv ℝ φ (coordinateLine i z t) (EuclideanSpace.single i 1)) t:=
  ((hφ.differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt t (coordinateLine_deriv i z t))

lemma coordinateLine_test_FTC {n:ℕ} (i:Fin (n+1)) (z:Fin n→ℝ)
    {φ:BVSpace (n+1)→ℝ} (hφ:ContDiff ℝ 1 φ) {a b:ℝ} (hab:a≤ b):
    (∫ t in Ioo a b,fderiv ℝ φ (coordinateLine i z t) (EuclideanSpace.single i 1))=
      φ (coordinateLine i z b)-φ (coordinateLine i z a):=by
  have hC:Continuous (fun t=>fderiv ℝ φ (coordinateLine i z t) (EuclideanSpace.single i 1)):=by
    have hline:Continuous (coordinateLine i z):=by
      rw [show coordinateLine i z=(fun t=>coordinateLine i z 0+t • EuclideanSpace.single i (1:ℝ)) from funext (coordinateLine_affine i z)]
      fun_prop
    exact ((hφ.continuous_fderiv (by norm_num)).comp hline).clm_apply continuous_const
  rw [←integral_Ioc_eq_integral_Ioo,←intervalIntegral.integral_of_le hab]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _=>coordinateLine_test_deriv i z hφ t)
    (hC.intervalIntegrable a b)

end
end R136

end

/-! ## R136.BVLevelSetsQuantitative -/

@[expose] public section
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1800000

lemma layerEnergy_liminf_integral_bound {d:ℕ} {u:BVSpace d→ℝ} (hu:LocallyIntegrable u volume)
    (G:PolarGradient univ u):
    (∫⁻ t:ℝ,liminf (fun n=>layerEnergy u n t) atTop)≤2*G.mass univ:=
  (lintegral_liminf_le (layerEnergy_measurable hu)).trans
    (liminf_le_of_frequently_le' (Eventually.of_forall (layerEnergy_integral_bound hu G)).frequently)

theorem actualBV_superlevel_perimeter_bound {d:ℕ} {u:BVSpace d→ℝ}
    (hu:LocallyIntegrable u volume) (G:PolarGradient univ u) (t:ℝ)
    (ht:liminf (fun n=>layerEnergy u n t) atTop<⊤) (htn:∀ᵐ x ∂volume,u x≠t)
    {δ:ℝ} (hδ:0<δ):
    ∃ H:PolarGradient univ (superlevelIndicator u t),
      H.mass univ≤ ENNReal.ofReal (3*(d:ℝ)*((liminf (fun n=>layerEnergy u n t) atTop).toReal+δ)):=by
  let E:=liminf (fun n=>layerEnergy u n t) atTop
  let C:=E.toReal+δ
  have hC:0≤ C:=by unfold C;positivity
  have hlt:E< ENNReal.ofReal C:=by
    have HH:ENNReal.ofReal C=E+ENNReal.ofReal δ:=by
      unfold C
      rw [ENNReal.ofReal_add ENNReal.toReal_nonneg hδ.le,ENNReal.ofReal_toReal ht.ne]
    rw [HH]
    exact ENNReal.lt_add_right ht.ne (ENNReal.ofReal_pos.mpr hδ).ne'
  have hfreq:∃ᶠ n:ℕ in atTop,layerEnergy u n t< ENNReal.ofReal C:=frequently_lt_of_liminf_lt (by isBoundedDefault) hlt
  have hLoc:=superlevelIndicator_locallyIntegrable hu t
  obtain ⟨H,hH⟩:=actualGradient_of_sup_actions (superlevelIndicator u t) hLoc (fun _=>C) (fun _=>hC) (by
    intro i φ B hB hb
    let v:=EuclideanSpace.single i (1:ℝ)
    have hv:‖v‖=1:=by simp [v]
    change ‖-(∫ x,superlevelIndicator u t x*fderiv ℝ φ.1 x v)‖≤ C*B
    rw [norm_neg]
    apply le_of_tendsto_of_frequently (layerApprox_test_tends hu htn φ.1 φ.2.1 φ.2.2 v).norm
    apply hfreq.mono
    intro n hn
    have hSm:=layerApprox_smooth hu n t
    have hEnergy:=layerApprox_energy_integrable hu G n t
    have hEn:(∫ x,‖fderiv ℝ (layerApprox u n t) x‖) ≤ C:=by
      have HH:=ENNReal.toReal_mono ENNReal.ofReal_ne_top hn.le
      rwa [ENNReal.toReal_ofReal hC,←show ENNReal.ofReal (∫ x,‖fderiv ℝ (layerApprox u n t) x‖)=layerEnergy u n t from by
        rw [ofReal_integral_eq_lintegral_ofReal hEnergy (Eventually.of_forall fun _=>norm_nonneg _)]
        simp_rw [layerApprox_deriv_energy hu];rfl,ENNReal.toReal_ofReal (integral_nonneg fun _=>norm_nonneg _)] at HH
    rw [smooth_test_ibp hSm (φ.2.1.of_le (by norm_num)) φ.2.2 v,norm_neg]
    refine (norm_integral_le_integral_norm _).trans ?_
    calc
      _ ≤ ∫ x,B*‖fderiv ℝ (layerApprox u n t) x‖:=by
        apply integral_mono_of_nonneg (Eventually.of_forall fun _=>norm_nonneg _) (hEnergy.const_mul B)
        apply Eventually.of_forall
        intro x
        change ‖fderiv ℝ (layerApprox u n t) x v *φ.1 x‖ ≤ B*‖fderiv ℝ (layerApprox u n t) x‖
        rw [norm_mul]
        have Hderiv:‖fderiv ℝ (layerApprox u n t) x v‖≤‖fderiv ℝ (layerApprox u n t) x‖:=
          (ContinuousLinearMap.le_opNorm _ _).trans_eq (by rw [hv,mul_one])
        exact (mul_le_mul Hderiv (show ‖φ.1 x‖≤ B from hb x) (norm_nonneg _) (norm_nonneg _)).trans_eq (mul_comm _ _)
      _ = B*(∫ x,‖fderiv ℝ (layerApprox u n t) x‖):=integral_const_mul _ _
      _ ≤ B*C:=mul_le_mul_of_nonneg_left hEn hB
      _ = C*B:=mul_comm _ _)
  refine ⟨H,hH.trans_eq ?_⟩
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [show (d:ℝ≥0∞)=ENNReal.ofReal (d:ℝ) by simp,←ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

end
end R136

end

/-! ## R136.BVHighLevelSmallPerimeter -/

@[expose] public section
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1500000

/-- Arbitrarily high actual superlevels can be chosen with arbitrarily small
actual perimeter. This follows from the integrated ramp bound and the
quantitative distributional closure theorem. -/
theorem actualBV_high_level_small_perimeter {d:ℕ} {u:BVSpace d→ℝ}
    (hu:LocallyIntegrable u volume) (G:PolarGradient univ u)
    (R:ℝ) {η:ℝ} (hη:0<η):
    ∃ t:ℝ,R< t ∧ ∃ H:PolarGradient univ (superlevelIndicator u t),
      H.mass univ≤ ENNReal.ofReal (6*(d:ℝ)*η):=by
  let F:=fun t:ℝ=>liminf (fun n=>layerEnergy u n t) atTop
  have hF:Measurable F:=Measurable.liminf (layerEnergy_measurable hu)
  have hInt:(∫⁻ t:ℝ,F t)<⊤:=(layerEnergy_liminf_integral_bound hu G).trans_lt (ENNReal.mul_lt_top (by norm_num) G.finite)
  let B:Set ℝ:={t|ENNReal.ofReal η≤ F t}
  let J:=Ioi R\B
  have hB:MeasurableSet B:=measurableSet_le measurable_const hF
  have hJ:MeasurableSet J:=measurableSet_Ioi.diff hB
  have hBfin:volume B<⊤:=
    (meas_ge_le_lintegral_div (μ:=volume) hF.aemeasurable (ENNReal.ofReal_pos.mpr hη).ne' ENNReal.ofReal_ne_top).trans_lt
      (ENNReal.div_lt_top hInt.ne (ENNReal.ofReal_pos.mpr hη).ne')
  have hJne:volume J≠0:=by
    intro h0
    have hsub:Ioi R⊆J∪B:=fun t ht=>by
      by_cases h:t∈B
      · exact Or.inr h
      · exact Or.inl ⟨ht,h⟩
    have H:volume (Ioi R)≤ volume J+volume B:=(measure_mono hsub).trans (measure_union_le J B)
    rw [Real.volume_Ioi,h0,zero_add] at H
    exact (not_le_of_gt hBfin) H
  letI:NeBot (ae (volume.restrict J)):=ae_restrict_neBot.mpr hJne
  obtain ⟨t,ht,hne⟩:=((ae_restrict_mem (μ:=volume) hJ).and
    (ae_restrict_of_ae (ae_superlevel_nonatom hu.aestronglyMeasurable.aemeasurable))).exists
  have htR:R< t:=ht.1
  have hFlt:F t< ENNReal.ofReal η:=lt_of_not_ge ht.2
  obtain ⟨H,hH⟩:=actualBV_superlevel_perimeter_bound hu G t (hFlt.trans ENNReal.ofReal_lt_top) hne hη
  refine ⟨t,htR,H,hH.trans ?_⟩
  apply ENNReal.ofReal_le_ofReal
  have hFreal:(F t).toReal≤η:=(ENNReal.toReal_mono ENNReal.ofReal_ne_top hFlt.le).trans_eq (ENNReal.toReal_ofReal hη.le)
  nlinarith [show 0≤(d:ℝ) by positivity]

end
end R136

end

/-! ## R136.BVDenseSuperlevels -/

@[expose] public section
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1700000

abbrev RationalInterval:= {q:ℚ×ℚ // q.1< q.2}

lemma actualBV_goodLevel_in_interval {d:ℕ} {u:BVSpace d→ℝ}
    (hu:LocallyIntegrable u volume) (G:PolarGradient univ u) {a b:ℝ} (hab:a< b):
    ∃ t:ℝ,a< t ∧ t< b ∧ Nonempty (PolarGradient univ (superlevelIndicator u t)):=by
  let I:=Ioo a b
  have hI:0< volume I:=by unfold I;rw [Real.volume_Ioo];exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)
  letI:NeBot (ae (volume.restrict I)):=ae_restrict_neBot.mpr hI.ne'
  obtain ⟨t,ht,hG⟩:=((ae_restrict_mem (μ:=volume) (s:=I) measurableSet_Ioo).and
    (ae_restrict_of_ae (actualBV_superlevel_perimeter_ae hu G))).exists
  exact ⟨t,ht.1,ht.2,hG⟩

/-- For every measure annihilating sets of finite codimension-one Hausdorff
measure, a countable dense system of genuine superlevel indicators has strong
approximate density zero or one almost everywhere. -/
theorem actualBV_dense_good_levels_ae {n:ℕ} {u:BVSpace (n+1)→ℝ}
    (hm:Measurable u) (hu:LocallyIntegrable u volume) (G:PolarGradient univ u)
    (ν:Measure (BVSpace (n+1))) (hν:∀ A:Set (BVSpace (n+1)),μH[(n:ℝ)] A<⊤→ν A=0):
    ∃ t:RationalInterval→ℝ,
      (∀ a b:ℝ,a< b→∃ i:RationalInterval,a< t i ∧ t i< b) ∧
      ∀ᵐ x ∂ν,∀ i:RationalInterval,
        strongApproxValue (superlevelIndicator u (t i)) x 0 ∨
        strongApproxValue (superlevelIndicator u (t i)) x 1:=by
  have H(i:RationalInterval):∃ t:ℝ,(i.1.1:ℝ)< t ∧ t<(i.1.2:ℝ) ∧
      Nonempty (PolarGradient univ (superlevelIndicator u t)):=
    actualBV_goodLevel_in_interval hu G (by exact_mod_cast i.2)
  choose t ht1 ht2 hG using H
  refine ⟨t,?_,?_⟩
  · intro a b hab
    obtain ⟨q,hq1,hq2⟩:=exists_rat_btwn hab
    obtain ⟨r,hr1,hr2⟩:=exists_rat_btwn hq2
    let i:RationalInterval:=⟨(q,r),by exact_mod_cast hr1⟩
    exact ⟨i,hq1.trans (ht1 i),(ht2 i).trans hr2⟩
  have hi(i:RationalInterval):∀ᵐ x ∂ν,
      strongApproxValue (superlevelIndicator u (t i)) x 0∨strongApproxValue (superlevelIndicator u (t i)) x 1:=by
    let E:Set (BVSpace (n+1)):={x|t i< u x}
    have hE:MeasurableSet E:=measurableSet_lt measurable_const hm
    have he:superlevelIndicator u (t i)=setIndicator E:=by
      funext x
      unfold superlevelIndicator setIndicator E
      by_cases hx:t i< u x <;> simp [hx]
    obtain ⟨Gi⟩:=hG i
    rw [he] at Gi
    obtain ⟨A,hA,hc⟩:=actualPerimeter_indicator_bad_cover hE Gi
    have hNull:ν (⋃k,A k)=0:=measure_iUnion_null (fun k=>hν _ (hA k))
    have H:∀ᵐ x ∂ν,x∉⋃k,A k:=by
      rw [ae_iff]
      have ee:{x|¬x∉⋃k,A k}=⋃k,A k:=by ext x;simp only [mem_setOf_eq,not_not]
      rw [ee]
      exact hNull
    filter_upwards [H] with x hx
    rw [he]
    exact hc x hx
  exact ae_all_iff.mpr hi

end
end R136

end

/-! ## R136.BVApproxValueOrder -/

@[expose] public section
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1600000

lemma posAvg_const {d:ℕ} (x:BVSpace d) {r:ℝ} (hr:0< r) (c:ℝ≥0∞):
    posBallAvg (fun _=>c) x r=c:=by
  unfold posBallAvg
  rw [lintegral_const,Measure.restrict_apply_univ]
  exact ENNReal.mul_div_cancel_right (measure_ball_pos volume x hr).ne' measure_ball_lt_top.ne

lemma posAvg_add {d:ℕ} {f g:BVSpace d→ℝ≥0∞} (hf:AEMeasurable f volume) (x:BVSpace d) (r:ℝ):
    posBallAvg (fun y=>f y+g y) x r=posBallAvg f x r+posBallAvg g x r:=by
  unfold posBallAvg
  rw [lintegral_add_left' hf.restrict,ENNReal.add_div]

lemma posAvg_mul_const {d:ℕ} {f:BVSpace d→ℝ≥0∞} (hf:AEMeasurable f volume)
    (x:BVSpace d) (r:ℝ) (C:ℝ≥0∞):
    posBallAvg (fun y=>C*f y) x r=C*posBallAvg f x r:=by
  unfold posBallAvg
  rw [lintegral_const_mul'' _ hf.restrict,mul_div_assoc]

/-- Ordering of true strong approximate values from pointwise ordering of
locally integrable functions, independent of a BV structure theorem. -/
theorem strongApproxValue_order {d:ℕ} {u w:BVSpace d→ℝ} (hu:LocallyIntegrable u volume)
    {x:BVSpace d} {L M:ℝ} (huw:∀ y,u y≤ w y) (hL:strongApproxValue u x L) (hM:strongApproxValue w x M):
    L≤ M:=by
  by_contra h
  have hlt:0< L-M:=sub_pos.mpr (lt_of_not_ge h)
  have H(r:ℝ) (hr:0< r):ENNReal.ofReal (L-M)≤
      posBallAvg (fun y=>ENNReal.ofReal |u y-L|) x r+
      posBallAvg (fun y=>ENNReal.ofReal |w y-M|) x r:=by
    have hm : AEMeasurable (fun y => ENNReal.ofReal |u y-L|) volume := by
      have H : AEMeasurable (fun y => ENNReal.ofReal |(u - (fun _ : BVSpace d => L)) y|) volume :=
        (hu.aestronglyMeasurable.aemeasurable.sub aemeasurable_const).abs.ennreal_ofReal
      exact H.congr (Eventually.of_forall (fun y => by simp only [Pi.sub_apply]))
    rw [←posAvg_add hm,←posAvg_const x hr (ENNReal.ofReal (L-M))]
    unfold posBallAvg
    apply mul_le_mul_left
    apply lintegral_mono
    intro y
    change ENNReal.ofReal (L-M)≤ ENNReal.ofReal |u y-L|+ENNReal.ofReal |w y-M|
    rw [←ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (by linarith [neg_abs_le (u y-L),le_abs_self (w y-M),huw y])
  have hT:Tendsto (fun r=>posBallAvg (fun y=>ENNReal.ofReal |u y-L|) x r+
      posBallAvg (fun y=>ENNReal.ofReal |w y-M|) x r) (𝓝[>] (0:ℝ)) (𝓝 0):=by
    simpa using hL.add hM
  have HC:ENNReal.ofReal (L-M)≤0:=ge_of_tendsto hT ((show ∀ᶠ r:ℝ in 𝓝[>] (0:ℝ),0< r from self_mem_nhdsWithin).mono H)
  exact (not_le_of_gt (ENNReal.ofReal_pos.mpr hlt)) HC

lemma strongApproxValue_const {d:ℕ} (x:BVSpace d) (c:ℝ):
    strongApproxValue (fun _=>c) x c:=by
  unfold strongApproxValue
  apply tendsto_const_nhds.congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  simp_rw [_root_.sub_self,abs_zero,ENNReal.ofReal_zero]
  exact (posAvg_const x hr 0).symm

end
end R136

end

/-! ## R136.BVBoundedApproxReconstruct -/

@[expose] public section
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 2000000

lemma local_abs_sub_integrable {d:ℕ} {u:BVSpace d→ℝ} (hu:LocallyIntegrable u volume) (L:ℝ):
    LocallyIntegrable (fun y=>|u y-L|) volume:=by
  have he : (fun y => |u y-L|) = (fun y => |((u - (fun _ : BVSpace d => L)) : BVSpace d → ℝ) y|) := by funext y; rw [Pi.sub_apply]
  rw [he]
  simpa only [Real.norm_eq_abs] using locallyIntegrableOn_univ.mp ((hu.sub (locallyIntegrable_const L)).locallyIntegrableOn univ).norm

lemma realBallMean_nonnegative {d:ℕ} {u:BVSpace d→ℝ} (hu:∀y,0≤ u y) (x:BVSpace d) (r:ℝ):
    0≤ realBallMean u x r:=mul_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg) (integral_nonneg hu)

lemma strong_real_mean_error_tendsto {d:ℕ} {u:BVSpace d→ℝ} (hu:LocallyIntegrable u volume) {x:BVSpace d} {L:ℝ}
    (h:strongApproxValue u x L):
    Tendsto (realBallMean (fun y=>|u y-L|) x) (𝓝[>] (0:ℝ)) (𝓝 0):=by
  have HI:=local_abs_sub_integrable hu L
  have H:∀ᶠ r:ℝ in 𝓝[>] (0:ℝ),(posBallAvg (fun y=>ENNReal.ofReal |u y-L|) x r).toReal=
      realBallMean (fun y=>|u y-L|) x r:=by
    filter_upwards [self_mem_nhdsWithin] with r hr
    rw [posBallAvg_real_local HI (fun _=>abs_nonneg _) x hr,ENNReal.toReal_ofReal (realBallMean_nonnegative (fun _=>abs_nonneg _) x r)]
  have HT: Tendsto (fun r=>(posBallAvg (fun y=>ENNReal.ofReal |u y-L|) x r).toReal) (𝓝[>] (0:ℝ)) (𝓝 0):=by
    simpa [Function.comp_def] using (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp h
  exact HT.congr' H

lemma strong_of_real_mean_error_tendsto {d:ℕ} {u:BVSpace d→ℝ} (hu:LocallyIntegrable u volume) {x:BVSpace d} {L:ℝ}
    (h:Tendsto (realBallMean (fun y=>|u y-L|) x) (𝓝[>] (0:ℝ)) (𝓝 0)):
    strongApproxValue u x L:=by
  have HI:=local_abs_sub_integrable hu L
  have H:∀ᶠ r:ℝ in 𝓝[>] (0:ℝ),ENNReal.ofReal (realBallMean (fun y=>|u y-L|) x r)=
      posBallAvg (fun y=>ENNReal.ofReal |u y-L|) x r:=by
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact (posBallAvg_real_local HI (fun _=>abs_nonneg _) x hr).symm
  have HT:Tendsto (fun r=>ENNReal.ofReal (realBallMean (fun y=>|u y-L|) x r)) (𝓝[>] (0:ℝ)) (𝓝 0):=by
    simpa [Function.comp_def] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp h
  exact HT.congr' H

lemma realBallMean_affine_bound {d:ℕ} {a b z:BVSpace d→ℝ}
    (ha:LocallyIntegrable a volume) (hb:LocallyIntegrable b volume) (hz:LocallyIntegrable z volume)
    (c M:ℝ) (h:∀y,z y≤ c+M*(a y+b y)) (x:BVSpace d) {r:ℝ} (hr:0< r):
    realBallMean z x r≤ c+M*(realBallMean a x r+realBallMean b x r):=by
  let μ:=volume.restrict (ball x r)
  let V:ℝ:=(volume (ball x r)).toReal
  have hV:0< V:=ENNReal.toReal_pos (measure_ball_pos volume x hr).ne' measure_ball_lt_top.ne
  letI:IsFiniteMeasure μ:=⟨by unfold μ;rw [Measure.restrict_apply_univ];exact measure_ball_lt_top⟩
  have hIa:Integrable a μ:=localIntegrable_ball ha x r
  have hIb:Integrable b μ:=localIntegrable_ball hb x r
  have hIz:Integrable z μ:=localIntegrable_ball hz x r
  have H:∫ y,z y ∂μ ≤ ∫ y,c+M*(a y+b y) ∂μ:=
    integral_mono hIz ((integrable_const _).add ((hIa.add hIb).const_mul _)) h
  unfold realBallMean
  change V⁻¹*(∫ y,z y ∂μ)≤ c+M*(V⁻¹*(∫ y,a y ∂μ)+V⁻¹*(∫ y,b y ∂μ))
  refine (mul_le_mul_of_nonneg_left H (inv_nonneg.mpr hV.le)).trans_eq ?_
  change V⁻¹*(∫ y,c+M*(a+b) y ∂μ)=_
  rw [integral_add (integrable_const _) ((hIa.add hIb).const_mul _),integral_const,smul_eq_mul,Measure.real_def,Measure.restrict_apply_univ,
    integral_const_mul]
  change V⁻¹*(V*c+M*(∫ y,a y+b y ∂μ))=_
  rw [integral_add hIa hIb]
  change V⁻¹*(V*c+M*((∫ y,a y ∂μ)+(∫ y,b y ∂μ)))=_
  field_simp [hV.ne'] <;> ring

/-- Countably dense superlevel strong density zero/one reconstructs a finite
strong approximate value for every bounded, locally integrable real function. -/
theorem strong_approx_of_dense_bounded_levels {d:ℕ} {u:BVSpace d→ℝ} (hu:LocallyIntegrable u volume)
    {M:ℝ} (hM:0≤ M) (hb:∀y,|u y|≤ M) (x:BVSpace d)
    {ι:Type*} (t:ι→ℝ) (hDense:∀ a b:ℝ,a< b→∃ i:ι,a< t i ∧ t i< b)
    (hLevel:∀ i:ι,strongApproxValue (superlevelIndicator u (t i)) x 0 ∨
      strongApproxValue (superlevelIndicator u (t i)) x 1):
    ∃ L:ℝ,strongApproxValue u x L:=by
  let S:Set ℝ:={s|∃i:ι,t i=s ∧ strongApproxValue (superlevelIndicator u (t i)) x 1}
  have hbelow(i:ι) (hi:t i< -M):t i∈S:=by
    refine ⟨i,rfl,?_⟩
    have H:superlevelIndicator u (t i)=fun _=>1:=by
      funext y
      unfold superlevelIndicator
      rw [if_pos (hi.trans_le (abs_le.mp (hb y)).1)]
    rw [H]
    exact strongApproxValue_const x 1
  have hS:S.Nonempty:=by
    obtain ⟨i,hi1,hi2⟩:=hDense (-M-2) (-M-1) (by linarith)
    exact ⟨t i,hbelow i (hi2.trans (by linarith))⟩
  have hUpper:∀s∈S,s≤ M:=by
    rintro s ⟨i,his,hi⟩
    by_contra hn
    have H:superlevelIndicator u (t i)=fun _=>0:=by
      funext y
      unfold superlevelIndicator
      rw [if_neg (not_lt_of_ge ((abs_le.mp (hb y)).2.trans (by linarith)))]
    rw [H] at hi
    have HC:=strongApproxValue_order (locallyIntegrable_const (0:ℝ)) (fun _=>le_rfl)
      hi (strongApproxValue_const x 0)
    norm_num at HC
  have hSM:BddAbove S:=⟨M,hUpper⟩
  let L:=sSup S
  have hLM:L≤ M:=csSup_le hS hUpper
  have hLM':-M≤ L:=by
    by_contra hn
    have hlt:L< -M:=lt_of_not_ge hn
    obtain ⟨i,hi1,hi2⟩:=hDense L (-M) hlt
    exact (not_lt_of_ge (le_csSup hSM (hbelow i hi2))) hi1
  refine ⟨L,strong_of_real_mean_error_tendsto hu ?_⟩
  refine tendsto_order.mpr ⟨?_,?_⟩
  · intro a ha
    exact Eventually.of_forall (fun r=>ha.trans_le (realBallMean_nonnegative (fun _=>abs_nonneg _) x r))
  · intro b hb'
    let ε:ℝ:=b/2
    have hε:0<ε:=by unfold ε;positivity
    obtain ⟨s,hs,hsL⟩:=exists_lt_of_lt_csSup hS (sub_lt_self L hε)
    obtain ⟨i,his,hI⟩:=hs
    obtain ⟨j,hjL,hj⟩:=hDense L (L+ε) (lt_add_of_pos_right L hε)
    have hJ:strongApproxValue (superlevelIndicator u (t j)) x 0:=by
      rcases hLevel j with h|h
      · exact h
      · exact (not_lt_of_ge (le_csSup hSM (show t j∈S from ⟨j,rfl,h⟩)) hjL).elim
    let e1:=fun y=>|superlevelIndicator u (t i) y-1|
    let e2:=fun y=>|superlevelIndicator u (t j) y-0|
    have h1:=strong_real_mean_error_tendsto (superlevelIndicator_locallyIntegrable hu (t i)) hI
    have h2:=strong_real_mean_error_tendsto (superlevelIndicator_locallyIntegrable hu (t j)) hJ
    have hBox(y:BVSpace d):|u y-L|≤ε+2*M*(e1 y+e2 y):=by
      by_cases hi:t i< u y
      · by_cases hj':t j< u y
        · have H1:0≤ e1 y:=abs_nonneg _
          have H2:e2 y=1:=by simp [e2,superlevelIndicator,hj']
          have H3:|u y-L|≤2*M:=by
            rw [abs_le]
            constructor <;> linarith [(abs_le.mp (hb y)).1,(abs_le.mp (hb y)).2]
          rw [H2]
          nlinarith [mul_nonneg hM H1]
        · have H1:|u y-L|≤ε:=by
            rw [abs_le]
            constructor <;> linarith [le_of_not_gt hj']
          exact H1.trans (le_add_of_nonneg_right (by unfold e1 e2;positivity))
      · have H1:e1 y=1:=by simp [e1,superlevelIndicator,hi]
        have H2:0≤ e2 y:=abs_nonneg _
        have H3:|u y-L|≤2*M:=by
          rw [abs_le]
          constructor <;> linarith [(abs_le.mp (hb y)).1,(abs_le.mp (hb y)).2]
        rw [H1]
        nlinarith [mul_nonneg hM H2]
    have HT:Tendsto (fun r=>ε+2*M*(realBallMean e1 x r+realBallMean e2 x r)) (𝓝[>] (0:ℝ)) (𝓝 ε):=by
      simpa only [add_zero,mul_zero] using (tendsto_const_nhds (x:=ε)).add
        ((tendsto_const_nhds (x:=2*M)).mul (h1.add h2))
    filter_upwards [HT.eventually (Iio_mem_nhds (show ε< b by unfold ε;linarith)),self_mem_nhdsWithin] with r hr hr0
    exact (realBallMean_affine_bound (local_abs_sub_integrable (superlevelIndicator_locallyIntegrable hu _) 1)
      (local_abs_sub_integrable (superlevelIndicator_locallyIntegrable hu _) 0) (local_abs_sub_integrable hu L)
      ε (2*M) hBox x hr0).trans_lt hr

end
end R136

end

/-! ## R136.BVInfiniteApproxNull -/

@[expose] public section
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1900000

def approxPlusInfinity {d:ℕ} (u:BVSpace d→ℝ):Set (BVSpace d):=
  {x|∀ t:ℝ,strongApproxValue (superlevelIndicator u t) x 1}

lemma indicator_mean_tends_one {d:ℕ} {E:Set (BVSpace d)} (hE:MeasurableSet E) (x:BVSpace d)
    (h:strongApproxValue (setIndicator E) x 1):
    Tendsto (realBallMean (setIndicator E) x) (𝓝[>] (0:ℝ)) (𝓝 1):=by
  have HT:=strong_real_mean_error_tendsto (setIndicator_localIntegrable hE) h
  have hEq:(fun y:BVSpace d=>|setIndicator E y-1|)=(fun y=>1-setIndicator E y):=by
    funext y
    rw [abs_of_nonpos (sub_nonpos.mpr (setIndicator_bounds E y).2),neg_sub]
  rw [hEq] at HT
  have hT:Tendsto (fun r=>1-realBallMean (setIndicator E) x r) (𝓝[>] (0:ℝ)) (𝓝 0):=
    HT.congr' ((show ∀ᶠ r:ℝ in 𝓝[>] (0:ℝ),0< r from self_mem_nhdsWithin).mono
      (fun r hr=>setIndicator_complement_mean hE x hr))
  simpa using (tendsto_const_nhds (x:=(1:ℝ))).sub hT

lemma superlevel_mean_large_radius_bound {d:ℕ} {u:BVSpace d→ℝ} (hm:Measurable u) (hu:Integrable u volume)
    (x:BVSpace d) {r t:ℝ} (hr:0< r) (ht:0< t):
    realBallMean (setIndicator {y|t< u y}) x r ≤ (∫ y,‖u y‖)/(t*(volume (ball x r)).toReal):=by
  let E:Set (BVSpace d):={y|t< u y}
  let μ:=volume.restrict (ball x r)
  let V:ℝ:=(volume (ball x r)).toReal
  have hE:MeasurableSet E:=measurableSet_lt measurable_const hm
  have hV:0< V:=ENNReal.toReal_pos (measure_ball_pos volume x hr).ne' measure_ball_lt_top.ne
  have hI:Integrable (setIndicator E) μ:=localIntegrable_ball (setIndicator_localIntegrable hE) x r
  have hPt(y:BVSpace d):setIndicator E y≤‖u y‖/t:=by
    unfold setIndicator E
    by_cases hy:t< u y
    · rw [indicator_of_mem (show y∈{z|t< u z} from hy)]
      exact (le_div_iff₀ ht).mpr (by rw [one_mul,Real.norm_eq_abs];exact hy.le.trans (le_abs_self _))
    · rw [indicator_of_notMem (show y∉{z|t< u z} from hy)]
      exact div_nonneg (norm_nonneg _) ht.le
  have hU:∫ y,setIndicator E y ∂μ ≤ (∫ y,‖u y‖)/t:=by
    calc
      _ ≤ ∫ y,‖u y‖/t ∂μ:=integral_mono hI (hu.norm.integrableOn.div_const _) hPt
      _ = (∫ y,‖u y‖ ∂μ)/t:=integral_div _ _
      _ ≤ _:=div_le_div_of_nonneg_right (setIntegral_le_integral hu.norm (Eventually.of_forall fun _=>norm_nonneg _)) ht.le
  unfold realBallMean
  change V⁻¹*(∫ y,setIndicator E y ∂μ)≤(∫ y,‖u y‖)/(t*V)
  exact (mul_le_mul_of_nonneg_left hU (inv_nonneg.mpr hV.le)).trans_eq (by rw [div_eq_mul_inv,div_eq_mul_inv,mul_inv_rev];ring)

/-- The set where an integrable BV function has strong approximate +∞
value has zero codimension-one Hausdorff measure. High level sets of
vanishing actual perimeter force a half-density ball of vanishing radius;
the varying-measure Vitali budget then vanishes. -/
theorem actualBV_plusInfinity_hausdorff_null {n:ℕ} {u:BVSpace (n+1)→ℝ} (hm:Measurable u)
    (hu:Integrable u volume) (G:PolarGradient univ u):
    μH[(n:ℝ)] (approxPlusInfinity u)=0:=by
  let r(k:ℕ):ℝ:=1/((k:ℝ)+1)
  have hr(k:ℕ):0< r k:=by unfold r;positivity
  let V(k:ℕ):ℝ:=(volume (ball (0:BVSpace (n+1)) (r k))).toReal
  have hV(k:ℕ):0< V k:=ENNReal.toReal_pos (measure_ball_pos volume _ (hr k)).ne' measure_ball_lt_top.ne
  let R(k:ℕ):ℝ:=1+4*(∫ x,‖u x‖)/V k
  have hR(k:ℕ):0< R k:=by unfold R;positivity
  choose t ht H hH using (fun k:ℕ=>actualBV_high_level_small_perimeter hu.locallyIntegrable G (R k) (hr k))
  let E(k:ℕ):Set (BVSpace (n+1)):={y|t k< u y}
  have hE(k:ℕ):MeasurableSet (E k):=measurableSet_lt measurable_const hm
  have he(k:ℕ):superlevelIndicator u (t k)=setIndicator (E k):=by
    funext y
    unfold superlevelIndicator E setIndicator
    by_cases h:t k< u y <;> simp [h]
  let P(k:ℕ):PolarGradient univ (setIndicator (E k)):=he k ▸ H k
  have hPm(k:ℕ):(P k).mass univ≤ ENNReal.ofReal (6*((n+1:ℕ):ℝ)*r k):=by
    change (he k ▸ H k : PolarGradient univ (setIndicator (E k))).mass univ≤_
    generalize he k = h
    cases h
    exact hH k
  have hMt:Tendsto (fun k=>(P k).mass univ) atTop (𝓝 0):=by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (h:=fun k=>ENNReal.ofReal (6*((n+1:ℕ):ℝ)*r k)) ?_ (fun _=>zero_le) hPm
    have HT:Tendsto (fun k=>6*((n+1:ℕ):ℝ)*r k) atTop (𝓝 0):=by
      simpa [r] using (tendsto_const_nhds (x:=6*((n+1:ℕ):ℝ))).mul tendsto_one_div_add_atTop_nhds_zero_nat
    simpa [Function.comp_def] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp HT
  let c:ℝ≥0∞:=ENNReal.ofReal ((1/4:ℝ)*(unitVolume (n+1)).toReal/(2^(n+1)*2^n))
  have hVol:0<(unitVolume (n+1)).toReal:=ENNReal.toReal_pos (unitVolume_pos (n+1)).ne' (unitVolume_ne_top (n+1))
  have hc:0< c:=ENNReal.ofReal_pos.mpr (by positivity)
  apply hausdorff_null_of_vanishing_density_budget (fun k=>(P k).mass) hMt (fun k=>2*r k)
    (fun k=>mul_pos (by norm_num) (hr k))
    (by simpa [r] using (tendsto_const_nhds (x:=(2:ℝ))).mul tendsto_one_div_add_atTop_nhds_zero_nat)
    (approxPlusInfinity u) hc ENNReal.ofReal_ne_top n
  intro k x hx
  let p:=realBallMean (setIndicator (E k)) x
  have hp:Tendsto p (𝓝[>] (0:ℝ)) (𝓝 1):=by
    apply indicator_mean_tends_one (hE k)
    rw [←he]
    exact hx (t k)
  have hpR:p (r k)≤1/4:=by
    have h1:=superlevel_mean_large_radius_bound hm hu x (hr k) ((hR k).trans (ht k))
    rw [volume_ball_scale x (hr k),←volume_ball_scale (0:BVSpace (n+1)) (hr k)] at h1
    change p (r k)≤(∫ y,‖u y‖)/(t k*V k) at h1
    refine h1.trans ((div_le_iff₀ (mul_pos ((hR k).trans (ht k)) (hV k))).mpr ?_)
    have Ht:=ht k
    unfold R at Ht
    have HH:=mul_lt_mul_of_pos_right Ht (hV k)
    rw [add_mul,one_mul,div_mul_cancel₀ _ (hV k).ne'] at HH
    nlinarith [hV k]
  have hEv:∀ᶠ s:ℝ in 𝓝[>] (0:ℝ),0< s ∧ s< r k ∧ 1/2< p s:=by
    exact (show ∀ᶠ s:ℝ in 𝓝[>] (0:ℝ),0< s from self_mem_nhdsWithin).and
      ((show ∀ᶠ s:ℝ in 𝓝[>] (0:ℝ),s< r k from mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (hr k))).and (hp.eventually (Ioi_mem_nhds (by norm_num))))
  obtain ⟨s,hs,hsR,hps⟩:=hEv.exists
  have hpC:ContinuousOn p (Icc s (r k)):=
    (realBallMean_radius_continuousOn (setIndicator_localIntegrable (hE k)) x).mono (fun y hy=>hs.trans_le hy.1)
  obtain ⟨a,ha,hpa⟩:=intermediate_value_Icc' hsR.le hpC
    (show (1/2:ℝ)∈Icc (p (r k)) (p s) from ⟨by linarith, hps.le⟩)
  have ha0:0< a:=hs.trans_le ha.1
  have haR:a≤ r k:=ha.2
  refine ⟨2*a,mul_pos (by norm_num) ha0,mul_le_mul_of_nonneg_left haR (by norm_num),?_⟩
  have hm: (1/4:ℝ)≤ p a*(1-p a):=by rw [hpa];norm_num
  exact setIndicator_density_midpoint (hE k) (P k) x ha0 (by norm_num) hm

end
end R136

end

/-! ## R136.BVMeanOscillationDiffuse -/

@[expose] public section
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1700000

def ballMeanOscillation {d:ℕ} (u:BVSpace d→ℝ) (x:BVSpace d) (r:ℝ):ℝ:=
  realBallMean (fun y=>|u y-realBallMean u x r|) x r

lemma ballMeanOscillation_nonneg {d:ℕ} (u:BVSpace d→ℝ) (x:BVSpace d) (r:ℝ):
    0≤ ballMeanOscillation u x r:=
  mul_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg) (integral_nonneg fun _=>abs_nonneg _)

/-- A nonvanishing mean oscillation forces positive codimension-one
variation density via the actual local BV Poincare inequality. -/
lemma ballMeanOscillation_density {n:ℕ} {u:BVSpace (n+1)→ℝ} (hu:LocallyIntegrable u volume)
    (G:PolarGradient univ u) (x:BVSpace (n+1)) {r δ:ℝ} (hr:0< r) (hδ:0<δ)
    (hmid:δ≤ ballMeanOscillation u x r):
    ENNReal.ofReal (δ*(unitVolume (n+1)).toReal/((2:ℝ)^(n+2)*2^n))*(ENNReal.ofReal (2*r))^n≤
      G.mass (ball x (2*r)):=by
  letI:IsFiniteMeasure G.mass:=⟨G.finite⟩
  let O:=ballMeanOscillation u x r
  let V:ℝ:=(unitVolume (n+1)).toReal
  let B:ℝ:=(volume (ball x r)).toReal
  have hB:0< B:=ENNReal.toReal_pos (measure_ball_pos volume x hr).ne' measure_ball_lt_top.ne
  have hV:0< V:=ENNReal.toReal_pos (unitVolume_pos _).ne' (unitVolume_ne_top _)
  have hBV:B=r^(n+1)*V:=by
    unfold B V
    rw [volume_ball_scale x hr,ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity)]
  have hI:IntegrableOn (fun y=>|u y-realBallMean u x r|) (ball x r) volume:=
    ((localIntegrable_ball hu x r).sub (locallyIntegrable_const _ |>.integrableOn_isCompact (isCompact_closedBall x r) |>.mono_set ball_subset_closedBall)).abs
  have hO:(∫ y in ball x r,|u y-realBallMean u x r|)=O*B:=by
    unfold O ballMeanOscillation realBallMean
    change (∫ y in ball x r,|u y-realBallMean u x r|)=B⁻¹*(∫ y in ball x r,|u y-realBallMean u x r|)*B
    field_simp [hB.ne']
  have H:=bv_poincare_ball hu G x hr (show r<2*r by linarith)
  rw [←ofReal_integral_eq_lintegral_ofReal hI (Eventually.of_forall fun _=>abs_nonneg _),hO] at H
  have htop:(2:ℝ≥0∞)^(n+1)*ENNReal.ofReal (2*r)*G.mass (ball x (2*r))<⊤:=
    ENNReal.mul_lt_top (ENNReal.mul_lt_top (ENNReal.pow_lt_top (by norm_num)) ENNReal.ofReal_lt_top) (measure_lt_top _ _)
  have Hreal:=ENNReal.toReal_mono htop.ne H
  rw [ENNReal.toReal_ofReal (mul_nonneg (ballMeanOscillation_nonneg u x r) hB.le),
    ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_ofNat,hBV] at Hreal
  have H1:δ*V*r^n ≤ (2:ℝ)^(n+2)*(G.mass (ball x (2*r))).toReal:=by
    apply le_of_mul_le_mul_left ?_ hr
    have HH:=mul_le_mul_of_nonneg_right hmid (show 0 ≤ r^(n+1)*V by positivity)
    rw [pow_succ] at Hreal HH
    rw [show (2:ℝ)^(n+2)=2^(n+1)*2 by rw [pow_succ]]
    nlinarith [HH]
  have H2:(δ*V/((2:ℝ)^(n+2)*2^n))*(2*r)^n≤(G.mass (ball x (2*r))).toReal:=by
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity:0<((2:ℝ)^(n+2)*2^n)),mul_pow]
    calc
      _ = δ*V*r^n*2^n:=by ring
      _ ≤ (2:ℝ)^(n+2)*(G.mass (ball x (2*r))).toReal*2^n:=
        mul_le_mul_of_nonneg_right H1 (by positivity)
      _ = _ := by ring
  rw [←ENNReal.ofReal_pow (by positivity),←ENNReal.ofReal_mul (by positivity)]
  exact (ENNReal.ofReal_le_ofReal H2).trans ENNReal.ofReal_toReal_le

theorem actualBV_mean_oscillation_diffuse_ae {n:ℕ} {u:BVSpace (n+1)→ℝ} (hu:LocallyIntegrable u volume)
    (G:PolarGradient univ u) (ν:Measure (BVSpace (n+1)))
    (hν:∀ A:Set (BVSpace (n+1)),μH[(n:ℝ)] A<⊤→ν A=0):
    ∀ᵐ x ∂ν,Tendsto (ballMeanOscillation u x) (𝓝[>] (0:ℝ)) (𝓝 0):=by
  letI:IsFiniteMeasure G.mass:=⟨G.finite⟩
  let V:ℝ:=(unitVolume (n+1)).toReal
  have hV:0< V:=ENNReal.toReal_pos (unitVolume_pos _).ne' (unitVolume_ne_top _)
  let a(k:ℕ):ℝ:=1/((k:ℝ)+1)
  let c(k:ℕ):ℝ≥0∞:=ENNReal.ofReal (a k*V/((2:ℝ)^(n+2)*2^n))
  let A(k:ℕ):Set (BVSpace (n+1)):=codimUpperDensitySet G.mass (c k) n
  have hk(k:ℕ):0< c k:=ENNReal.ofReal_pos.mpr (by unfold a;positivity)
  have hA(k:ℕ):μH[(n:ℝ)] (A k)<⊤:=(codimUpperDensitySet_hausdorff_le G.mass (hk k) ENNReal.ofReal_ne_top n).trans_lt
    (ENNReal.div_lt_top (ENNReal.mul_lt_top (ENNReal.pow_lt_top (by norm_num)) G.finite).ne (hk k).ne')
  have hN:ν (⋃k,A k)=0:=measure_iUnion_null (fun k=>hν _ (hA k))
  have hAE:∀ᵐ x ∂ν,x∉⋃k,A k:=by
    rw [ae_iff]
    have ee:{x|¬x∉⋃k,A k}=⋃k,A k:=by ext x;simp only [mem_setOf_eq,not_not]
    rw [ee]
    exact hN
  filter_upwards [hAE] with x hx
  refine tendsto_order.mpr ⟨?_,?_⟩
  · intro b hb
    exact Eventually.of_forall (fun r=>hb.trans_le (ballMeanOscillation_nonneg u x r))
  · intro b hb
    obtain ⟨k,hk'⟩:=exists_nat_one_div_lt hb
    have hk'' : a k < b:=hk'
    have hxk:x∉A k:=fun h=>hx (mem_iUnion.mpr ⟨k,h⟩)
    change ¬(∀ ε:ℝ,0<ε→∃r:ℝ,0< r ∧ r≤ε ∧ c k*(ENNReal.ofReal r)^n≤ G.mass (ball x r)) at hxk
    push_neg at hxk
    obtain ⟨ε,hε,hNo⟩:=hxk
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show 0<ε/2 by positivity))] with r hr hrε
    have hmid:ballMeanOscillation u x r< a k:=by
      by_contra hn
      have hn':a k≤ ballMeanOscillation u x r:=le_of_not_gt hn
      have H:=ballMeanOscillation_density hu G x hr (show 0< a k by unfold a;positivity) hn'
      exact (not_le_of_gt (hNo (2*r) (mul_pos (by norm_num) (show 0< r from hr)) (by linarith [show r<ε/2 from hrε]))) H
    exact hmid.trans hk''

end
end R136

end

/-! ## R136.BVFiniteApproxReconstruct -/

@[expose] public section
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 2200000

lemma strong_indicator_one_of_le {d:ℕ} {f g:BVSpace d→ℝ} {x:BVSpace d}
    (hfg:∀ y,f y≤ g y) (hf:∀ y,f y≤1) (hg:∀ y,g y≤1)
    (h:strongApproxValue f x 1):strongApproxValue g x 1:=by
  unfold strongApproxValue at *
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h (Eventually.of_forall fun _=>zero_le)
  apply Eventually.of_forall
  intro r
  unfold posBallAvg
  apply mul_le_mul_left
  apply lintegral_mono
  intro y
  change ENNReal.ofReal |g y-1|≤ ENNReal.ofReal |f y-1|
  rw [abs_of_nonpos (sub_nonpos.mpr (hg y)),abs_of_nonpos (sub_nonpos.mpr (hf y))]
  exact ENNReal.ofReal_le_ofReal (by linarith [hfg y])

lemma superlevel_bounds {d:ℕ} (u:BVSpace d→ℝ) (t:ℝ) (y:BVSpace d):
    0≤ superlevelIndicator u t y ∧ superlevelIndicator u t y≤1:=by
  unfold superlevelIndicator
  split_ifs <;> norm_num

lemma superlevel_mono {d:ℕ} (u:BVSpace d→ℝ) {s t:ℝ} (hst:s≤ t) (y:BVSpace d):
    superlevelIndicator u t y≤ superlevelIndicator u s y:=by
  unfold superlevelIndicator
  split_ifs with h1 h2 h2 <;> try norm_num
  exact (h2 (hst.trans_lt h1)).elim

lemma superlevel_complement_strong_one {d:ℕ} {u:BVSpace d→ℝ} {t:ℝ} {x:BVSpace d}
    (h:strongApproxValue (superlevelIndicator u t) x 0):
    strongApproxValue (fun y=>1-superlevelIndicator u t y) x 1:=by
  unfold strongApproxValue at *
  convert h using 2
  congr 1
  funext y
  rw [show 1-superlevelIndicator u t y-1= -superlevelIndicator u t y by ring,abs_neg,_root_.sub_zero]

lemma superlevel_neg_dominates_complement {d:ℕ} (u:BVSpace d→ℝ) {s t:ℝ} (h:s< -t) (y:BVSpace d):
    1-superlevelIndicator u s y≤ superlevelIndicator (fun z=> -u z) t y:=by
  unfold superlevelIndicator
  split_ifs with h1 h2 h2 <;> try norm_num
  change ¬t < -u y at h2
  linarith

lemma realBallMean_const {d:ℕ} (x:BVSpace d) {r:ℝ} (hr:0< r) (c:ℝ):
    realBallMean (fun _=>c) x r=c:=by
  unfold realBallMean
  rw [integral_const,smul_eq_mul,Measure.real_def,Measure.restrict_apply_univ,←mul_assoc,
    inv_mul_cancel₀ (ENNReal.toReal_ne_zero.mpr ⟨(measure_ball_pos volume x hr).ne',measure_ball_lt_top.ne⟩),one_mul]

lemma realBallMean_scaled_sum {d:ℕ} {f g:BVSpace d→ℝ}
    (hf:LocallyIntegrable f volume) (hg:LocallyIntegrable g volume)
    (x:BVSpace d) (r:ℝ) (C:ℝ):
    realBallMean (fun y=>C*(f y+g y)) x r=C*(realBallMean f x r+realBallMean g x r):=by
  unfold realBallMean
  rw [integral_const_mul,integral_add (localIntegrable_ball hf x r) (localIntegrable_ball hg x r)]
  ring

/-- Dense threshold limits, exclusion of the two extended infinite values,
and actual mean oscillation vanishing reconstruct a finite strong value for
an arbitrary (not necessarily bounded) locally integrable function. -/
theorem strong_approx_of_dense_finite_levels {d:ℕ} {u:BVSpace d→ℝ}
    (hu:LocallyIntegrable u volume) (x:BVSpace d)
    (hPlus:x∉approxPlusInfinity u) (hMinus:x∉approxPlusInfinity (fun y=> -u y))
    (hOsc:Tendsto (ballMeanOscillation u x) (𝓝[>] (0:ℝ)) (𝓝 0))
    {ι:Type*} (t:ι→ℝ) (hDense:∀ a b:ℝ,a< b→∃ i:ι,a< t i ∧ t i< b)
    (hLevel:∀i:ι,strongApproxValue (superlevelIndicator u (t i)) x 0∨strongApproxValue (superlevelIndicator u (t i)) x 1):
    ∃ L:ℝ,strongApproxValue u x L:=by
  let S:Set ℝ:={s|∃i:ι,t i=s ∧ strongApproxValue (superlevelIndicator u (t i)) x 1}
  have hS:S.Nonempty:=by
    by_contra hn
    apply hMinus
    intro a
    obtain ⟨i,hi1,hi2⟩:=hDense (-a-1) (-a) (by linarith)
    have Hi:strongApproxValue (superlevelIndicator u (t i)) x 0:=by
      rcases hLevel i with h|h
      · exact h
      · exact (hn ⟨t i,i,rfl,h⟩).elim
    exact strong_indicator_one_of_le (superlevel_neg_dominates_complement u hi2)
      (fun y=>sub_le_self _ (superlevel_bounds u (t i) y).1)
      (fun y=>(superlevel_bounds (fun z=> -u z) a y).2) (superlevel_complement_strong_one Hi)
  have hSM:BddAbove S:=by
    by_contra hn
    apply hPlus
    intro a
    obtain ⟨b,hb,hba⟩:=not_bddAbove_iff.mp hn a
    obtain ⟨i,his,hI⟩:=hb
    exact strong_indicator_one_of_le (superlevel_mono u (show a≤ t i by linarith))
      (fun y=>(superlevel_bounds u (t i) y).2) (fun y=>(superlevel_bounds u a y).2) hI
  let L:=sSup S
  refine ⟨L,strong_of_real_mean_error_tendsto hu ?_⟩
  refine tendsto_order.mpr ⟨?_,?_⟩
  · intro b hb
    exact Eventually.of_forall (fun r=>hb.trans_le (realBallMean_nonnegative (fun _=>abs_nonneg _) x r))
  · intro b hb
    let ε:ℝ:=b/8
    have hε:0<ε:=by unfold ε;positivity
    obtain ⟨s,hs,hsL⟩:=exists_lt_of_lt_csSup hS (sub_lt_self L hε)
    obtain ⟨i,his,hI⟩:=hs
    obtain ⟨j,hjL,hj⟩:=hDense L (L+ε) (lt_add_of_pos_right L hε)
    have hJ:strongApproxValue (superlevelIndicator u (t j)) x 0:=by
      rcases hLevel j with h|h
      · exact h
      · exact (not_lt_of_ge (le_csSup hSM (show t j∈S from ⟨j,rfl,h⟩)) hjL).elim
    let e1:=fun y=>|superlevelIndicator u (t i) y-1|
    let e2:=fun y=>|superlevelIndicator u (t j) y-0|
    have h1:=strong_real_mean_error_tendsto (superlevelIndicator_locallyIntegrable hu (t i)) hI
    have h2:=strong_real_mean_error_tendsto (superlevelIndicator_locallyIntegrable hu (t j)) hJ
    have he1:LocallyIntegrable e1 volume:=local_abs_sub_integrable (superlevelIndicator_locallyIntegrable hu _) _
    have he2:LocallyIntegrable e2 volume:=local_abs_sub_integrable (superlevelIndicator_locallyIntegrable hu _) _
    have Hb:Tendsto (fun r=>realBallMean e1 x r+realBallMean e2 x r) (𝓝[>] (0:ℝ)) (𝓝 0):=by simpa only [add_zero] using h1.add h2
    filter_upwards [Hb.eventually (Iio_mem_nhds (by norm_num: (0:ℝ)<1/2)),
      hOsc.eventually (Iio_mem_nhds hε),self_mem_nhdsWithin] with r hrBad hrOsc hr
    let p:=realBallMean u x r
    let P:=|p-L|
    let a:=fun y=>|u y-p|
    let e:=fun y=>P*(e1 y+e2 y)
    have ha:LocallyIntegrable a volume:=local_abs_sub_integrable hu p
    have he:LocallyIntegrable e volume:=(he1.add he2).smul P
    have hbox(y:BVSpace d):P≤ ε+1*(a y+e y):=by
      have hP:0≤ P:=abs_nonneg _
      by_cases hi:t i< u y
      · by_cases hj':t j< u y
        · have Hb1:e2 y=1:=by simp [e2,superlevelIndicator,hj']
          unfold e
          rw [Hb1,one_mul]
          nlinarith [mul_nonneg hP (abs_nonneg (superlevelIndicator u (t i) y-1)),show 0≤ a y from abs_nonneg _]
        · have HH:|u y-L|≤ε:=by
            rw [abs_le]
            constructor <;> linarith [le_of_not_gt hj']
          have Ht:P≤ a y+|u y-L|:=by
            unfold P a
            calc
              |p-L|=|(p-u y)+(u y-L)|:=congrArg abs (by ring)
              _≤|p-u y|+|u y-L|:=abs_add_le _ _
              _=|u y-p|+|u y-L|:=by rw [abs_sub_comm p]
          have he0:0≤ e y:=by unfold e e1 e2;positivity
          linarith
      · have Hb1:e1 y=1:=by simp [e1,superlevelIndicator,hi]
        unfold e
        rw [Hb1,one_mul]
        nlinarith [mul_nonneg hP (abs_nonneg (superlevelIndicator u (t j) y-0)),show 0≤ a y from abs_nonneg _]
    have Hmean:=realBallMean_affine_bound ha he (locallyIntegrable_const P) ε 1 hbox x hr
    rw [realBallMean_const x hr,one_mul] at Hmean
    change P≤ε+(ballMeanOscillation u x r+realBallMean (fun y=>P*(e1 y+e2 y)) x r) at Hmean
    rw [realBallMean_scaled_sum he1 he2 x r P] at Hmean
    have hPbound:P< b/2:=by
      have Hbad:0≤ P*(1/2-(realBallMean e1 x r+realBallMean e2 x r)):=mul_nonneg (abs_nonneg _) (sub_nonneg.mpr hrBad.le)
      unfold ε at hrOsc Hmean
      nlinarith
    have Htri(y:BVSpace d):|u y-L|≤ P+1*(a y+0):=by
      unfold a P
      calc
        |u y-L|=|(u y-p)+(p-L)|:=congrArg abs (by ring)
        _≤|u y-p|+|p-L|:=abs_add_le _ _
        _=_:=by ring
    have Hmean2:=realBallMean_affine_bound ha (locallyIntegrable_const 0) (local_abs_sub_integrable hu L) P 1 Htri x hr
    rw [realBallMean_const x hr 0,add_zero,one_mul] at Hmean2
    unfold ε at hrOsc
    exact Hmean2.trans_lt (by change P+ballMeanOscillation u x r< b;linarith)

end
end R136

end

/-! ## R136.ActualDetachmentAE -/

@[expose] public section
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical Convolution
noncomputable section
set_option maxHeartbeats 2000000

lemma measurable_ball_mass {d:ℕ} (μ:Measure (BVSpace d)) [IsFiniteMeasure μ] (s:ℝ):
    Measurable (fun x:BVSpace d=>μ (ball x s)):=by
  have H:Measurable (fun z:BVSpace d×BVSpace d=>({z:BVSpace d×BVSpace d|dist z.2 z.1< s}).indicator (fun _=>(1:ℝ≥0∞)) z):=
    measurable_const.indicator (measurableSet_lt (measurable_snd.dist measurable_fst) measurable_const)
  have HH:=H.lintegral_prod_right' (ν:=μ)
  convert HH using 1
  funext x
  change μ (ball x s)=∫⁻ y,({z:BVSpace d×BVSpace d|dist z.2 z.1< s}).indicator (fun _=>(1:ℝ≥0∞)) (x,y) ∂μ
  have HI:(fun y=>({z:BVSpace d×BVSpace d|dist z.2 z.1< s}).indicator (fun _=>(1:ℝ≥0∞)) (x,y))=(ball x s).indicator (fun _=>1):=by
    funext y
    by_cases hy:y∈ball x s
    · rw [indicator_of_mem hy,indicator_of_mem (show (x,y)∈{z:BVSpace d×BVSpace d|dist z.2 z.1< s} from hy)]
    · rw [indicator_of_notMem hy,indicator_of_notMem (show (x,y)∉{z:BVSpace d×BVSpace d|dist z.2 z.1< s} from hy)]
  rw [HI,lintegral_indicator measurableSet_ball]
  simp

lemma ae_all_ball_mass_pos {d:ℕ} [Nonempty (Fin d)] (μ:Measure (BVSpace d)) [IsFiniteMeasure μ]:
    ∀ᵐ x ∂μ,∀ s:ℝ,0< s→0<μ (ball x s):=by
  filter_upwards [measure_ratio_eventual_finite μ] with x hx
  intro s hs
  obtain ⟨C,hC,hRatio⟩:=hx
  obtain ⟨n,hn,hsn⟩:=(hRatio.and (fourRadius_tends.eventually (Iio_mem_nhds hs))).exists
  have H:0<μ (closedBall x (fourRadius n)):=by
    by_contra! h
    rw [le_antisymm h (zero_le),mul_zero] at hn
    exact not_le_of_gt (measure_closedBall_pos volume x (fourRadius_pos n)) hn
  exact H.trans_le (measure_mono (closedBall_subset_ball hsn))

/-- For every fixed d and aperture, the actual normalized improvement is
positive at almost every strong approximate continuity point in any
measurable set with its measurable exact approximate value. -/
theorem strongApprox_detachment_frequently {d:ℕ} [Nonempty (Fin d)] (α:ℝ) (hα:0<α):
    ∃ η:ℝ,0<η ∧ ∀ (u:BVSpace d→ℝ),Integrable u volume→∀ (G:PolarGradient univ u)
      (S:Set (BVSpace d)),MeasurableSet S→∀ (L:BVSpace d→ℝ),Measurable L→
      (∀ x∈S,strongApproxValue u x (L x))→
      ∀ᵐ x ∂G.mass.restrict S,∃ᶠ k:ℕ in atTop,
        L x+η*(dyadicRadius k/(dyadicRadius k)^d)*(G.mass (ball x (4*dyadicRadius k))).toReal < apertureAvg α u (dyadicRadius k) x :=by
  obtain ⟨η,hη,hNo⟩:=actual_uniform_strongApprox_detachment (d:=d) α hα
  refine ⟨η,hη,?_⟩
  intro u hu G S hS L hL hApprox
  letI:IsFiniteMeasure G.mass:=⟨G.finite⟩
  let P:=fun k (x:BVSpace d)=>apertureAvg α u (dyadicRadius k) x  ≤  L x+η*(dyadicRadius k/(dyadicRadius k)^d)*(G.mass (ball x (4*dyadicRadius k))).toReal
  have hP(k:ℕ):MeasurableSet {x|P k x}:=by
    exact measurableSet_le (apertureAvg_continuous hu α (dyadicRadius_pos k)).measurable
      (hL.add (measurable_const.mul (measurable_ball_mass G.mass (4*dyadicRadius k)).ennreal_toReal))
  let E:=fun m:ℕ=>S∩⋂ k∈Ici m,{x|P k x}
  have hE(m:ℕ):MeasurableSet (E m):=hS.inter (MeasurableSet.biInter (to_countable (Ici m)) fun k _=>hP k)
  have hNull(m:ℕ):G.mass (E m)=0:=by
    by_contra! h
    let C:BadCarrier d α η:=
      {u:=u
       localIntegrable:=hu.locallyIntegrable
       gradient:=G
       E:=E m
       Emeas:=hE m
       Emass:=zero_lt_iff.mpr h
       L:=L
       approx:=fun x hx=>hApprox x hx.1
       k₀:=m
       failure:=by
         intro y hy k hk z hz
         have H:=mem_iInter₂.mp hy.2 k hk
         exact (ballAvg_le_apertureAvg hu α (dyadicRadius_pos k) y z hz).trans H }
    exact hNo.false C
  have hAE(m:ℕ):∀ᵐ x ∂G.mass,x∉E m:=by rw [ae_iff];simpa using hNull m
  filter_upwards [ae_restrict_of_ae (ae_all_iff.mpr hAE),ae_restrict_mem (μ:=G.mass) hS] with x hx hxS
  by_contra h
  have H:∀ᶠ k:ℕ in atTop,P k x:=by
    exact (not_frequently.mp h).mono fun k h=>le_of_not_gt h
  obtain ⟨m,hm⟩:=eventually_atTop.mp H
  apply hx m
  refine ⟨hxS,mem_iInter₂.mpr fun k hk=>hm k hk⟩

/-- Correct EReal limsup, allowing an infinite positive normalized excess. -/
theorem strongApprox_detachment_limsup {d:ℕ} [Nonempty (Fin d)] (α:ℝ) (hα:0<α):
    ∃ η:ℝ,0<η ∧ ∀ (u:BVSpace d→ℝ),Integrable u volume→∀ (G:PolarGradient univ u)
      (S:Set (BVSpace d)),MeasurableSet S→∀ (L:BVSpace d→ℝ),Measurable L→
      (∀ x∈S,strongApproxValue u x (L x))→
      ∀ᵐ x ∂G.mass.restrict S,(η:EReal) ≤ limsup (fun k:ℕ=>
        (((apertureAvg α u (dyadicRadius k) x-L x)/((dyadicRadius k/(dyadicRadius k)^d)*(G.mass (ball x (4*dyadicRadius k))).toReal):ℝ):EReal)) atTop:=by
  obtain ⟨η,hη,H⟩:=strongApprox_detachment_frequently (d:=d) α hα
  refine ⟨η,hη,?_⟩
  intro u hu G S hS L hL hApprox
  letI:IsFiniteMeasure G.mass:=⟨G.finite⟩
  filter_upwards [H u hu G S hS L hL hApprox,ae_restrict_of_ae (ae_all_ball_mass_pos G.mass)] with x hx hPos
  apply le_limsup_of_frequently_le'
  apply hx.mono
  intro k hk
  have hM:0<(G.mass (ball x (4*dyadicRadius k))).toReal:=ENNReal.toReal_pos (hPos _ (mul_pos (by norm_num:0<(4:ℝ)) (dyadicRadius_pos k))).ne' (measure_ne_top _ _)
  have hD:0<(dyadicRadius k/(dyadicRadius k)^d)*(G.mass (ball x (4*dyadicRadius k))).toReal:=mul_pos (div_pos (dyadicRadius_pos _) (pow_pos (dyadicRadius_pos _) _)) hM
  exact_mod_cast (le_div_iff₀ hD).mpr (by linarith)

end
end R136

end

/-! ## R136.StrongApproxRepresentative -/

@[expose] public section
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical Convolution
noncomputable section
set_option maxHeartbeats 2000000

def actualPreciseRep {d:ℕ} (u:BVSpace d→ℝ) (x:BVSpace d):ℝ:=
  (limsup (fun k:ℕ=>(ballAvg u x (dyadicRadius k):EReal)) atTop).toReal

lemma actualPreciseRep_measurable {d:ℕ} [Nonempty (Fin d)] {u:BVSpace d→ℝ} (hu:Integrable u volume):
    Measurable (actualPreciseRep u):=by
  unfold actualPreciseRep
  exact measurable_ereal_toReal.comp (Measurable.limsup fun k=>continuous_coe_real_ereal.measurable.comp
    (ballAvg_continuous hu (dyadicRadius_pos k)).measurable)

lemma strongApprox_ballAvg_error {d:ℕ} {u:BVSpace d→ℝ} (hu:LocallyIntegrable u volume)
    (x:BVSpace d) (L:ℝ) {r:ℝ} (hr:0< r):ENNReal.ofReal |ballAvg u x r-L|   ≤  
      posBallAvg (fun y=>ENNReal.ofReal |u y-L|) x r:=by
  have H:=ballAvg_sub_abs_le (localIntegrable_ball hu x r) (integrableOn_const (hs:=measure_ball_lt_top.ne) (hC:=by simp)) (g₂:=fun _=>L)
  rw [ballAvg_const L x hr] at H
  have hI:Integrable (fun y=>|u y-L|) (volume.restrict (ball x r)):=
    ((localIntegrable_ball hu x r).sub (integrableOn_const (hs:=measure_ball_lt_top.ne) (hC:=by simp))).norm
  have hV:0<(volume (ball x r)).toReal:=ENNReal.toReal_pos (measure_ball_pos volume x hr).ne' measure_ball_lt_top.ne
  refine (ENNReal.ofReal_le_ofReal H).trans_eq ?_
  rw [ENNReal.ofReal_div_of_pos hV,ENNReal.ofReal_toReal measure_ball_lt_top.ne,
    ofReal_integral_eq_lintegral_ofReal hI (Eventually.of_forall fun _=>abs_nonneg _)]
  rfl

lemma dyadicRadius_tends_pos:Tendsto dyadicRadius atTop (𝓝[>] 0):=
  tendsto_nhdsWithin_iff.mpr ⟨dyadicRadius_tends,Eventually.of_forall dyadicRadius_pos⟩

lemma strongApproxValue_eq_preciseRep {d:ℕ} [Nonempty (Fin d)] {u:BVSpace d→ℝ} (hu:Integrable u volume)
    (x:BVSpace d) {L:ℝ} (hL:strongApproxValue u x L):actualPreciseRep u x=L:=by
  have H: Tendsto (fun k=>ENNReal.ofReal |ballAvg u x (dyadicRadius k)-L|) atTop (𝓝 0):=by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hL.comp dyadicRadius_tends_pos)
      (fun _=>zero_le) (fun k=>strongApprox_ballAvg_error hu.locallyIntegrable x L (dyadicRadius_pos k))
  have H':Tendsto (fun k=>|ballAvg u x (dyadicRadius k)-L|) atTop (𝓝 0):=by
    have HH:=(ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp H
    change Tendsto (fun k=>(ENNReal.ofReal |ballAvg u x (dyadicRadius k)-L|).toReal) atTop (𝓝 (ENNReal.toReal 0)) at HH
    simpa only [ENNReal.toReal_ofReal (abs_nonneg _),ENNReal.toReal_zero] using HH
  have HL:Tendsto (fun k=>ballAvg u x (dyadicRadius k)) atTop (𝓝 L):=by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simpa only [Real.norm_eq_abs] using H'
  unfold actualPreciseRep
  have Hlim:limsup (fun k:ℕ=>(ballAvg u x (dyadicRadius k):EReal)) atTop=(L:EReal):=(continuous_coe_real_ereal.continuousAt.tendsto.comp HL).limsup_eq
  rw [Hlim,EReal.toReal_coe]

lemma dyadicRadius_succ (n:ℕ):dyadicRadius (n+1)=dyadicRadius n/2:=by unfold dyadicRadius;rw [pow_succ,div_eq_mul_inv]
lemma dyadicRadius_antitone:Antitone dyadicRadius:=fun n m h=>pow_right_anti₀ (by norm_num:0 ≤ (2:ℝ)⁻¹) (by norm_num:(2:ℝ)⁻¹ ≤ 1) h

lemma exists_dyadic_majorant {r:ℝ} (hr:0< r) {N:ℕ} (hN:r< dyadicRadius N):
    ∃ k≥ N,r  ≤  dyadicRadius k ∧ dyadicRadius k  ≤  2*r:=by
  have H:∃ n:ℕ,dyadicRadius n< r:=(dyadicRadius_tends.eventually (Iio_mem_nhds hr)).exists
  let n:=Nat.find H
  have hn:dyadicRadius n< r:=Nat.find_spec H
  have hNn:N< n:=by
    by_contra! h
    exact not_le_of_gt (hn.trans hN) (dyadicRadius_antitone h)
  obtain ⟨k,hk⟩:=Nat.exists_eq_succ_of_ne_zero (by omega:n≠0)
  have hkN:N  ≤  k:=by omega
  have hk':r  ≤  dyadicRadius k:=le_of_not_gt (Nat.find_min H (by omega:k< n))
  refine ⟨k,hkN,hk',?_⟩
  rw [hk,dyadicRadius_succ] at hn
  linarith

lemma posBallAvg_compare_factor {d:ℕ} [Nonempty (Fin d)] (f:BVSpace d→ℝ≥0∞) (x:BVSpace d)
    {r s:ℝ} (hr:0< r) (hrs:r  ≤  s) (hs:s  ≤  2*r):
    posBallAvg f x r   ≤   (2:ℝ≥0∞)^d*posBallAvg f x s:=by
  have hs0:0< s:=hr.trans_le hrs
  let Vr:=volume (ball x r)
  let Vs:=volume (ball x s)
  have hVr0:Vr≠0:=(measure_ball_pos volume _ hr).ne'
  have hVrt:Vr≠⊤:=measure_ball_lt_top.ne
  have hvol:Vs  ≤  (2:ℝ≥0∞)^d*Vr:=by
    unfold Vs Vr
    rw [volume_ball_scale x hs0,volume_ball_scale x hr]
    have H:ENNReal.ofReal (s^d)  ≤  (2:ℝ≥0∞)^d*ENNReal.ofReal (r^d):=by
      rw [←ENNReal.ofReal_ofNat,←ENNReal.ofReal_pow (by norm_num:0  ≤  (2:ℝ)),←ENNReal.ofReal_mul (by positivity:0  ≤  (2:ℝ)^d),←mul_pow]
      exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hs0.le hs _)
    exact (mul_le_mul_left H _).trans_eq (by rw [mul_assoc])
  calc
    _ = (∫⁻ y in ball x r,f y)/Vr:=rfl
    _  ≤  (∫⁻ y in ball x s,f y)/Vr:=ENNReal.div_le_div_right (lintegral_mono' (Measure.restrict_mono (ball_subset_ball hrs) (le_refl _)) (le_refl _)) _
    _=posBallAvg f x s*Vs/Vr:=by rw [posAvg_mul_vol f x hs0]
    _  ≤  posBallAvg f x s*((2:ℝ≥0∞)^d*Vr)/Vr:=ENNReal.div_le_div_right (mul_le_mul_right hvol _) _
    _=_:=by
      rw [ENNReal.div_eq_inv_mul]
      calc
        _=(Vr⁻¹*Vr)*((2:ℝ≥0∞)^d*posBallAvg f x s):=by ac_rfl
        _=_:=by rw [ENNReal.inv_mul_cancel hVr0 hVrt,one_mul]

lemma dyadicStrongApproxValue_iff {d:ℕ} [Nonempty (Fin d)] (u:BVSpace d→ℝ) (x:BVSpace d) (L:ℝ):
    strongApproxValue u x L ↔ Tendsto (fun k=>posBallAvg (fun y=>ENNReal.ofReal |u y-L|) x (dyadicRadius k)) atTop (𝓝 0):=by
  constructor
  · intro H;exact H.comp dyadicRadius_tends_pos
  · intro H
    unfold strongApproxValue
    rw [tendsto_order]
    constructor
    · intro a ha;exact (not_lt_of_ge ((zero_le : 0≤ a)) ha).elim
    · intro a ha
      let f:=fun y=>ENNReal.ofReal |u y-L|
      have HT:Tendsto (fun k=>(2:ℝ≥0∞)^d*posBallAvg f x (dyadicRadius k)) atTop (𝓝 0):=by
        simpa only [mul_zero,Function.comp_def] using (ENNReal.continuous_const_mul (by simp:(2:ℝ≥0∞)^d≠⊤)).continuousAt.tendsto.comp H
      obtain ⟨N,hN⟩:=eventually_atTop.mp (HT.eventually (Iio_mem_nhds ha))
      filter_upwards [Ioo_mem_nhdsGT (dyadicRadius_pos N)] with r hr
      obtain ⟨k,hk,hrk,hkr⟩:=exists_dyadic_majorant hr.1 hr.2
      exact (posBallAvg_compare_factor f x hr.1 hrk hkr).trans_lt (hN k hk)

/-- Measurability of the full strong L¹ approximate continuity locus. -/
lemma measurableSet_strongApprox_locus {d:ℕ} [Nonempty (Fin d)] {u:BVSpace d→ℝ} (hu:Integrable u volume):
    MeasurableSet {x:BVSpace d|strongApproxValue u x (actualPreciseRep u x)}:=by
  let L:=actualPreciseRep u
  have hL:Measurable L:=actualPreciseRep_measurable hu
  let g:=hu.aestronglyMeasurable.mk u
  have hg:Measurable g:=hu.aestronglyMeasurable.measurable_mk
  have hgeq:∀ᵐ x ∂volume,u x=g x:=hu.aestronglyMeasurable.ae_eq_mk
  let F:=fun k (x:BVSpace d)=>posBallAvg (fun y=>ENNReal.ofReal |g y-L x|) x (dyadicRadius k)
  have hF(k:ℕ):Measurable (F k):=by
    let s:=dyadicRadius k
    have hm:Measurable (fun z:BVSpace d×BVSpace d=>( {z:BVSpace d×BVSpace d|dist z.2 z.1< s}).indicator (fun z=>ENNReal.ofReal |g z.2-L z.1|) z):=
      (((hg.comp measurable_snd).sub (hL.comp measurable_fst)).abs.ennreal_ofReal).indicator (measurableSet_lt (measurable_snd.dist measurable_fst) measurable_const)
    have HI:Measurable (fun x:BVSpace d=>∫⁻ y in ball x s,ENNReal.ofReal |g y-L x|):=by
      convert hm.lintegral_prod_right' (ν:=volume) using 1
      funext x
      rw [←lintegral_indicator measurableSet_ball]
      apply lintegral_congr
      intro y
      by_cases hy:y∈ball x s
      · rw [indicator_of_mem hy,indicator_of_mem (show (x,y)∈{z:BVSpace d×BVSpace d|dist z.2 z.1< s} from hy)]
      · rw [indicator_of_notMem hy,indicator_of_notMem (show (x,y)∉{z:BVSpace d×BVSpace d|dist z.2 z.1< s} from hy)]
    change Measurable (fun x=> (∫⁻ y in ball x s,ENNReal.ofReal |g y-L x|)/volume (ball x s))
    have Hvol:(fun x:BVSpace d=>volume (ball x s))=fun _=>volume (ball (0:BVSpace d) s):=by
      funext x;rw [volume_ball_scale x (dyadicRadius_pos k),volume_ball_scale (0:BVSpace d) (dyadicRadius_pos k)]
    exact HI.div (Hvol.symm ▸ measurable_const)
  have hEq(x:BVSpace d) (k:ℕ):posBallAvg (fun y=>ENNReal.ofReal |u y-L x|) x (dyadicRadius k)=F k x:=by
    unfold F posBallAvg
    congr 1
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_of_ae hgeq] with y hy
    rw [hy]
  have heq:{x:BVSpace d|strongApproxValue u x (L x)}={x|limsup (fun k=>F k x) atTop=0}:=by
    ext x
    rw [mem_setOf_eq,mem_setOf_eq,dyadicStrongApproxValue_iff]
    simp_rw [hEq]
    constructor
    · exact fun H=>H.limsup_eq
    · intro H
      rw [tendsto_order]
      exact ⟨fun a ha=>False.elim (not_lt_of_ge ((zero_le : 0≤ a)) ha),fun b hb=>((limsup_le_iff (u:=fun k=>F k x) (f:=atTop) (x:=0)).mp H.le) b hb⟩
  change MeasurableSet {x:BVSpace d|strongApproxValue u x (L x)}
  rw [heq]
  have Hm:Measurable (fun x=>limsup (fun k=>F k x) atTop):=Measurable.limsup hF
  have HE:{x:BVSpace d|limsup (fun k=>F k x) atTop=0}={x|limsup (fun k=>F k x) atTop ≤ 0}:=by
    ext x;exact eq_bot_iff
  rw [HE]
  exact measurableSet_le Hm measurable_const

end
end R136

end

/-! ## R136.ActualDifferentiation -/

@[expose] public section
namespace R136
open MeasureTheory Set Metric Filter Real R136
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 700000

lemma posBallAvg_real {d:ℕ} {g:X d→ℝ} (hg:Integrable g volume)
    (hn:∀y,0≤ g y) (x:X d) {r:ℝ} (hr:0< r):
    posBallAvg (fun z=>ENNReal.ofReal (g z)) x r=
      ENNReal.ofReal (ballAvg g x r) := by
  have H:=ofReal_setAverage (s:=ball x r) hg.integrableOn (Eventually.of_forall hn)
  rw [setAverage_eq] at H
  unfold posBallAvg ballAvg
  simpa [smul_eq_mul,div_eq_inv_mul,Measure.real_def] using H.symm

lemma posMax_mono_alpha {d:ℕ} {a b:ℝ} (hab:a≤ b) (g:X d→ℝ≥0∞) (x:X d):
    posMax a g x≤ posMax b g x := by
  unfold posMax posApertureAvg
  apply iSup_le;intro r
  apply iSup_le;intro y
  split_ifs with h
  · exact posAvg_le_max h.1 (h.2.trans (mul_le_mul_of_nonneg_right hab h.1.le))
  · exact bot_le

theorem posMax_ge_input_ae {d:ℕ} [Nonempty (Fin d)] {g:X d→ℝ} (hg:Integrable g volume)
    (hn:∀y,0≤ g y) {α:ℝ} (hα:0≤α):
    ∀ᵐ x ∂volume,ENNReal.ofReal (g x)≤ posMax α (fun y=>ENNReal.ofReal (g y)) x := by
  have h:= (Besicovitch.vitaliFamily (volume:Measure (X d))).ae_tendsto_average hg.locallyIntegrable
  filter_upwards [h] with x hx
  have ht: Tendsto (fun r:ℝ=>ENNReal.ofReal (⨍ y in closedBall x r,g y ∂volume)) (𝓝[>] 0)
      (𝓝 (ENNReal.ofReal (g x))) :=
    ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hx.comp (Besicovitch.tendsto_filterAt volume x))
  apply le_of_tendsto ht
  have he:∀ᶠ r:ℝ in 𝓝[>] (0:ℝ),0< r:=self_mem_nhdsWithin
  filter_upwards [he] with r hr
  have he:closedBall x r=ᵐ[(volume:Measure (X d))] ball x r:=by
    exact (ae_eq_of_subset_of_measure_ge (μ:=(volume:Measure (X d))) ball_subset_closedBall
      (Measure.addHaar_closedBall_eq_addHaar_ball volume x r).le
      measurableSet_ball.nullMeasurableSet measure_closedBall_lt_top.ne).symm
  have hA:(⨍ y in closedBall x r,g y ∂volume)=(⨍ y in ball x r,g y ∂volume) :=
    setAverage_congr he
  rw [hA,ofReal_setAverage hg.integrableOn (Eventually.of_forall hn)]
  change posBallAvg (fun y=>ENNReal.ofReal (g y)) x r≤_
  exact posAvg_le_max hr (by simp;positivity)

end
end R136

end

/-! ## R136.ActualStrongContact -/

@[expose] public section
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical Convolution
noncomputable section
set_option maxHeartbeats 1600000

def strongContinuityLocus {d:ℕ} (u:BVSpace d→ℝ):Set (BVSpace d):={x|∃ L:ℝ,strongApproxValue u x L}

lemma strongContinuityLocus_canonical {d:ℕ} [Nonempty (Fin d)] {u:BVSpace d→ℝ} (hu:Integrable u volume):
    strongContinuityLocus u={x|strongApproxValue u x (actualPreciseRep u x)}:=by
  ext x
  constructor
  · rintro ⟨L,hL⟩
    rw [mem_setOf_eq,strongApproxValue_eq_preciseRep hu x hL]
    exact hL
  · intro hx;exact ⟨_,hx⟩

lemma strongContinuityLocus_measurable {d:ℕ} [Nonempty (Fin d)] {u:BVSpace d→ℝ} (hu:Integrable u volume):
    MeasurableSet (strongContinuityLocus u):=by
  rw [strongContinuityLocus_canonical hu]
  exact measurableSet_strongApprox_locus hu

/-- Quantitative detachment on the complete actual strong approximate
continuity locus of any BV input. This theorem states actual continuum
aperture ball averages, genuine distributional variation, exact canonical
approximate representative, and all dyadic scales in an EReal limsup. -/
theorem actual_strongContinuity_detachment_limsup {d:ℕ} [Nonempty (Fin d)] (α:ℝ) (hα:0<α):
    ∃ η:ℝ,0<η ∧ ∀ (u:BVSpace d→ℝ),Integrable u volume→∀ G:PolarGradient univ u,
      ∀ᵐ x ∂G.mass.restrict (strongContinuityLocus u),
      (η:EReal) ≤ limsup (fun k:ℕ=>(((apertureAvg α u (dyadicRadius k) x-actualPreciseRep u x)/
        ((dyadicRadius k/(dyadicRadius k)^d)*(G.mass (ball x (4*dyadicRadius k))).toReal):ℝ):EReal)) atTop:=by
  obtain ⟨η,hη,H⟩:=strongApprox_detachment_limsup (d:=d) α hα
  refine ⟨η,hη,?_⟩
  intro u hu G
  apply H u hu G _ (strongContinuityLocus_measurable hu) (actualPreciseRep u) (actualPreciseRep_measurable hu)
  intro x hx
  rwa [strongContinuityLocus_canonical hu] at hx

lemma preciseRep_nonneg_on_strongLocus {d:ℕ} [Nonempty (Fin d)] {u:BVSpace d→ℝ} (hu:Integrable u volume)
    (hn:∀ x,0 ≤ u x) {x:BVSpace d} (hx:x∈strongContinuityLocus u):0 ≤ actualPreciseRep u x:=by
  have hL:strongApproxValue u x (actualPreciseRep u x):=by rwa [strongContinuityLocus_canonical hu] at hx
  have H:Tendsto (fun k=>ENNReal.ofReal |ballAvg u x (dyadicRadius k)-actualPreciseRep u x|) atTop (𝓝 0):=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hL.comp dyadicRadius_tends_pos)
      (fun _=>zero_le) (fun k=>strongApprox_ballAvg_error hu.locallyIntegrable x _ (dyadicRadius_pos k))
  have H':Tendsto (fun k=>|ballAvg u x (dyadicRadius k)-actualPreciseRep u x|) atTop (𝓝 0):=by
    have HH:=(ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp H
    change Tendsto (fun k=>(ENNReal.ofReal |ballAvg u x (dyadicRadius k)-actualPreciseRep u x|).toReal) atTop (𝓝 (ENNReal.toReal 0)) at HH
    simpa only [ENNReal.toReal_ofReal (abs_nonneg _),ENNReal.toReal_zero] using HH
  have HT:Tendsto (fun k=>ballAvg u x (dyadicRadius k)) atTop (𝓝 (actualPreciseRep u x)):=by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact H'
  apply ge_of_tendsto' HT
  intro k
  exact div_nonneg (integral_nonneg hn) ENNReal.toReal_nonneg

/-- Strict detachment for the true all-positive-radius maximal operator on
actual strong approximate continuity points of nonnegative BV data. -/
theorem actual_strongContinuity_strict_contact {d:ℕ} [Nonempty (Fin d)] (α:ℝ) (hα:0<α)
    {u:BVSpace d→ℝ} (hu:Integrable u volume) (hn:∀ x,0 ≤ u x) (G:PolarGradient univ u):
    ∀ᵐ x ∂G.mass.restrict (strongContinuityLocus u),
      ENNReal.ofReal (actualPreciseRep u x)< posMax α (fun y=>ENNReal.ofReal (u y)) x:=by
  obtain ⟨η,hη,H⟩:=strongApprox_detachment_frequently (d:=d) α hα
  letI:IsFiniteMeasure G.mass:=⟨G.finite⟩
  have hS:=strongContinuityLocus_measurable hu
  have hL(x:BVSpace d) (hx:x∈strongContinuityLocus u):strongApproxValue u x (actualPreciseRep u x):=by
    rwa [strongContinuityLocus_canonical hu] at hx
  filter_upwards [H u hu G _ hS _ (actualPreciseRep_measurable hu) hL,
      ae_restrict_mem (μ:=G.mass) hS,ae_restrict_of_ae (ae_all_ball_mass_pos G.mass)] with x hx hxS hPos
  obtain ⟨k,hk⟩:=hx.exists
  let s:=dyadicRadius k
  have hs:0< s:=dyadicRadius_pos _
  have hB:0 ≤ actualPreciseRep u x:=preciseRep_nonneg_on_strongLocus hu hn hxS
  have hA:actualPreciseRep u x< apertureAvg α u s x:=by
    have H:0 ≤ η*(s/s^d)*(G.mass (ball x (4*s))).toReal:=by positivity
    linarith
  obtain ⟨v,hv,hval⟩:=(isCompact_closedBall (0:BVSpace d) (α*s)).exists_sSup_image_eq
    ⟨0,by simp [mem_closedBall,dist_zero_right,mul_nonneg hα.le hs.le]⟩
    (show ContinuousOn (fun v:BVSpace d=>ballAvg u (x+v) s) _ from ((ballAvg_continuous hu hs).comp (continuous_const.add continuous_id)).continuousOn)
  have hCenter:dist (x+v) x ≤ α*s:=by
    rw [dist_eq_norm,add_sub_cancel_left]
    simpa [mem_closedBall,dist_zero_right] using hv
  have H:actualPreciseRep u x< ballAvg u (x+v) s:=by
    rw [apertureAvg_eq_offset_image,hval] at hA
    exact hA
  apply ((ENNReal.ofReal_lt_ofReal_iff (hB.trans_lt H)).mpr H).trans_le
  rw [←posBallAvg_real hu hn (x+v) hs]
  exact posAvg_le_max hs hCenter

end
end R136

end

/-! ## R136.BVGradientRepresentation -/

@[expose] public section
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 1800000

/-- A finite-reference-measure L² distribution bound in each coordinate
genuinely yields a finite polar gradient. All coordinates are recovered by
the Hilbert representation and no distribution assumption is introduced. -/
theorem actualGradient_of_L2_actions {d:ℕ} (μ:Measure (BVSpace d)) [IsFiniteMeasure μ]
    (u:BVSpace d→ℝ) (hu:LocallyIntegrable u volume)
    (hBound:∀ i:Fin d,∃ C:ℝ,0 ≤ C ∧ ∀ φ:BVTestSpace d,
      ‖BVTestAction u hu (EuclideanSpace.single i 1) φ‖ ≤ C*‖BVTestL2 μ φ‖):
    ∃ G:PolarGradient univ u,G.mass≪μ:=by
  have hr(i:Fin d):∃ F:Lp ℝ 2 μ,
      ∀ φ:BVTestSpace d,BVTestAction u hu (EuclideanSpace.single i 1) φ=∫ x,φ.1 x*F x ∂μ:=by
    obtain ⟨C,hC,hb⟩:=hBound i
    exact BVTestAction_representation μ u hu _ hC hb
  choose F hF using hr
  let f(i:Fin d):BVSpace d→ℝ:=(Lp.aestronglyMeasurable (F i)).mk (F i)
  have hfm(i:Fin d):Measurable (f i):=(Lp.aestronglyMeasurable (F i)).stronglyMeasurable_mk.measurable
  have hfe(i:Fin d):f i=ᵐ[μ]F i:=(Lp.aestronglyMeasurable (F i)).ae_eq_mk.symm
  have hfi(i:Fin d):Integrable (f i) μ:=((Lp.memLp (F i)).integrable (by norm_num)).congr (hfe i).symm
  let V:=fun x:BVSpace d=>∑ i:Fin d,f i x • EuclideanSpace.single i (1:ℝ)
  have hVm:Measurable V:=Finset.measurable_sum _ (fun i _=>(hfm i).smul measurable_const)
  have hVi:Integrable V μ:=integrable_finsetSum _ (fun i _=>(hfi i).smul_const _)
  have hDeriv:∀ (φ:BVSpace d→ℝ),ContDiff ℝ ((⊤:ℕ∞):WithTop ℕ∞) φ→HasCompactSupport φ→
      ∀ v:BVSpace d,-(∫ x,u x*fderiv ℝ φ x v)=∫ x,φ x*@inner ℝ _ _ (V x) v ∂μ:=by
    intro φ hφ hφK v
    let ψ:BVTestSpace d:=⟨φ,hφ,hφK⟩
    have hv:v=∑ i:Fin d,v i • EuclideanSpace.single i (1:ℝ):=by
      simpa only [EuclideanSpace.basisFun_repr,EuclideanSpace.basisFun_apply] using ((EuclideanSpace.basisFun (Fin d) ℝ).sum_repr v).symm
    have hId(i:Fin d):-(∫ x,u x*fderiv ℝ φ x (EuclideanSpace.single i 1))=
        ∫ x,φ x*f i x ∂μ:=by
      have H:=hF i ψ
      change -(∫ x,u x*fderiv ℝ φ x (EuclideanSpace.single i 1))=∫ x,φ x*F i x ∂μ at H
      rw [H]
      exact integral_congr_ae ((hfe i).symm.mono (fun x hx=>by change φ x*(F i) x=φ x*f i x;rw [hx]))
    obtain ⟨B,hB⟩:=hφK.exists_bound_of_continuous hφ.continuous
    have hT(i:Fin d):Integrable (fun x=>φ x*f i x) μ:=
      (hfi i).bdd_mul (c:=B) hφ.continuous.aestronglyMeasurable (Filter.Eventually.of_forall (hB))
    calc
      _ = -(∫ x,∑ i:Fin d,v i*(u x*fderiv ℝ φ x (EuclideanSpace.single i 1))) := by
        apply congrArg Neg.neg
        apply integral_congr_ae
        apply Eventually.of_forall
        intro x
        conv_lhs => rw [hv]
        simp only [_root_.map_sum,map_smul,smul_eq_mul,Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i hi
        ring
      _ = ∑ i:Fin d,v i*(-(∫ x,u x*fderiv ℝ φ x (EuclideanSpace.single i 1))) := by
        rw [integral_finsetSum _ (fun i _=>(local_test_product_integrable hu φ (hφ.of_le (by norm_num)) hφK (EuclideanSpace.single i 1)).const_mul _)]
        simp_rw [integral_const_mul,mul_neg,Finset.sum_neg_distrib]
      _ = ∑ i:Fin d,v i*(∫ x,φ x*f i x ∂μ) := by simp_rw [hId]
      _ = ∫ x,∑ i:Fin d,v i*(φ x*f i x) ∂μ:=by
        rw [integral_finsetSum _ (fun i _=>(hT i).const_mul _)]
        simp_rw [integral_const_mul]
      _ = _ := by
        apply integral_congr_ae
        apply Eventually.of_forall
        intro x
        unfold V
        simp only [sum_inner,real_inner_smul_left,EuclideanSpace.inner_single_left,conj_trivial,one_mul,Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i hi
        ring
  exact ⟨densityPolar μ V hVm hVi hDeriv,withDensity_absolutelyContinuous _ _⟩

end
end R136

end

/-! ## R136.BVWeightedTruncation -/

@[expose] public section
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical Convolution
noncomputable section
set_option maxHeartbeats 1800000

def absTestKernel {d:ℕ} (φ:BVSpace d→ℝ) (n:ℕ) (y:BVSpace d):ℝ≥0∞:=
  ∫⁻ x,ENNReal.ofReal |φ x| *ENNReal.ofReal ((shrinkingBump d n).normed volume (x-y))

lemma absTestKernel_bound {d:ℕ} (φ:BVSpace d→ℝ) {B:ℝ} (hb:∀ x,|φ x|≤ B) (n:ℕ) (y:BVSpace d):
    absTestKernel φ n y≤ ENNReal.ofReal B:=by
  unfold absTestKernel
  calc
    _ ≤ ∫⁻ x,ENNReal.ofReal B*ENNReal.ofReal ((shrinkingBump d n).normed volume (x-y)):=
      lintegral_mono (fun x=>mul_le_mul_left (ENNReal.ofReal_le_ofReal (hb x)) _)
    _=_:=by rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,normedBump_shift_integral,mul_one]

lemma absTestKernel_eq_mollification {d:ℕ} (φ:BVSpace d→ℝ) (hφ:Continuous φ) (n:ℕ) (y:BVSpace d):
    absTestKernel φ n y=ENNReal.ofReal (mollification (fun x=>|φ x|) n y):=by
  let b:=shrinkingBump d n
  let k:=b.normed volume
  have hK:HasCompactSupport k:=b.hasCompactSupport_normed (μ:=volume)
  have hk:Continuous k:=b.continuous_normed
  have hI:Integrable (fun x=>|φ x| *k (y-x)) volume:=
    hK.convolutionExists_right (lsmul ℝ ℝ) hφ.abs.locallyIntegrable hk y
  change (∫⁻ x,ENNReal.ofReal |φ x| *ENNReal.ofReal (k (x-y)))=
    ENNReal.ofReal (∫ x,|φ x| *k (y-x))
  rw [ofReal_integral_eq_lintegral_ofReal hI (Eventually.of_forall (fun x=>mul_nonneg (abs_nonneg _) (b.nonneg_normed _)))]
  apply lintegral_congr
  intro x
  rw [←ENNReal.ofReal_mul (abs_nonneg _),show k (x-y)=k (y-x) from by
    rw [show x-y= -(y-x) by abel];exact b.normed_neg _]

lemma absTestKernel_tends {d:ℕ} (φ:BVSpace d→ℝ) (hφ:Continuous φ) (y:BVSpace d):
    Tendsto (fun n=>absTestKernel φ n y) atTop (𝓝 (ENNReal.ofReal |φ y|)):=by
  simp_rw [absTestKernel_eq_mollification φ hφ]
  apply ENNReal.continuous_ofReal.continuousAt.tendsto.comp
  have H:=ContDiffBump.convolution_tendsto_right_of_continuous (μ:=volume) (φ:=shrinkingBump d)
    (shrinkingBump_radius_tends d) hφ.abs y
  convert H using 1
  funext n
  unfold mollification
  rw [←convolution_flip]
  congr 1
  ext a b
  simp [lsmul_apply,mul_comm]

lemma truncKernel_le_absTestKernel {d:ℕ} (u φ:BVSpace d→ℝ) (l δ:ℝ) (n:ℕ) (y:BVSpace d):
    truncKernel u φ l δ n y ≤ absTestKernel φ n y:=by
  apply lintegral_mono
  intro x
  calc
    _ ≤ ENNReal.ofReal 1*ENNReal.ofReal |φ x| *ENNReal.ofReal ((shrinkingBump d n).normed volume (x-y)):=
      mul_le_mul_left (mul_le_mul_left (ENNReal.ofReal_le_ofReal (clipSlope_le_one _ _ _)) _) _
    _=_:=by simp

/-- The actual hard minimum has distribution bounded by integration of the
absolute test against input variation, rather than merely the sup norm. -/
theorem hardMin_weighted_action {d:ℕ} {u:BVSpace d→ℝ}
    (hu:LocallyIntegrable u volume) (G:PolarGradient univ u) (l:ℝ)
    (φ:BVSpace d→ℝ) (hφ:ContDiff ℝ ((⊤:ℕ∞):WithTop ℕ∞) φ)
    (hK:HasCompactSupport φ) (v:BVSpace d):
    |∫ x,min (u x) l*fderiv ℝ φ x v| ≤ ‖v‖*(∫ x,|φ x| ∂G.mass):=by
  letI:IsFiniteMeasure G.mass:=⟨G.finite⟩
  obtain ⟨B,hB⟩:=hK.exists_bound_of_continuous hφ.continuous
  have hB':∀ x,|φ x|≤ B:=fun x=>by simpa only [Real.norm_eq_abs] using hB x
  have hInt:Integrable (fun x=>|φ x|) G.mass:=
    (integrable_const B).mono' hφ.continuous.abs.aestronglyMeasurable (Eventually.of_forall fun x=>by rw [Real.norm_of_nonneg (abs_nonneg _)];exact hB' x)
  have Hker:Tendsto (fun n=>∫⁻ x,absTestKernel φ n x ∂G.mass) atTop (𝓝 (∫⁻ x,ENNReal.ofReal |φ x| ∂G.mass)):=by
    apply tendsto_lintegral_of_dominated_convergence (fun _=>ENNReal.ofReal B)
    · intro n
      rw [show absTestKernel φ n=(fun x=>ENNReal.ofReal (mollification (fun x=>|φ x|) n x)) from funext (absTestKernel_eq_mollification φ hφ.continuous n)]
      exact (mollification_contDiff hφ.continuous.abs.locallyIntegrable n).continuous.measurable.ennreal_ofReal
    · intro n
      exact Eventually.of_forall (absTestKernel_bound φ hB' n)
    · rw [lintegral_const]
      exact (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)).ne
    · exact Eventually.of_forall (absTestKernel_tends φ hφ.continuous)
  have hKmul:Tendsto (fun n=>ENNReal.ofReal ‖v‖*(∫⁻ x,absTestKernel φ n x ∂G.mass)) atTop (𝓝
      (ENNReal.ofReal ‖v‖*(∫⁻ x,ENNReal.ofReal |φ x| ∂G.mass))):=
    (ENNReal.continuous_const_mul ENNReal.ofReal_ne_top).continuousAt.tendsto.comp Hker
  have hSoft(δ:ℝ):ENNReal.ofReal |∫ x,softMin l δ (u x)*fderiv ℝ φ x v|≤
      ENNReal.ofReal ‖v‖*(∫⁻ x,ENNReal.ofReal |φ x| ∂G.mass):=by
    apply le_of_tendsto_of_tendsto' (ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (lipOne_mollification_test_tendsto hu G (softMin_lipschitz l δ) φ hφ hK v).abs) hKmul
    intro n
    exact (softMin_mollification_action_bound hu G l δ n φ (hφ.of_le (by norm_num)) hK v).trans
      (mul_le_mul_right (lintegral_mono (truncKernel_le_absTestKernel u φ l δ n)) _)
  have hHard:ENNReal.ofReal |∫ x,min (u x) l*fderiv ℝ φ x v|≤ ENNReal.ofReal ‖v‖*(∫⁻ x,ENNReal.ofReal |φ x| ∂G.mass):=
    le_of_tendsto_of_tendsto' (ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (softMin_test_tendsto_hardMin hu l φ (hφ.of_le (by norm_num)) hK v).abs) tendsto_const_nhds
      (fun n=>hSoft (1/((n:ℝ)+1)))
  rw [←ofReal_integral_eq_lintegral_ofReal hInt (Eventually.of_forall (fun _=>abs_nonneg _)),
    ←ENNReal.ofReal_mul (norm_nonneg _)] at hHard
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (norm_nonneg _) (integral_nonneg (fun _=>abs_nonneg _)))).mp hHard

end
end R136

end

/-! ## R136.BVAbsoluteValue -/

@[expose] public section
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical Convolution
noncomputable section
set_option maxHeartbeats 1800000

lemma BVTest_L1_le_L2 {d:ℕ} (μ:Measure (BVSpace d)) [IsFiniteMeasure μ] (φ:BVTestSpace d):
    (∫ x,|φ.1 x| ∂μ) ≤ (μ univ ^ (1/2:ℝ)).toReal*‖BVTestL2 μ φ‖:=by
  have hL:=BVTestSpace_memLp μ φ
  have hI:=hL.integrable (by norm_num)
  have H:=eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ:=μ) (p:=1) (q:=2) (by norm_num) hL.aestronglyMeasurable
  have H0:eLpNorm (φ:BVSpace d→ℝ) 1 μ=∫⁻ x,ENNReal.ofReal |φ.1 x| ∂μ:=by
    rw [eLpNorm_one_eq_lintegral_enorm hL.aestronglyMeasurable]
    simp only [←ofReal_norm,Real.norm_eq_abs]
  rw [H0,←ofReal_integral_eq_lintegral_ofReal hI.abs (Eventually.of_forall fun _=>abs_nonneg _)] at H
  have Htop:eLpNorm (φ:BVSpace d→ℝ) 2 μ * μ univ ^ (1/1 - 1/(2:ℝ)) < ⊤:=
    ENNReal.mul_lt_top hL.eLpNorm_lt_top (ENNReal.rpow_lt_top_of_nonneg (by norm_num) (measure_lt_top _ _).ne)
  norm_num at H
  have H':=ENNReal.toReal_mono
    (ENNReal.mul_lt_top hL.eLpNorm_lt_top (ENNReal.rpow_lt_top_of_nonneg (by norm_num:0≤(1/2:ℝ)) (measure_lt_top μ univ).ne)).ne H
  rw [ENNReal.toReal_ofReal (integral_nonneg fun _=>abs_nonneg _),ENNReal.toReal_mul,mul_comm] at H'
  rw [BVTestL2,LinearMap.coe_mk,AddHom.coe_mk,Lp.norm_toLp]
  exact H'

lemma abs_hardMin_identity (x:ℝ):|x|= -(min x 0 + min (-x) 0):=by
  rcases le_total x 0 with h|h
  · rw [abs_of_nonpos h,min_eq_left h,min_eq_right (by linarith:0 ≤ -x)];ring
  · rw [abs_of_nonneg h,min_eq_right h,min_eq_left (by linarith: -x≤0)];ring

lemma absolute_weighted_action {d:ℕ} {u:BVSpace d→ℝ}
    (hu:LocallyIntegrable u volume) (G:PolarGradient univ u)
    (φ:BVSpace d→ℝ) (hφ:ContDiff ℝ ((⊤:ℕ∞):WithTop ℕ∞) φ)
    (hK:HasCompactSupport φ) (v:BVSpace d):
    |∫ x,|u x| *fderiv ℝ φ x v| ≤ 2*‖v‖*(∫ x,|φ x| ∂G.mass):=by
  have H1:=hardMin_weighted_action hu G 0 φ hφ hK v
  have H2:=hardMin_weighted_action hu.neg (negativePolar G) 0 φ hφ hK v
  change |∫ x,min (-u x) 0*fderiv ℝ φ x v| ≤ ‖v‖*(∫ x,|φ x| ∂G.mass) at H2
  have h1:=local_test_product_integrable (lipOne_localIntegrable hu (hardMin_lipschitz 0)) φ (hφ.of_le (by norm_num)) hK v
  have h2:=local_test_product_integrable (lipOne_localIntegrable hu.neg (hardMin_lipschitz 0)) φ (hφ.of_le (by norm_num)) hK v
  have he:(∫ x,|u x| *fderiv ℝ φ x v)= -((∫ x,min (u x) 0*fderiv ℝ φ x v)+(∫ x,min (-u x) 0*fderiv ℝ φ x v)):=by
    change (∫ x,|u x| *fderiv ℝ φ x v)= -((∫ x,min (u x) 0*fderiv ℝ φ x v)+(∫ x,min ((-u) x) 0*fderiv ℝ φ x v))
    rw [←integral_add h1 h2,←integral_neg]
    apply integral_congr_ae
    apply Eventually.of_forall
    intro x
    change |u x| *fderiv ℝ φ x v= -(min (u x) 0*fderiv ℝ φ x v+min (-u x) 0*fderiv ℝ φ x v)
    rw [abs_hardMin_identity (u x)]
    ring
  rw [he,abs_neg]
  apply (abs_add_le _ _).trans
  linarith only [H1,H2]

/-- Absolute value of a genuine BV function has an actual finite derivative
absolutely continuous with respect to its original variation. -/
theorem actualBV_absolute_polar {d:ℕ} {u:BVSpace d→ℝ}
    (hu:LocallyIntegrable u volume) (G:PolarGradient univ u):
    ∃ H:PolarGradient univ (fun x=>|u x|),H.mass≪G.mass:=by
  letI:IsFiniteMeasure G.mass:=⟨G.finite⟩
  have hAbs:LocallyIntegrable (fun x=>|u x|) volume:=by simpa only [Real.norm_eq_abs] using locallyIntegrableOn_univ.mp (hu.locallyIntegrableOn univ).norm
  apply actualGradient_of_L2_actions G.mass (fun x=>|u x|) hAbs
  intro i
  let C:ℝ:=2*(G.mass univ ^ (1/2:ℝ)).toReal
  refine ⟨C,by positivity,?_⟩
  intro φ
  let v:=EuclideanSpace.single i (1:ℝ)
  change ‖-(∫ x,|u x| *fderiv ℝ φ.1 x v)‖ ≤ C*‖BVTestL2 G.mass φ‖
  rw [norm_neg,Real.norm_eq_abs]
  have H:=absolute_weighted_action hu G φ.1 φ.2.1 φ.2.2 v
  have hv:‖v‖=1:=by simp [v]
  rw [hv,mul_one] at H
  exact H.trans (by unfold C;nlinarith [BVTest_L1_le_L2 G.mass φ])

end
end R136

end

/-! ## R136.BVDifferencePolar -/

@[expose] public section
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1800000

lemma pullPolar_measurable {d:ℕ} {u:BVSpace d→ℝ} (G:PolarGradient univ u)
    (μ:Measure (BVSpace d)):Measurable (pullPolar G μ):=
  (Measure.measurable_rnDeriv G.mass μ).ennreal_toReal.smul G.polar_measurable

lemma pullPolar_inner_test {d:ℕ} {u:BVSpace d→ℝ} (G:PolarGradient univ u)
    (μ:Measure (BVSpace d)) [IsFiniteMeasure μ] (ha:G.mass≪μ)
    (φ:BVSpace d→ℝ) (v:BVSpace d):
    (∫ x,φ x*@inner ℝ _ _ (pullPolar G μ x) v ∂μ)=
      ∫ x,φ x*@inner ℝ _ _ (G.polar x) v ∂G.mass:=by
  letI:IsFiniteMeasure G.mass:=⟨G.finite⟩
  letI : G.mass.HaveLebesgueDecomposition μ := Measure.haveLebesgueDecomposition_of_finiteMeasure
  have H:=integral_rnDeriv_smul ha (f:=fun x=>φ x*@inner ℝ _ _ (G.polar x) v)
  change (∫ x,(G.mass.rnDeriv μ x).toReal • (φ x*@inner ℝ _ _ (G.polar x) v) ∂μ)=_ at H
  rw [←H]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro x
  change φ x*@inner ℝ _ _ (pullPolar G μ x) v=(G.mass.rnDeriv μ x).toReal • (φ x*@inner ℝ _ _ (G.polar x) v)
  rw [pullPolar,real_inner_smul_left,smul_eq_mul,mul_left_comm]

lemma pullPolar_inner_test_integrable {d:ℕ} {u:BVSpace d→ℝ} (G:PolarGradient univ u)
    (μ:Measure (BVSpace d)) [IsFiniteMeasure μ] (ha:G.mass≪μ)
    (φ:BVSpace d→ℝ) (hφ:Continuous φ) (hK:HasCompactSupport φ) (v:BVSpace d):
    Integrable (fun x=>φ x*@inner ℝ _ _ (pullPolar G μ x) v) μ:=by
  obtain ⟨C,hC⟩:=hK.exists_bound_of_continuous hφ
  apply ((pullPolar_integrable G μ ha).norm.const_mul (C*‖v‖)).mono'
    (hφ.aestronglyMeasurable.mul ((pullPolar_measurable G μ).aestronglyMeasurable.inner aestronglyMeasurable_const))
  apply Eventually.of_forall
  intro x
  change ‖φ x*@inner ℝ _ _ (pullPolar G μ x) v‖ ≤ C*‖v‖*‖pullPolar G μ x‖
  rw [Real.norm_eq_abs,abs_mul,←Real.norm_eq_abs]
  calc
    _ ≤ C*|@inner ℝ _ _ (pullPolar G μ x) v|:=mul_le_mul_of_nonneg_right (hC x) (abs_nonneg _)
    _ ≤ C*(‖pullPolar G μ x‖*‖v‖):=mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (le_trans (norm_nonneg _) (hC x))
    _ = C*‖v‖*‖pullPolar G μ x‖:=by ring

def differenceDensity {d:ℕ} {u w:BVSpace d→ℝ} (G:PolarGradient univ u) (H:PolarGradient univ w)
    (x:BVSpace d):BVSpace d:=pullPolar G (G.mass+H.mass) x-pullPolar H (G.mass+H.mass) x

def differencePolar {d:ℕ} {u w:BVSpace d→ℝ} (hu:LocallyIntegrable u volume) (hw:LocallyIntegrable w volume)
    (G:PolarGradient univ u) (H:PolarGradient univ w):PolarGradient univ (fun x=>u x-w x):=by
  letI:IsFiniteMeasure G.mass:=⟨G.finite⟩
  letI:IsFiniteMeasure H.mass:=⟨H.finite⟩
  let μ:=G.mass+H.mass
  haveI:IsFiniteMeasure μ:=by unfold μ;infer_instance
  have hG:G.mass≪μ:=Measure.absolutelyContinuous_of_le (Measure.le_add_right le_rfl)
  have hH:H.mass≪μ:=Measure.absolutelyContinuous_of_le (Measure.le_add_left le_rfl)
  refine densityPolar μ (differenceDensity G H)
    ((pullPolar_measurable G μ).sub (pullPolar_measurable H μ))
    ((pullPolar_integrable G μ hG).sub (pullPolar_integrable H μ hH)) ?_
  intro φ hφ hK v
  change -(∫ x,(u x-w x)*fderiv ℝ φ x v)=∫ x,φ x*@inner ℝ _ _ (pullPolar G μ x-pullPolar H μ x) v ∂μ
  simp_rw [sub_mul,inner_sub_left,mul_sub]
  rw [integral_sub (local_test_product_integrable hu φ (hφ.of_le (by norm_num)) hK v)
    (local_test_product_integrable hw φ (hφ.of_le (by norm_num)) hK v),
    integral_sub (pullPolar_inner_test_integrable G μ hG φ hφ.continuous hK v)
      (pullPolar_inner_test_integrable H μ hH φ hφ.continuous hK v),
    pullPolar_inner_test G μ hG φ v,pullPolar_inner_test H μ hH φ v,
    ←G.ibp φ hφ hK (subset_univ _) v,←H.ibp φ hφ hK (subset_univ _) v]
  ring

end
end R136

end

/-! ## R136.BVFullLocality -/

@[expose] public section
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1800000

lemma strongApproxValue_sub {d:ℕ} {u w:BVSpace d→ℝ} (hu:LocallyIntegrable u volume) (hw:LocallyIntegrable w volume)
    {x:BVSpace d} {L M:ℝ} (hL:strongApproxValue u x L) (hM:strongApproxValue w x M):
    strongApproxValue (fun z=>u z-w z) x (L-M):=by
  unfold strongApproxValue at *
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (show Tendsto (fun r=>posBallAvg (fun z=>ENNReal.ofReal |u z-L|) x r+
      posBallAvg (fun z=>ENNReal.ofReal |w z-M|) x r) (𝓝[>] (0:ℝ)) (𝓝 0) from by
      simpa only [add_zero] using hL.add hM) (Eventually.of_forall (fun _=>zero_le))
  apply Eventually.of_forall
  intro r
  unfold posBallAvg
  calc
    _ ≤ (∫⁻ z in ball x r,ENNReal.ofReal |u z-L|+ENNReal.ofReal |w z-M|)/volume (ball x r):=by
      apply mul_le_mul_left
      apply lintegral_mono
      intro z
      change ENNReal.ofReal |u z-w z-(L-M)| ≤ ENNReal.ofReal |u z-L|+ENNReal.ofReal |w z-M|
      rw [←ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _),show u z-w z-(L-M)=u z-L-(w z-M) by ring]
      apply ENNReal.ofReal_le_ofReal
      rw [sub_eq_add_neg]
      simpa only [abs_neg] using abs_add_le (u z-L) (-(w z-M))
    _=_:=by
      have hm : AEMeasurable (fun z => ENNReal.ofReal |u z-L|) volume := by
        have H : AEMeasurable (fun z => ENNReal.ofReal |(u - (fun _ : BVSpace d => L)) z|) volume :=
          (hu.aestronglyMeasurable.aemeasurable.sub aemeasurable_const).abs.ennreal_ofReal
        exact H.congr (Eventually.of_forall (fun z => by simp only [Pi.sub_apply]))
      rw [lintegral_add_left' hm.restrict]
      exact ENNReal.add_div

/-- Locality of the genuine vector derivative of two BV functions on any
measurable set where their finite strong approximate values agree. -/
theorem actualBV_vectorDensity_eq_on_strongContact {d:ℕ} [Nonempty (Fin d)]
    {u w:BVSpace d→ℝ} (hu:LocallyIntegrable u volume) (hw:LocallyIntegrable w volume)
    (G:PolarGradient univ u) (H:PolarGradient univ w) {A:Set (BVSpace d)}
    (hA:MeasurableSet A) (hcontact:∀ x∈A,∃ L:ℝ,strongApproxValue u x L ∧ strongApproxValue w x L):
    pullPolar G (G.mass+H.mass)=ᵐ[(G.mass+H.mass).restrict A] pullPolar H (G.mass+H.mass):=by
  have hzero:=actualBV_mass_zero_strongLevel (hu.sub hw) (differencePolar hu hw G H) hA
    (fun x hx=>by
      obtain ⟨L,hL,hM⟩:=hcontact x hx
      have he : u-w = (fun z => u z-w z) := by funext z; rw [Pi.sub_apply]
      rw [he]
      simpa only [_root_.sub_self] using strongApproxValue_sub hu hw hL hM)
  change vectorDensity (G.mass+H.mass) (differenceDensity G H) A=0 at hzero
  have hF:Measurable (differenceDensity G H):=
    (pullPolar_measurable G _).sub (pullPolar_measurable H _)
  filter_upwards [vectorDensity_zero_ae hF hA hzero] with x hx
  exact sub_eq_zero.mp hx

theorem actualBV_mass_eq_on_strongContact {d:ℕ} [Nonempty (Fin d)]
    {u w:BVSpace d→ℝ} (hu:LocallyIntegrable u volume) (hw:LocallyIntegrable w volume)
    (G:PolarGradient univ u) (H:PolarGradient univ w) {A:Set (BVSpace d)}
    (hA:MeasurableSet A) (hcontact:∀ x∈A,∃ L:ℝ,strongApproxValue u x L ∧ strongApproxValue w x L):
    G.mass.restrict A=H.mass.restrict A:=by
  letI:IsFiniteMeasure G.mass:=⟨G.finite⟩
  letI:IsFiniteMeasure H.mass:=⟨H.finite⟩
  let μ:=G.mass+H.mass
  haveI:IsFiniteMeasure μ:=by unfold μ;infer_instance
  have hG:G.mass≪μ:=Measure.absolutelyContinuous_of_le (Measure.le_add_right le_rfl)
  have hH:H.mass≪μ:=Measure.absolutelyContinuous_of_le (Measure.le_add_left le_rfl)
  have hv:=actualBV_vectorDensity_eq_on_strongContact hu hw G H hA hcontact
  have hrn:G.mass.rnDeriv μ=ᵐ[μ.restrict A]H.mass.rnDeriv μ:=by
    filter_upwards [hv,ae_restrict_of_ae (pullPolar_norm G μ hG),ae_restrict_of_ae (pullPolar_norm H μ hH),
      ae_restrict_of_ae (Measure.rnDeriv_lt_top G.mass μ),ae_restrict_of_ae (Measure.rnDeriv_lt_top H.mass μ)] with x hx h1 h2 hgt hht
    apply (ENNReal.toReal_eq_toReal_iff' hgt.ne hht.ne).mp
    rw [←h1,←h2,hx]
  letI : G.mass.HaveLebesgueDecomposition μ := Measure.haveLebesgueDecomposition_of_finiteMeasure
  letI : H.mass.HaveLebesgueDecomposition μ := Measure.haveLebesgueDecomposition_of_finiteMeasure
  rw [←Measure.withDensity_rnDeriv_eq G.mass μ hG,←Measure.withDensity_rnDeriv_eq H.mass μ hH,
    restrict_withDensity hA,restrict_withDensity hA,withDensity_congr_ae hrn]

end
end R136

end
