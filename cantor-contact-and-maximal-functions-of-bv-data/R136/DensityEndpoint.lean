module

public import R136.ActualBlowupContradiction
public import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import R136.ActualWeakType
public import Mathlib.Analysis.Normed.Module.HahnBanach
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.LinearAlgebra.Isomorphisms
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.Topology.ContinuousMap.CompactlySupported
public import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! ## R136.BlowupNormalize -/

@[expose] public section
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical Convolution
noncomputable section
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 200000

lemma datum_sub_const_locallyIntegrable {d:ℕ} {u:BVSpace d→ℝ} (hu:LocallyIntegrable u volume) (m:ℝ):
    LocallyIntegrable (fun x=>u x-m) volume:=hu.sub (locallyIntegrable_const _)

def subtractConstantPolar {d:ℕ} {u:BVSpace d→ℝ} (hu:LocallyIntegrable u volume)
    (G:PolarGradient univ u) (m:ℝ):PolarGradient univ (fun x=>u x-m):=by
  refine { mass:=G.mass
           finite:=G.finite
           supported:=G.supported
           polar:=G.polar
           polar_measurable:=G.polar_measurable
           polar_unit:=G.polar_unit
           ibp:=?_ }
  intro φ hφ hK hs v
  simp_rw [sub_mul]
  rw [integral_sub (local_test_product_integrable hu φ (hφ.of_le (by norm_num)) hK v)
    (local_test_product_integrable (locallyIntegrable_const _) φ (hφ.of_le (by norm_num)) hK v),
    integral_const_mul,integral_test_deriv_zero φ hφ hK v,mul_zero,sub_zero]
  exact G.ibp φ hφ hK hs v

lemma strongApproxValue_sub_const {d:ℕ} {u:BVSpace d→ℝ} {x:BVSpace d} {L:ℝ}
    (h:strongApproxValue u x L) (m:ℝ):strongApproxValue (fun x=>u x-m) x (L-m):=by
  unfold strongApproxValue at *
  convert h using 2
  congr 1
  funext y
  congr 2
  ring

lemma ballAvg_sub_const {d:ℕ} {u:BVSpace d→ℝ} (hu:LocallyIntegrable u volume)
    (z:BVSpace d) {s:ℝ} (hs:0< s) (m:ℝ):ballAvg (fun x=>u x-m) z s=ballAvg u z s-m:=by
  let μ:=volume.restrict (ball z s)
  have hI:Integrable u μ:=localIntegrable_ball hu z s
  letI:IsFiniteMeasure μ:=⟨by simpa [μ] using (measure_ball_lt_top (μ:=volume) (x:=z) (r:=s))⟩
  have hV:0<(volume (ball z s)).toReal:=ENNReal.toReal_pos (measure_ball_pos volume z hs).ne' measure_ball_lt_top.ne
  unfold ballAvg
  rw [integral_sub hI (integrable_const _),integral_const,smul_eq_mul,Measure.real_def,Measure.restrict_apply_univ]
  field_simp [hV.ne']
  rfl

lemma polar_fixed_direction_error {d:ℕ} {u:BVSpace d→ℝ} (G:PolarGradient univ u) (e e':BVSpace d) (D:Set (BVSpace d)):
    (∫ x in D,‖G.polar x-e‖ ∂G.mass) ≤ (∫ x in D,‖G.polar x-e'‖ ∂G.mass)+‖e'-e‖*(G.mass D).toReal:=by
  letI:IsFiniteMeasure G.mass:=⟨G.finite⟩
  rw [←mul_comm ((G.mass D).toReal),←show (∫ _x in D,‖e'-e‖ ∂G.mass)=(G.mass D).toReal*‖e'-e‖ by rw [integral_const,smul_eq_mul,Measure.real_def,Measure.restrict_apply_univ]]
  rw [←integral_add (polar_error_integrable G e' D) (integrable_const _)]
  apply integral_mono_of_nonneg (Eventually.of_forall fun _=>norm_nonneg _) ((polar_error_integrable G e' D).add (integrable_const _))
  apply Eventually.of_forall
  intro x
  exact norm_sub_le_norm_sub_add_norm_sub _ e' _

/-- A normalized bad sequence cannot exist, without assuming a compactness
or limiting-profile receiver. Only actual data on a fixed ball and genuine
small bad-set/polar errors enter. -/
theorem no_normalized_bad_sequence {d:ℕ} [Nonempty (Fin d)]
    (us:ℕ→BVSpace d→ℝ) (G:∀ n,PolarGradient univ (us n))
    (hu:∀ n,LocallyIntegrable (us n) volume) (es:ℕ→BVSpace d) (he:∀ n,‖es n‖=1)
    {α c:ℝ} (hα:0<α) (hc:0< c)
    (hmassUp:∀ n,(G n).mass (ball 0 1) ≤ 1)
    (hmassLow:∀ n,c ≤ ((G n).mass (ball 0 (1/2))).toReal)
    (herr:Tendsto (fun n=>∫ x in ball 0 1,‖(G n).polar x-es n‖ ∂(G n).mass) atTop (𝓝 0))
    (A:ℕ→Set (BVSpace d)) (hA:∀ n,MeasurableSet (A n)) (L:ℕ→BVSpace d→ℝ)
    (hgood:∀ n y,y∈A n→strongApproxValue (us n) y (L n y))
    (hbad:Tendsto (fun n=>(G n).mass (ball 0 1\A n)) atTop (𝓝 0))
    (err:ℕ→ℕ→ℝ) (hErr:∀ k,Tendsto (fun n=>err n k) atTop (𝓝 0))
    (hfail:∀ n y,y∈A n→∀ k z,dist z y ≤ α*dyadicRadius k→ball y (4*dyadicRadius k)⊆ball 0 1→
      ballAvg (us n) z (dyadicRadius k) ≤ L n y+err n k):False:=by
  let s:ℝ:=15/16
  let R:ℝ:=7/8
  let r:ℝ:=3/4
  let m:=fun n=>realBallMean (us n) 0 s
  let v:=fun n x=>us n x-m n
  let H:∀ n,PolarGradient univ (v n):=fun n=>subtractConstantPolar (hu n) (G n) (m n)
  have hv(n:ℕ):LocallyIntegrable (v n) volume:=datum_sub_const_locallyIntegrable (hu n) (m n)
  have hI(n:ℕ):IntegrableOn (v n) (ball 0 s) volume:=localIntegrable_ball (hv n) 0 s
  have hL1(n:ℕ):(∫ x in ball 0 s,‖v n x‖) ≤ (2:ℝ)^d*(2*s):=by
    have HH:=bv_poincare_ball (hu n) (G n) (0:BVSpace d) (by dsimp [s];norm_num:0< s) (by dsimp [s];norm_num:s< 1)
    have HE:ENNReal.ofReal (∫ x in ball 0 s,‖v n x‖)=(∫⁻ x in ball 0 s,ENNReal.ofReal |us n x-m n|):=by
      rw [ofReal_integral_norm_eq_lintegral_enorm (hI n)]
      simp only [Real.eNorm_eq_ofReal_abs,v]
    apply (ENNReal.ofReal_le_ofReal_iff (by positivity:0 ≤ (2:ℝ)^d*(2*s))).mp
    rw [HE]
    refine HH.trans ?_
    rw [ENNReal.ofReal_mul (by positivity:(0:ℝ) ≤ 2^d),ENNReal.ofReal_pow (by norm_num:(0:ℝ) ≤ 2),ENNReal.ofReal_ofNat]
    exact (mul_le_mul_right (hmassUp n) _).trans_eq (mul_one _)
  obtain ⟨e,heS,ι,hι,heT⟩:=(isCompact_sphere (0:BVSpace d) 1).tendsto_subseq (fun n=>by simpa [mem_sphere,dist_zero_right] using he n)
  have he1:‖e‖=1:=by simpa [mem_sphere,dist_zero_right] using heS
  obtain ⟨u,j,hj,huI,huT⟩:=bv_local_compactness (v ∘ ι) (fun n=>hv _) (fun n=>H (ι n)) (0:BVSpace d)
    (r:=R) (s:=s) (R:=1) (M:=(2:ℝ)^d*(2*s)) (N:=1)
    (by dsimp [s,R];norm_num) (by dsimp [s];norm_num) (by positivity) (by norm_num)
    (fun n=>hL1 _) (fun n=>by simpa [H,subtractConstantPolar] using hmassUp (ι n))
  let ρ:=ι ∘ j
  have hρ:StrictMono ρ:=hι.comp hj
  let B:=ball (0:BVSpace d) R
  let w:=B.indicator u
  have hwI:Integrable w volume:=(integrable_indicator_iff measurableSet_ball).mpr huI
  have hwT:Tendsto (fun n=>∫ x in B,‖v (ρ n) x-w x‖) atTop (𝓝 0):=by
    have hEq(n:ℕ):(∫ x in B,‖v (ρ n) x-w x‖)=(∫ x in B,‖v (ι (j n)) x-u x‖):=by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_ball (x:=(0:BVSpace d)) (ε:=R))] with x hx
      simp [w,B,hx,ρ]
    simp_rw [hEq]
    exact huT
  have herr':Tendsto (fun n=>∫ x in B,‖(H (ρ n)).polar x-e‖ ∂(H (ρ n)).mass) atTop (𝓝 0):=by
    have HB:B⊆ball (0:BVSpace d) 1:=ball_subset_ball (by dsimp [R];norm_num)
    have H0:Tendsto (fun n=>∫ x in B,‖(G (ρ n)).polar x-es (ρ n)‖ ∂(G (ρ n)).mass) atTop (𝓝 0):=by
      apply squeeze_zero (fun _=>integral_nonneg (fun _=>norm_nonneg _)) _ (herr.comp hρ.tendsto_atTop)
      intro n
      exact integral_mono_measure (Measure.restrict_mono HB (le_refl _)) (Eventually.of_forall fun _=>norm_nonneg _) (polar_error_integrable (G (ρ n)) (es (ρ n)) _)
    have He:Tendsto (fun n=>‖es (ρ n)-e‖) atTop (𝓝 0):=by
      have HT:=heT.comp hj.tendsto_atTop
      simpa [Function.comp_def,ρ,←dist_eq_norm] using HT.dist (tendsto_const_nhds (x:=e))
    have HU:Tendsto (fun n=>(∫ x in B,‖(G (ρ n)).polar x-es (ρ n)‖ ∂(G (ρ n)).mass)+‖es (ρ n)-e‖) atTop (𝓝 0):=by
      simpa using H0.add He
    apply squeeze_zero (fun _=>integral_nonneg (fun _=>norm_nonneg _)) _ HU
    intro n
    change (∫ x in B,‖(G (ρ n)).polar x-e‖ ∂(G (ρ n)).mass) ≤ _
    refine (polar_fixed_direction_error (G (ρ n)) e (es (ρ n)) B).trans ?_
    apply add_le_add_right
    have hm:((G (ρ n)).mass B).toReal ≤ 1:=by
      simpa using ENNReal.toReal_mono ENNReal.one_ne_top ((measure_mono HB).trans (hmassUp (ρ n)))
    exact mul_le_mul_of_nonneg_left hm (norm_nonneg _) |>.trans_eq (mul_one _)
  have hbad':Tendsto (fun n=>(H (ρ n)).mass (B\A (ρ n))) atTop (𝓝 0):=by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hbad.comp hρ.tendsto_atTop) (fun _=>zero_le) _
    intro n
    change (G (ρ n)).mass (B\A (ρ n)) ≤ _
    exact measure_mono (Set.diff_subset_diff_left (ball_subset_ball (by dsimp [R];norm_num)))
  apply actual_blowup_contradiction (u:=w) (us:=v ∘ ρ) hwI.locallyIntegrable (fun n=>H (ρ n)) (fun n=>hv _)
    (R:=R) (r:=r) (r₀:=1/2) (α:=α) (c:=c) (by norm_num) (by dsimp [r];norm_num) (by dsimp [r,R];norm_num)
    hα hc hwT e he1 herr' (fun n=>hmassLow (ρ n)) (A ∘ ρ) (fun n=>hA _) (fun n x=>L (ρ n) x-m (ρ n))
    (fun n y hy=>strongApproxValue_sub_const (hgood (ρ n) y hy) (m (ρ n))) hbad' (fun n k=>err (ρ n) k)
    (fun k=>(hErr k).comp hρ.tendsto_atTop)
  intro n y hy k z hz hball
  change ballAvg (fun x=>us (ρ n) x-m (ρ n)) z (dyadicRadius k) ≤ _
  rw [ballAvg_sub_const (hu (ρ n)) z (dyadicRadius_pos k)]
  have H':=hfail (ρ n) y hy k z hz (hball.trans (ball_subset_ball (by dsimp [R];norm_num)))
  linarith

end
end R136

end

/-! ## R136.DyadicMeasureSelection -/

@[expose] public section
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical Convolution
noncomputable section
set_option maxHeartbeats 2100000

def fourRadius (n:ℕ):ℝ:=((4:ℝ)⁻¹)^n
lemma fourRadius_pos (n:ℕ):0< fourRadius n:=by unfold fourRadius;positivity
lemma fourRadius_tends:Tendsto fourRadius atTop (𝓝 0):=tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
lemma fourRadius_dyadic (n:ℕ):fourRadius n=dyadicRadius (2*n):=by unfold fourRadius dyadicRadius;rw [pow_mul];norm_num
lemma fourRadius_add (n m:ℕ):fourRadius (n+m)=fourRadius n*fourRadius m:=pow_add _ _ _
lemma fourRadius_succ (n:ℕ):fourRadius (n+1)=fourRadius n/4:=by unfold fourRadius;rw [pow_succ,div_eq_mul_inv]

lemma fourRadius_tends_pos:Tendsto fourRadius atTop (𝓝[>] 0):=by
  apply tendsto_nhdsWithin_iff.mpr
  exact ⟨fourRadius_tends,Eventually.of_forall fourRadius_pos⟩

lemma measure_ratio_eventual_finite {d:ℕ} (μ:Measure (BVSpace d)) [IsFiniteMeasure μ]:
    ∀ᵐ x ∂μ,∃ C:ℝ≥0∞,C≠⊤ ∧ ∀ᶠ n:ℕ in atTop,volume (closedBall x (fourRadius n))  ≤  C*μ (closedBall x (fourRadius n)) :=by
  filter_upwards [Besicovitch.ae_tendsto_rnDeriv (volume:Measure (BVSpace d)) μ,Measure.rnDeriv_ne_top (volume:Measure (BVSpace d)) μ] with x hx hfin
  let C:ℝ≥0∞:=volume.rnDeriv μ x+1
  have hC:C≠⊤:=(ENNReal.add_lt_top.mpr ⟨hfin.lt_top,ENNReal.one_lt_top⟩).ne
  have hlt:volume.rnDeriv μ x< C:=ENNReal.lt_add_right hfin one_ne_zero
  refine ⟨C,hC,?_⟩
  filter_upwards [(hx.comp fourRadius_tends_pos).eventually (Iio_mem_nhds hlt)] with n hn
  have hn':volume (closedBall x (fourRadius n))/μ (closedBall x (fourRadius n))  ≤  C:=hn.le
  exact (ENNReal.div_le_iff_le_mul (Or.inr hC) (Or.inl (measure_ne_top _ _))).mp hn'

/-- A closed-ball differentiation argument gives arbitrarily small dyadic
radii with a nontrivial closed quarter-ball mass. This avoids any assumed
packing receiver and accommodates possible mass on spherical boundaries. -/
theorem measure_frequent_four_doubling {d:ℕ} [Nonempty (Fin d)] (μ:Measure (BVSpace d)) [IsFiniteMeasure μ]:
    ∀ᵐ x ∂μ,∃ᶠ n:ℕ in atTop,((4:ℝ≥0∞)^(d+1))⁻¹*μ (closedBall x (fourRadius n))  ≤  μ (closedBall x (fourRadius (n+1))) :=by
  filter_upwards [measure_ratio_eventual_finite μ] with x hx
  obtain ⟨C,hC,hRatio⟩:=hx
  by_contra h
  have hFail:∀ᶠ n:ℕ in atTop,μ (closedBall x (fourRadius (n+1)))  ≤  ((4:ℝ≥0∞)^(d+1))⁻¹*μ (closedBall x (fourRadius n)):=by
    have H:∀ᶠ n:ℕ in atTop,¬(((4:ℝ≥0∞)^(d+1))⁻¹*μ (closedBall x (fourRadius n))  ≤  μ (closedBall x (fourRadius (n+1)))):=not_frequently.mp h
    exact H.mono fun _ hn=>(lt_of_not_ge hn).le
  obtain ⟨N,hN⟩:=eventually_atTop.mp (hRatio.and hFail)
  let q:ℝ≥0∞:=((4:ℝ≥0∞)^(d+1))⁻¹
  let M:ℝ≥0∞:=μ (closedBall x (fourRadius N))
  have hMt:M≠⊤:=measure_ne_top _ _
  have hdec(m:ℕ):μ (closedBall x (fourRadius (N+m)))  ≤  q^m*M:=by
    induction m with
    | zero=>simp [M]
    | succ m ih=>
      have H:μ (closedBall x (fourRadius ((N+m)+1)))  ≤  q*μ (closedBall x (fourRadius (N+m))):=(hN _ (by omega)).2
      calc
        _ ≤ q*μ (closedBall x (fourRadius (N+m))):=H
        _ ≤ q*(q^m*M):=mul_le_mul_right ih _
        _=q^(m+1)*M:=by rw [pow_succ',mul_assoc]
  let V:=volume (closedBall x (fourRadius N))
  have hV0:V≠0:=(measure_closedBall_pos volume x (fourRadius_pos _)).ne'
  have hVeq(m:ℕ):volume (closedBall x (fourRadius (N+m)))=ENNReal.ofReal ((fourRadius m)^d)*V:=by
    unfold V
    rw [Measure.addHaar_closedBall_eq_addHaar_ball,Measure.addHaar_closedBall_eq_addHaar_ball,
      volume_ball_scale x (fourRadius_pos _),volume_ball_scale x (fourRadius_pos _),fourRadius_add,mul_pow,
      ENNReal.ofReal_mul (pow_nonneg (fourRadius_pos _).le _)]
    rw [mul_assoc,mul_left_comm (ENNReal.ofReal (fourRadius N^d))]
  have hVbound(m:ℕ):V  ≤  C*(ENNReal.ofReal ((4:ℝ)⁻¹))^m*M:=by
    let A:=ENNReal.ofReal ((fourRadius m)^d)
    have hA0:A≠0:=ENNReal.ofReal_ne_zero_iff.mpr (pow_pos (fourRadius_pos _) _)
    have hAt:A≠⊤:=ENNReal.ofReal_ne_top
    have H: A*V  ≤  C*(q^m*M):=by rw [←hVeq m];exact ((hN (N+m) (by omega)).1).trans (mul_le_mul_right (hdec m) _)
    have Hq:q^m=A*(ENNReal.ofReal ((4:ℝ)⁻¹))^m:=by
      unfold q A fourRadius
      rw [pow_succ,ENNReal.mul_inv (Or.inr (by norm_num:(4:ℝ≥0∞)≠⊤)) (Or.inr (by norm_num:(4:ℝ≥0∞)≠0)), mul_pow]
      simp only [ENNReal.ofReal_inv_of_pos (by norm_num:0<(4:ℝ)),ENNReal.ofReal_ofNat,ENNReal.ofReal_pow (by positivity:0 ≤ (4:ℝ)⁻¹),inv_pow,←pow_mul]
      rw [ENNReal.ofReal_inv_of_pos (pow_pos (by norm_num:(0:ℝ)<4) _),ENNReal.ofReal_pow (by norm_num:(0:ℝ) ≤ 4),ENNReal.ofReal_ofNat,←ENNReal.inv_pow,←pow_mul,Nat.mul_comm d m]
    rw [Hq,show C*(A*(ENNReal.ofReal ((4:ℝ)⁻¹))^m*M)=A*(C*(ENNReal.ofReal ((4:ℝ)⁻¹))^m*M) by ac_rfl] at H
    by_contra! hh
    exact not_lt_of_ge H (ENNReal.mul_lt_mul_right hA0 hAt hh)
  have Hlim:Tendsto (fun m=>C*(ENNReal.ofReal ((4:ℝ)⁻¹))^m*M) atTop (𝓝 0):=by
    have H:Tendsto (fun m=>ENNReal.ofReal ((4:ℝ)⁻¹)^m) atTop (𝓝 0):=by
      have H0:Tendsto (fun m=>ENNReal.ofReal (fourRadius m)) atTop (𝓝 0):=by
        simpa only [Function.comp_def,ENNReal.ofReal_zero] using (ENNReal.continuous_ofReal.continuousAt.tendsto.comp fourRadius_tends)
      convert H0 using 1
      funext m
      rw [fourRadius,ENNReal.ofReal_pow (by positivity)]
    simpa [Function.comp_def] using (ENNReal.continuous_mul_const hMt).continuousAt.tendsto.comp
      ((ENNReal.continuous_const_mul hC).continuousAt.tendsto.comp H)
  exact hV0 (le_antisymm (ge_of_tendsto' Hlim hVbound) (zero_le))

end
end R136

end

/-! ## R136.BVRescaleLocalMass -/

@[expose] public section
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical Convolution
noncomputable section
set_option maxHeartbeats 2100000

def normalizationScale {d:ℕ} {u:BVSpace d→ℝ} (G:PolarGradient univ u) (c:BVSpace d) (r:ℝ):ℝ:=
  r*((G.mass (closedBall c r)).toReal)/(r^d)

lemma normalizationScale_pos {d:ℕ} {u:BVSpace d→ℝ} (G:PolarGradient univ u) (c:BVSpace d)
    {r:ℝ} (hr:0< r) (hm:0< G.mass (closedBall c r)):
    0< normalizationScale G c r :=by
  letI:IsFiniteMeasure G.mass:=⟨G.finite⟩
  have ht:0<(G.mass (closedBall c r)).toReal:=ENNReal.toReal_pos hm.ne' (measure_ne_top _ _)
  unfold normalizationScale
  positivity

lemma normalizationScale_coeff {d:ℕ} {u:BVSpace d→ℝ} (G:PolarGradient univ u) (c:BVSpace d)
    {r:ℝ} (hr:0< r) (hm:0< G.mass (closedBall c r)):
    r/(r^d*normalizationScale G c r)=((G.mass (closedBall c r)).toReal)⁻¹:=by
  letI:IsFiniteMeasure G.mass:=⟨G.finite⟩
  have ht:0<(G.mass (closedBall c r)).toReal:=ENNReal.toReal_pos hm.ne' (measure_ne_top _ _)
  unfold normalizationScale
  field_simp [hr.ne',ht.ne']

def normalizedPolar {d:ℕ} {u:BVSpace d→ℝ} (hu:LocallyIntegrable u volume)
    (G:PolarGradient univ u) (c:BVSpace d) {r:ℝ} (hr:0< r) (hm:0< G.mass (closedBall c r)):
    PolarGradient univ (rescaleDatum u c r (normalizationScale G c r) 0 hr.ne'):=
  rescalePolarGradient hu G c hr (normalizationScale_pos G c hr hm) 0

lemma normalizedPolar_mass {d:ℕ} {u:BVSpace d→ℝ} (hu:LocallyIntegrable u volume)
    (G:PolarGradient univ u) (c:BVSpace d) {r:ℝ} (hr:0< r) (hm:0< G.mass (closedBall c r))
    {S:Set (BVSpace d)} (hS:MeasurableSet S):
    (normalizedPolar hu G c hr hm).mass S=G.mass ((rescaleHomeo c r hr.ne') '' S)/G.mass (closedBall c r):=by
  letI:IsFiniteMeasure G.mass:=⟨G.finite⟩
  unfold normalizedPolar
  rw [rescalePolarGradient_mass hu G c hr (normalizationScale_pos G c hr hm) 0 hS,normalizationScale_coeff G c hr hm,
    ENNReal.ofReal_inv_of_pos (ENNReal.toReal_pos hm.ne' (measure_ne_top _ _)),ENNReal.ofReal_toReal (measure_ne_top _ _),ENNReal.div_eq_inv_mul]

lemma normalizedPolar_ball_mass_up {d:ℕ} {u:BVSpace d→ℝ} (hu:LocallyIntegrable u volume)
    (G:PolarGradient univ u) (c:BVSpace d) {r:ℝ} (hr:0< r) (hm:0< G.mass (closedBall c r)):
    (normalizedPolar hu G c hr hm).mass (ball 0 1)  ≤  1:=by
  letI:IsFiniteMeasure G.mass:=⟨G.finite⟩
  rw [normalizedPolar_mass hu G c hr hm measurableSet_ball,rescaleHomeo_ball_image c 0 hr 1,rescaleHomeo_apply,smul_zero,add_zero,mul_one]
  apply (ENNReal.div_le_iff_le_mul (Or.inr ENNReal.one_ne_top) (Or.inl (measure_ne_top _ _))).mpr
  rw [one_mul]
  exact measure_mono ball_subset_closedBall

lemma normalizedPolar_ball_mass_low {d:ℕ} {u:BVSpace d→ℝ} (hu:LocallyIntegrable u volume)
    (G:PolarGradient univ u) (c:BVSpace d) {r:ℝ} (hr:0< r) (hm:0< G.mass (closedBall c r))
    {q:ℝ≥0∞} (hDouble:q*G.mass (closedBall c r)  ≤  G.mass (closedBall c (r/4))):
    q  ≤  (normalizedPolar hu G c hr hm).mass (ball 0 (1/2)):=by
  letI:IsFiniteMeasure G.mass:=⟨G.finite⟩
  rw [normalizedPolar_mass hu G c hr hm measurableSet_ball,rescaleHomeo_ball_image c 0 hr (1/2),rescaleHomeo_apply,smul_zero,add_zero]
  have H:=hDouble.trans (measure_mono (closedBall_subset_ball (by linarith: r/4< r*(1/2))))
  exact (ENNReal.le_div_iff_mul_le (Or.inl hm.ne') (Or.inl (measure_ne_top _ _))).mpr H

lemma normalizedPolar_bad_mass {d:ℕ} {u:BVSpace d→ℝ} (hu:LocallyIntegrable u volume)
    (G:PolarGradient univ u) (c:BVSpace d) {r:ℝ} (hr:0< r) (hm:0< G.mass (closedBall c r))
    {E:Set (BVSpace d)} (hE:MeasurableSet E):
    (normalizedPolar hu G c hr hm).mass (ball 0 1\(rescaleHomeo c r hr.ne') ⁻¹' E)  ≤ 
      G.mass (Eᶜ∩closedBall c r)/G.mass (closedBall c r):=by
  let T:=rescaleHomeo c r hr.ne'
  rw [normalizedPolar_mass hu G c hr hm (measurableSet_ball.diff (hE.preimage T.continuous.measurable))]
  apply ENNReal.div_le_div_right
  apply measure_mono
  rintro _ ⟨y,hy,rfl⟩
  refine ⟨hy.2,?_⟩
  have H:T y∈T '' ball 0 1:=⟨y,hy.1,rfl⟩
  rw [rescaleHomeo_ball_image c 0 hr 1,rescaleHomeo_apply,smul_zero,add_zero,mul_one] at H
  exact ball_subset_closedBall H

lemma normalizedPolar_error {d:ℕ} {u:BVSpace d→ℝ} (hu:LocallyIntegrable u volume)
    (G:PolarGradient univ u) (c e:BVSpace d) {r:ℝ} (hr:0< r) (hm:0< G.mass (closedBall c r)):
    ENNReal.ofReal (∫ x in ball 0 1,‖(normalizedPolar hu G c hr hm).polar x-e‖ ∂(normalizedPolar hu G c hr hm).mass)  ≤ 
      (∫⁻ x in closedBall c r,ENNReal.ofReal ‖G.polar x-e‖ ∂G.mass)/G.mass (closedBall c r):=by
  letI:IsFiniteMeasure G.mass:=⟨G.finite⟩
  let H:=normalizedPolar hu G c hr hm
  let T:=rescaleHomeo c r hr.ne'
  let M:=G.mass (closedBall c r)
  let f:=fun x:BVSpace d=>ENNReal.ofReal ‖G.polar x-e‖
  have hi:Integrable (fun x=>‖H.polar x-e‖) (H.mass.restrict (ball 0 1)):=polar_error_integrable H e _
  change ENNReal.ofReal (∫ x in ball 0 1,‖H.polar x-e‖ ∂H.mass)  ≤  _
  rw [ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun _=>norm_nonneg _),←lintegral_indicator measurableSet_ball]
  change (∫⁻ x,(ball (0:BVSpace d) 1).indicator (fun x=>f (T x)) x ∂(ENNReal.ofReal (r/(r^d*normalizationScale G c r)) • Measure.map T.symm G.mass))  ≤  _
  rw [normalizationScale_coeff G c hr hm,ENNReal.ofReal_inv_of_pos (ENNReal.toReal_pos hm.ne' (measure_ne_top _ _)),ENNReal.ofReal_toReal (measure_ne_top _ _),lintegral_smul_measure,smul_eq_mul]
  have hmap:(∫⁻ x,(ball (0:BVSpace d) 1).indicator (fun x=>f (T x)) x ∂Measure.map T.symm G.mass)=
      ∫⁻ y,(ball (0:BVSpace d) 1).indicator (fun x=>f (T x)) (T.symm y) ∂G.mass:=
    lintegral_map_equiv _ T.symm.toMeasurableEquiv
  rw [hmap,ENNReal.div_eq_inv_mul]
  apply mul_le_mul_right
  rw [←lintegral_indicator measurableSet_closedBall]
  apply lintegral_mono
  intro y
  change (ball (0:BVSpace d) 1).indicator (fun x=>f (T x)) (T.symm y) ≤ (closedBall c r).indicator f y
  by_cases hy:T.symm y∈ball (0:BVSpace d) 1
  · have H':y∈ball c r:=by
      have H'':y∈T '' ball 0 1:=⟨T.symm y,hy,T.apply_symm_apply y⟩
      rw [rescaleHomeo_ball_image c 0 hr 1,rescaleHomeo_apply,smul_zero,add_zero,mul_one] at H''
      exact H''
    rw [indicator_of_mem hy,indicator_of_mem (ball_subset_closedBall H'),T.apply_symm_apply]
  · rw [indicator_of_notMem hy]
    exact zero_le

end
end R136

end

/-! ## R136.ActualGoodBlowupSelection -/

@[expose] public section
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical Convolution
noncomputable section
set_option maxHeartbeats 1900000

lemma measure_restrict_neBot {d:ℕ} (μ:Measure (BVSpace d)) {E:Set (BVSpace d)} (hE:0<μ E):
    NeBot (ae (μ.restrict E)):=by
  rw [ae_neBot]
  intro h
  have H:=congrArg (fun μ:Measure (BVSpace d)=>μ univ) h
  simp only [Measure.restrict_apply_univ,Measure.coe_zero,Pi.zero_apply] at H
  exact hE.ne' H

/-- Select an actual polar-typical point, with a dyadic radius below any
prescribed starting scale, and quantitative normalized error budgets. -/
theorem actual_good_blowup_selection {d:ℕ} [Nonempty (Fin d)] {u:BVSpace d→ℝ}
    (G:PolarGradient univ u) {E:Set (BVSpace d)} (hE:MeasurableSet E) (hpos:0< G.mass E)
    {η:ℝ} (hη:0<η) (k₀:ℕ):
    ∃ (x:BVSpace d) (n:ℕ), x∈E ∧ k₀ ≤ n ∧ ‖G.polar x‖=1 ∧
      0< G.mass (closedBall x (fourRadius n)) ∧
      ((4:ℝ≥0∞)^(d+1))⁻¹*G.mass (closedBall x (fourRadius n)) ≤ G.mass (closedBall x (fourRadius (n+1))) ∧
      G.mass (Eᶜ∩closedBall x (fourRadius n))/G.mass (closedBall x (fourRadius n))< ENNReal.ofReal η ∧
      (∫⁻ y in closedBall x (fourRadius n),ENNReal.ofReal ‖G.polar y-G.polar x‖ ∂G.mass)/
        G.mass (closedBall x (fourRadius n))< ENNReal.ofReal η :=by
  let μ:=G.mass
  letI:IsFiniteMeasure μ:=⟨G.finite⟩
  letI:NeBot (ae (μ.restrict E)):=measure_restrict_neBot μ hpos
  have hP:=VitaliFamily.ae_tendsto_lintegral_enorm_sub_div_of_integrable (Besicovitch.vitaliFamily μ) (polarGradient_integrable G)
  have hPclosed:∀ᵐ x ∂μ,Tendsto (fun r=>
      (∫⁻ y in closedBall x r,ENNReal.ofReal ‖G.polar y-G.polar x‖ ∂μ)/μ (closedBall x r)) (𝓝[>] (0:ℝ)) (𝓝 0):=by
    filter_upwards [hP] with x hx
    simpa only [ofReal_norm,Function.comp_def] using hx.comp (Besicovitch.tendsto_filterAt μ x)
  have hAll:∀ᵐ x ∂μ.restrict E,x∈E ∧ ‖G.polar x‖=1 ∧
      (∃ C:ℝ≥0∞,C≠⊤ ∧ ∀ᶠ n:ℕ in atTop,volume (closedBall x (fourRadius n)) ≤ C*μ (closedBall x (fourRadius n))) ∧
      (∃ᶠ n:ℕ in atTop,((4:ℝ≥0∞)^(d+1))⁻¹*μ (closedBall x (fourRadius n)) ≤ μ (closedBall x (fourRadius (n+1)))) ∧
      Tendsto (fun r=>μ (Eᶜ∩closedBall x r)/μ (closedBall x r)) (𝓝[>] 0) (𝓝 (Eᶜ.indicator 1 x)) ∧
      Tendsto (fun r=>(∫⁻ y in closedBall x r,ENNReal.ofReal ‖G.polar y-G.polar x‖ ∂μ)/μ (closedBall x r)) (𝓝[>] 0) (𝓝 0) :=by
    filter_upwards [ae_restrict_mem (μ:=μ) hE,ae_restrict_of_ae G.polar_unit,
      ae_restrict_of_ae (measure_ratio_eventual_finite μ),ae_restrict_of_ae (measure_frequent_four_doubling μ),
      ae_restrict_of_ae (Besicovitch.ae_tendsto_measure_inter_div_of_measurableSet μ hE.compl),ae_restrict_of_ae hPclosed] with x h1 h2 h3 h4 h5 h6
    exact ⟨h1,h2,h3,h4,h5,h6⟩
  obtain ⟨x,hxE,hxunit,hxratio,hxdouble,hxEratio,hxpolar⟩:=hAll.exists
  have hxEratio':Tendsto (fun r=>μ (Eᶜ∩closedBall x r)/μ (closedBall x r)) (𝓝[>] 0) (𝓝 0):=by
    simpa [indicator_of_notMem (show x∉Eᶜ from fun h=>h hxE)] using hxEratio
  have hη':(0:ℝ≥0∞)< ENNReal.ofReal η:=ENNReal.ofReal_pos.mpr hη
  have hEsmall:∀ᶠ n:ℕ in atTop,μ (Eᶜ∩closedBall x (fourRadius n))/μ (closedBall x (fourRadius n))< ENNReal.ofReal η:=
    (hxEratio'.comp fourRadius_tends_pos).eventually (Iio_mem_nhds hη')
  have hPsmall:∀ᶠ n:ℕ in atTop,(∫⁻ y in closedBall x (fourRadius n),ENNReal.ofReal ‖G.polar y-G.polar x‖ ∂μ)/μ (closedBall x (fourRadius n))< ENNReal.ofReal η:=
    (hxpolar.comp fourRadius_tends_pos).eventually (Iio_mem_nhds hη')
  obtain ⟨C,hC,hCx⟩:=hxratio
  have hposN:∀ᶠ n:ℕ in atTop,0<μ (closedBall x (fourRadius n)):=by
    filter_upwards [hCx] with n hn
    by_contra! hn'
    have H:μ (closedBall x (fourRadius n))=0:=le_antisymm hn' (zero_le)
    rw [H,mul_zero] at hn
    exact not_le_of_gt (measure_closedBall_pos volume x (fourRadius_pos n)) hn
  have H:∀ᶠ n:ℕ in atTop,k₀ ≤ n ∧ 0<μ (closedBall x (fourRadius n)) ∧
      μ (Eᶜ∩closedBall x (fourRadius n))/μ (closedBall x (fourRadius n))< ENNReal.ofReal η ∧
      (∫⁻ y in closedBall x (fourRadius n),ENNReal.ofReal ‖G.polar y-G.polar x‖ ∂μ)/μ (closedBall x (fourRadius n))< ENNReal.ofReal η:=by
    filter_upwards [eventually_ge_atTop k₀,hposN,hEsmall,hPsmall] with n hn hn' hE' hP'
    exact ⟨hn,hn',hE',hP'⟩
  obtain ⟨n,hn,hnDouble⟩:=(hxdouble.and_eventually H).exists
  exact ⟨x,n,hxE,hnDouble.1,hxunit,hnDouble.2.1,hn,hnDouble.2.2.1,hnDouble.2.2.2⟩

end
end R136

end

/-! ## R136.ActualUniformDetachment -/

@[expose] public section
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical Convolution
noncomputable section
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 200000

/-- A positive-mass bad carrier, stated entirely with actual Lebesgue ball
averages, genuine finite distributional gradient and strong approximate
values. It is a counterexample datum, not an assumed analytic theorem. -/
structure BadCarrier (d:ℕ) (α η:ℝ) where
  u : BVSpace d→ℝ
  localIntegrable : LocallyIntegrable u volume
  gradient : PolarGradient univ u
  E : Set (BVSpace d)
  Emeas : MeasurableSet E
  Emass : 0< gradient.mass E
  L : BVSpace d→ℝ
  approx : ∀ x∈E,strongApproxValue u x (L x)
  k₀ : ℕ
  failure : ∀ y∈E,∀ k≥ k₀,∀ z:BVSpace d,dist z y ≤ α*dyadicRadius k→
    ballAvg u z (dyadicRadius k) ≤ L y+η*(dyadicRadius k/(dyadicRadius k)^d)*(gradient.mass (ball y (4*dyadicRadius k))).toReal

lemma fourRadius_mul_dyadic (n k:ℕ):fourRadius n*dyadicRadius k=dyadicRadius (2*n+k):=by
  rw [fourRadius_dyadic];exact (pow_add _ _ _).symm

lemma normalized_error_coefficient (d:ℕ) (η r s m:ℝ) (hr:0< r) (hs:0< s) (hm:0< m):
    η*(r*s/(r*s)^d)*m/(r*m/r^d)=η*(s/s^d):=by
  rw [mul_pow]
  field_simp [hr.ne',hs.ne',hm.ne',pow_ne_zero d hr.ne',pow_ne_zero d hs.ne'] <;> ring

/-- Pure actual uniform detachment: for fixed d and positive aperture, no
positive-mass measurable set of genuine strong approximate values can obey
all sufficiently small dyadic failure inequalities with arbitrarily small
coefficient. This is the mathematical blow-up content of Theorem 1.1,
independent of any external BV structure theorem. -/
theorem actual_uniform_strongApprox_detachment {d:ℕ} [Nonempty (Fin d)]
    (α:ℝ) (hα:0<α):∃ η:ℝ,0< η ∧ IsEmpty (BadCarrier d α η):=by
  by_contra! H
  let η:=fun j:ℕ=>1/((j:ℝ)+1)
  have hη(j:ℕ):0< η j:=by dsimp [η];positivity
  have hηT:Tendsto η atTop (𝓝 0):=tendsto_one_div_add_atTop_nhds_zero_nat
  have H'(j:ℕ):Nonempty (BadCarrier d α (η j)):=H (η j) (hη j)
  let P:=fun j=>(H' j).some
  have sel(j:ℕ):∃ (x:BVSpace d) (n:ℕ), x∈(P j).E ∧ (P j).k₀ ≤ n ∧ ‖(P j).gradient.polar x‖=1 ∧
      0<(P j).gradient.mass (closedBall x (fourRadius n)) ∧
      ((4:ℝ≥0∞)^(d+1))⁻¹*(P j).gradient.mass (closedBall x (fourRadius n)) ≤ (P j).gradient.mass (closedBall x (fourRadius (n+1))) ∧
      (P j).gradient.mass ((P j).Eᶜ∩closedBall x (fourRadius n))/(P j).gradient.mass (closedBall x (fourRadius n))< ENNReal.ofReal (η j) ∧
      (∫⁻ y in closedBall x (fourRadius n),ENNReal.ofReal ‖(P j).gradient.polar y-(P j).gradient.polar x‖ ∂(P j).gradient.mass)/
        (P j).gradient.mass (closedBall x (fourRadius n))< ENNReal.ofReal (η j):=
    actual_good_blowup_selection (P j).gradient (P j).Emeas (P j).Emass (hη j) (P j).k₀
  choose x n hx hn he hm hDouble hBad hPolar using sel
  let r:=fun j=>fourRadius (n j)
  have hr(j:ℕ):0< r j:=fourRadius_pos _
  let M:=fun j=>(P j).gradient.mass (closedBall (x j) (r j))
  have hM0(j:ℕ):M j≠0:=(hm j).ne'
  have hMt(j:ℕ):M j≠⊤:=by letI:IsFiniteMeasure (P j).gradient.mass:=⟨(P j).gradient.finite⟩;exact measure_ne_top _ _
  have hMpos(j:ℕ):0<(M j).toReal:=ENNReal.toReal_pos (hM0 j) (hMt j)
  let a:=fun j=>normalizationScale (P j).gradient (x j) (r j)
  have ha(j:ℕ):0< a j:=normalizationScale_pos (P j).gradient (x j) (hr j) (hm j)
  let T:=fun j=>rescaleHomeo (x j) (r j) (hr j).ne'
  let v:=fun j=>rescaleDatum (P j).u (x j) (r j) (a j) 0 (hr j).ne'
  let G:∀ j,PolarGradient univ (v j):=fun j=>normalizedPolar (P j).localIntegrable (P j).gradient (x j) (hr j) (hm j)
  let A:=fun j=>T j ⁻¹' (P j).E
  let L:=fun j y=>(P j).L (T j y)/(a j)
  let es:=fun j=>(P j).gradient.polar (x j)
  let q:ℝ≥0∞:=((4:ℝ≥0∞)^(d+1))⁻¹
  let c:=q.toReal
  have hq0:q≠0:=by unfold q;apply ENNReal.inv_ne_zero.mpr;norm_num
  have hqt:q≠⊤:=by unfold q;apply ENNReal.inv_ne_top.mpr;norm_num
  have hc:0< c:=ENNReal.toReal_pos hq0 hqt
  have hmassUp(j:ℕ):(G j).mass (ball 0 1) ≤ 1:=normalizedPolar_ball_mass_up (P j).localIntegrable (P j).gradient (x j) (hr j) (hm j)
  have hmassLow(j:ℕ):c ≤ ((G j).mass (ball 0 (1/2))).toReal:=by
    letI:IsFiniteMeasure (G j).mass:=⟨(G j).finite⟩
    have HD:q*M j ≤ (P j).gradient.mass (closedBall (x j) (r j/4)):=by simpa only [r,fourRadius_succ] using hDouble j
    exact ENNReal.toReal_mono (measure_ne_top _ _) (normalizedPolar_ball_mass_low (P j).localIntegrable (P j).gradient (x j) (hr j) (hm j) HD)
  have hBadT:Tendsto (fun j=>(G j).mass (ball 0 1\A j)) atTop (𝓝 0):=by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (g:=fun _=>0) (h:=fun j=>ENNReal.ofReal (η j)) _ (fun _=>zero_le) _
    · simpa [Function.comp_def] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp hηT
    · intro j
      exact (normalizedPolar_bad_mass (P j).localIntegrable (P j).gradient (x j) (hr j) (hm j) (P j).Emeas).trans (hBad j).le
  have hPolarT:Tendsto (fun j=>∫ y in ball 0 1,‖(G j).polar y-es j‖ ∂(G j).mass) atTop (𝓝 0):=by
    apply squeeze_zero (fun _=>integral_nonneg (fun _=>norm_nonneg _)) _ hηT
    intro j
    apply le_of_lt
    apply (ENNReal.ofReal_lt_ofReal_iff (hη j)).mp
    exact (normalizedPolar_error (P j).localIntegrable (P j).gradient (x j) (es j) (hr j) (hm j)).trans_lt (hPolar j)
  apply no_normalized_bad_sequence v G (fun j=>rescaleDatum_locallyIntegrable (P j).localIntegrable (x j) (hr j) (a j) 0) es he hα hc hmassUp hmassLow hPolarT
    A (fun j=>(P j).Emeas.preimage (T j).continuous.measurable) L
    (fun j y hy=>strongApproxValue_rescale (x j) y (hr j) (ha j) ((P j).approx (T j y) hy)) hBadT
    (fun j k=>η j*(dyadicRadius k/(dyadicRadius k)^d)) (fun k=>by simpa only [zero_mul] using hηT.mul_const (dyadicRadius k/(dyadicRadius k)^d))
  intro j y hy k z hz hyB
  let s:=dyadicRadius k
  have hs:0< s:=dyadicRadius_pos _
  have hsz:dist (T j z) (T j y) ≤ α*(r j*s):=by
    rw [rescaleHomeo_dist _ z y (hr j)]
    have H:=mul_le_mul_of_nonneg_left hz (hr j).le
    nlinarith
  have Hfail:ballAvg (P j).u (T j z) (r j*s) ≤ (P j).L (T j y)+η j*(r j*s/(r j*s)^d)*((P j).gradient.mass (ball (T j y) (4*(r j*s)))).toReal:=by
    have hindex:(P j).k₀ ≤ 2*n j+k:=by have H:=hn j;omega
    have HH:dyadicRadius (2*n j+k)=r j*s:=(fourRadius_mul_dyadic (n j) k).symm
    have H:=(P j).failure (T j y) hy (2*n j+k) hindex (T j z) (by rwa [HH])
    rwa [HH] at H
  have hMass:((P j).gradient.mass (ball (T j y) (4*(r j*s)))).toReal ≤ (M j).toReal:=by
    apply ENNReal.toReal_mono (hMt j)
    apply measure_mono
    have H:ball (T j y) (4*(r j*s))⊆ball (x j) (r j):=by
      rw [show 4*(r j*s)=r j*(4*s) by ring,←rescaleHomeo_ball_image (x j) y (hr j) (4*s)]
      have HS:Set.MapsTo (T j) (ball y (4*s)) (ball (x j) (r j)):=by
        intro w hw
        have H':T j w∈T j '' ball (0:BVSpace d) 1:=⟨w,hyB hw,rfl⟩
        rw [rescaleHomeo_ball_image (x j) 0 (hr j) 1,rescaleHomeo_apply,smul_zero,add_zero,mul_one] at H'
        exact H'
      exact HS.image_subset
    exact H.trans ball_subset_closedBall
  have hCoeff:η j*(r j*s/(r j*s)^d)*((P j).gradient.mass (ball (T j y) (4*(r j*s)))).toReal/a j ≤ η j*(s/s^d):=by
    have H:=mul_le_mul_of_nonneg_left hMass (mul_nonneg (hη j).le (div_nonneg (mul_nonneg (hr j).le hs.le) (pow_nonneg (mul_nonneg (hr j).le hs.le) d)))
    apply (div_le_div_of_nonneg_right H (ha j).le).trans
    have E:η j*(r j*s/(r j*s)^d)*(M j).toReal/a j=η j*(s/s^d):=
      normalized_error_coefficient d (η j) (r j) s (M j).toReal (hr j) hs (hMpos j)
    exact le_of_eq E
  change ballAvg (v j) z s ≤ L j y+η j*(s/s^d)
  rw [rescaleDatum_ballAvg (P j).localIntegrable (x j) z (hr j) (ha j) hs]
  have H:=div_le_div_of_nonneg_right Hfail (ha j).le
  rw [add_div] at H
  exact H.trans (add_le_add_right hCoeff _)

end
end R136

end

/-! ## R136.ActualApertureContinuity -/

@[expose] public section
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical Convolution
noncomputable section
set_option maxHeartbeats 1900000

lemma sphere_volume_null {d:ℕ} [Nonempty (Fin d)] (x:BVSpace d) (s:ℝ):volume (sphere x s)=0:=by
  rw [←closedBall_diff_ball,measure_diff ball_subset_closedBall measurableSet_ball.nullMeasurableSet measure_ball_lt_top.ne,
    Measure.addHaar_closedBall_eq_addHaar_ball,tsub_self]

lemma ballAvg_continuous {d:ℕ} [Nonempty (Fin d)] {u:BVSpace d→ℝ} (hu:Integrable u volume)
    {s:ℝ} (hs:0< s):Continuous (fun x=>ballAvg u x s) :=by
  have H:Continuous (fun x:BVSpace d=>∫ y in ball x s,u y):=by
    rw [continuous_iff_continuousAt]
    intro x
    simp_rw [←integral_indicator measurableSet_ball]
    apply tendsto_integral_filter_of_dominated_convergence (fun y=>‖u y‖)
    · exact Eventually.of_forall fun z=>hu.aestronglyMeasurable.indicator measurableSet_ball
    · exact Eventually.of_forall fun z=>Eventually.of_forall fun y=>by
        by_cases hy:y∈ball z s <;> simp [hy,norm_nonneg]
    · exact hu.norm
    · have ha:∀ᵐ y ∂volume,y∉sphere x s:=by rw [ae_iff];simpa only [not_not,setOf_mem_eq] using sphere_volume_null x s
      filter_upwards [ha] with y hy
      have hy':dist y x≠s:=hy
      have heq:(fun z:BVSpace d=>(ball z s).indicator u y)=ᶠ[𝓝 x]fun _=>(ball x s).indicator u y:=by
        by_cases h:dist y x< s
        · filter_upwards [(continuous_const.dist continuous_id).continuousAt.eventually_lt continuousAt_const h] with z hz
          rw [indicator_of_mem (show y∈ball z s from hz),indicator_of_mem (show y∈ball x s from h)]
        · have h':s< dist y x:=lt_of_le_of_ne (le_of_not_gt h) hy'.symm
          filter_upwards [continuousAt_const.eventually_lt (continuous_const.dist continuous_id).continuousAt h'] with z hz
          rw [indicator_of_notMem (show y∉ball z s from fun H=>(not_lt_of_ge hz.le) H),indicator_of_notMem (show y∉ball x s from h)]
      exact tendsto_const_nhds.congr' heq.symm
  unfold ballAvg
  have heq(x:BVSpace d):volume (ball x s)=volume (ball (0:BVSpace d) s):=by rw [volume_ball_scale x hs,volume_ball_scale (0:BVSpace d) hs]
  simp_rw [heq]
  exact H.div_const _

lemma apertureAvg_eq_offset_image {d:ℕ} (α s:ℝ) (u:BVSpace d→ℝ) (x:BVSpace d):
    apertureAvg α u s x=sSup ((fun v:BVSpace d=>ballAvg u (x+v) s) '' closedBall 0 (α*s)) :=by
  unfold apertureAvg
  congr 1
  ext w
  constructor
  · rintro ⟨z,hz,rfl⟩
    refine ⟨z-x,?_,?_⟩
    · simpa [mem_closedBall,dist_zero_right] using hz
    · change ballAvg u (x+(z-x)) s=ballAvg u z s
      rw [show x+(z-x)=z by abel]
  · rintro ⟨v,hv,rfl⟩
    refine ⟨x+v,?_,rfl⟩
    rw [show x+v-x=v by abel]
    simpa [mem_closedBall,dist_zero_right] using hv

lemma apertureAvg_continuous {d:ℕ} [Nonempty (Fin d)] {u:BVSpace d→ℝ} (hu:Integrable u volume)
    (α:ℝ) {s:ℝ} (hs:0< s):Continuous (apertureAvg α u s) :=by
  rw [show apertureAvg α u s=(fun x=>sSup ((fun v:BVSpace d=>ballAvg u (x+v) s) '' closedBall 0 (α*s))) from funext (apertureAvg_eq_offset_image α s u)]
  apply (isCompact_closedBall (0:BVSpace d) (α*s)).continuous_sSup
  exact (ballAvg_continuous hu hs).comp (continuous_fst.add continuous_snd)

lemma apertureAvg_le_of_all {d:ℕ} {u:BVSpace d→ℝ} (α:ℝ) {s:ℝ} (hs:0< s) (hα:0 ≤ α)
    (x:BVSpace d) {b:ℝ} (h:∀ z,dist z x ≤ α*s→ballAvg u z s ≤ b):apertureAvg α u s x ≤ b:=by
  unfold apertureAvg
  apply csSup_le
  · exact ⟨ballAvg u x s,x,by simpa using mul_nonneg hα hs.le,rfl⟩
  · rintro _ ⟨z,hz,rfl⟩
    exact h z (by rwa [dist_eq_norm])

lemma ballAvg_le_apertureAvg {d:ℕ} [Nonempty (Fin d)] {u:BVSpace d→ℝ} (hu:Integrable u volume)
    (α:ℝ) {s:ℝ} (hs:0< s) (x z:BVSpace d) (hz:dist z x ≤ α*s):
    ballAvg u z s ≤ apertureAvg α u s x:=by
  rw [apertureAvg_eq_offset_image]
  apply le_csSup ((isCompact_closedBall (0:BVSpace d) (α*s)).bddAbove_image (((ballAvg_continuous hu hs).comp (continuous_const.add continuous_id)).continuousOn))
  refine ⟨z-x,?_,?_⟩
  · simpa [mem_closedBall,dist_zero_right,←dist_eq_norm] using hz
  · change ballAvg u (x+(z-x)) s=ballAvg u z s
    rw [show x+(z-x)=z by abel]

end
end R136

end

/-! ## R136.BVBallRadiusContinuity -/

@[expose] public section
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical Convolution
noncomputable section
set_option maxHeartbeats 1400000

/-- Real averages of locally integrable functions are continuous in strictly
positive radii. All domination is local on a fixed ball containing the
nearby varying balls. -/
theorem realBallMean_radius_continuousOn {d:ℕ} [Nonempty (Fin d)] {u:BVSpace d→ℝ}
    (hu:LocallyIntegrable u volume) (c:BVSpace d):ContinuousOn (realBallMean u c) (Ioi 0):=by
  intro r hr
  have hr':0< r:=hr
  have H:ContinuousAt (fun s:ℝ=>∫ x in ball c s,u x) r:=by
    rw [ContinuousAt]
    simp_rw [←integral_indicator measurableSet_ball]
    apply tendsto_integral_filter_of_dominated_convergence
      (fun x=>‖(closedBall c (r+1)).indicator u x‖)
    · exact Eventually.of_forall fun s=>hu.aestronglyMeasurable.indicator measurableSet_ball
    · filter_upwards [Iio_mem_nhds (lt_add_one r)] with s hs
      apply Eventually.of_forall
      intro x
      by_cases h:x∈ball c s
      · have h':x∈closedBall c (r+1):=le_of_lt ((show dist x c< s from h).trans hs)
        rw [indicator_of_mem h,indicator_of_mem h']
      · rw [indicator_of_notMem h,norm_zero]
        exact norm_nonneg _
    · exact ((hu.integrableOn_isCompact (isCompact_closedBall c (r+1))).integrable_indicator measurableSet_closedBall).norm
    · have ha:∀ᵐ x ∂volume,x∉sphere c r:=by rw [ae_iff];simpa only [not_not,setOf_mem_eq] using sphere_volume_null c r
      filter_upwards [ha] with x hx
      have hx':dist x c≠r:=hx
      by_cases h:dist x c< r
      · apply tendsto_const_nhds.congr'
        filter_upwards [Ioi_mem_nhds h] with s hs
        rw [indicator_of_mem (show x∈ball c s from hs),indicator_of_mem (show x∈ball c r from h)]
      · have h':r< dist x c:=lt_of_le_of_ne (le_of_not_gt h) hx'.symm
        apply tendsto_const_nhds.congr'
        filter_upwards [Iio_mem_nhds h'] with s hs
        rw [indicator_of_notMem (show x∉ball c s from fun hh=>not_lt_of_ge hs.le (show dist x c< s from hh)),
          indicator_of_notMem (show x∉ball c r from h)]
  have HC:ContinuousAt ENNReal.toReal (volume (ball c r)):=ENNReal.continuousAt_toReal measure_ball_lt_top.ne
  have hV:ContinuousAt (fun s:ℝ=>(volume (ball c s)).toReal) r:=by
    change ContinuousAt (ENNReal.toReal ∘ (fun s:ℝ=>volume (ball c s))) r
    exact ContinuousAt.comp (f:=fun s:ℝ=>volume (ball c s)) HC (volume_ball_continuousAt c hr')
  have hn:(volume (ball c r)).toReal≠0:=ENNReal.toReal_ne_zero.mpr ⟨(measure_ball_pos volume c hr').ne',measure_ball_lt_top.ne⟩
  exact ((hV.inv₀ hn).mul H).continuousWithinAt

end
end R136

end

/-! ## R136.BVLayerRamp -/

@[expose] public section
namespace R136
open MeasureTheory Set Metric Filter Real
open scoped ENNReal NNReal Topology Classical Interval
noncomputable section
set_option maxHeartbeats 1000000

def layerTent (s:ℝ):ℝ:=max 0 (1-|s-1|)
def layerRamp (s:ℝ):ℝ:=∫ t in (0:ℝ)..s,layerTent t
lemma layerTent_continuous:Continuous layerTent:=by unfold layerTent;fun_prop
lemma layerTent_nonneg (s:ℝ):0≤ layerTent s:=le_max_left _ _
lemma layerTent_le_one (s:ℝ):layerTent s≤1:=max_le zero_le_one (by linarith [abs_nonneg (s-1)])
lemma layerTent_zero_left {s:ℝ} (h:s≤0):layerTent s=0:=by
  unfold layerTent
  rw [abs_of_nonpos (by linarith: s-1≤0),max_eq_left (by linarith)]
lemma layerTent_zero_right {s:ℝ} (h:2≤ s):layerTent s=0:=by
  unfold layerTent
  rw [abs_of_nonneg (by linarith:0≤ s-1),max_eq_left (by linarith)]
lemma layerTent_left {s:ℝ} (h0:0≤ s) (h1:s≤1):layerTent s=s:=by
  unfold layerTent
  rw [abs_of_nonpos (by linarith:s-1≤0)]
  rw [show (1:ℝ)-( -(s-1))=s by ring,max_eq_right h0]
lemma layerTent_right {s:ℝ} (h1:1≤ s) (h2:s≤2):layerTent s=2-s:=by
  unfold layerTent
  rw [abs_of_nonneg (by linarith:0≤ s-1)]
  rw [show (1:ℝ)-(s-1)=2-s by ring,max_eq_right (by linarith)]
lemma layerRamp_hasDerivAt (s:ℝ):HasDerivAt layerRamp (layerTent s) s:=
  intervalIntegral.integral_hasDerivAt_right ((layerTent_continuous.intervalIntegrable _ _))
    (layerTent_continuous.stronglyMeasurableAtFilter _ _) layerTent_continuous.continuousAt
lemma layerRamp_contDiff:ContDiff ℝ 1 layerRamp:=by
  rw [contDiff_one_iff_deriv]
  exact ⟨fun s=>(layerRamp_hasDerivAt s).differentiableAt,by
    rw [show deriv layerRamp=layerTent from funext fun s=>(layerRamp_hasDerivAt s).deriv]
    exact layerTent_continuous⟩
lemma layerRamp_mono:Monotone layerRamp:=by
  apply monotone_of_deriv_nonneg
  · exact layerRamp_contDiff.differentiable (by norm_num)
  · intro s
    rw [(layerRamp_hasDerivAt s).deriv]
    exact layerTent_nonneg s
lemma layerRamp_zero_left {s:ℝ} (h:s≤0):layerRamp s=0:=by
  unfold layerRamp
  rw [show (∫ t in (0:ℝ)..s,layerTent t)=∫ _ in (0:ℝ)..s,0 from by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_ge h] at ht
    exact layerTent_zero_left ht.2,intervalIntegral.integral_zero]
lemma layerRamp_two:layerRamp 2=1:=by
  unfold layerRamp
  rw [←intervalIntegral.integral_add_adjacent_intervals (b:=1)
    (layerTent_continuous.intervalIntegrable 0 1) (layerTent_continuous.intervalIntegrable 1 2)]
  have h1:(∫ t in (0:ℝ)..1,layerTent t)=∫ t in (0:ℝ)..1,t:=by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le (by norm_num: (0:ℝ)≤1)] at ht
    exact layerTent_left ht.1 ht.2
  have h2:(∫ t in (1:ℝ)..2,layerTent t)=∫ t in (1:ℝ)..2,2-t:=by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le (by norm_num: (1:ℝ)≤2)] at ht
    exact layerTent_right ht.1 ht.2
  have h2':(∫ t in (1:ℝ)..2,2-t)=(∫ _t in (1:ℝ)..2,(2:ℝ))-(∫ t in (1:ℝ)..2,t):=
    intervalIntegral.integral_sub (continuous_const.intervalIntegrable (1:ℝ) 2) (continuous_id.intervalIntegrable (1:ℝ) 2)
  rw [h1,h2,h2',integral_id,integral_id,intervalIntegral.integral_const,smul_eq_mul]
  norm_num
lemma layerRamp_one_right {s:ℝ} (h:2≤ s):layerRamp s=1:=by
  have H:(∫ t in (2:ℝ)..s,layerTent t)=0:=by
    rw [show (∫ t in (2:ℝ)..s,layerTent t)=∫ _ in (2:ℝ)..s,0 from by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [Set.uIcc_of_le h] at ht
      exact layerTent_zero_right ht.1,intervalIntegral.integral_zero]
  have H':layerRamp s=layerRamp 2+∫ t in (2:ℝ)..s,layerTent t:=by
    unfold layerRamp
    exact (intervalIntegral.integral_add_adjacent_intervals (layerTent_continuous.intervalIntegrable 0 2)
      (layerTent_continuous.intervalIntegrable 2 s)).symm
  rw [H',layerRamp_two,H,add_zero]
lemma layerRamp_bounds (s:ℝ):0≤ layerRamp s ∧ layerRamp s≤1:=by
  by_cases h:s≤0
  · rw [layerRamp_zero_left h];norm_num
  · by_cases h':2≤ s
    · rw [layerRamp_one_right h'];norm_num
    · exact ⟨by simpa [layerRamp_zero_left (le_rfl: (0:ℝ)≤0)] using layerRamp_mono (le_of_not_ge h),
        by simpa [layerRamp_two] using layerRamp_mono (le_of_not_ge h')⟩

end
end R136

end

/-! ## R136.BVMollificationEnergy -/

@[expose] public section
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical Convolution
noncomputable section
set_option maxHeartbeats 1400000

lemma mollification_norm_fderiv_bound {d:ℕ} {u:BVSpace d→ℝ} (hu:LocallyIntegrable u volume)
    (G:PolarGradient univ u) (n:ℕ) (x:BVSpace d):
    ENNReal.ofReal ‖fderiv ℝ (mollification u n) x‖≤ smoothKernel G n x:=by
  let φ:=shrinkingBump d n
  letI:IsFiniteMeasure G.mass:=⟨G.finite⟩
  have hI:Integrable (fun y=>φ.normed volume (x-y)) G.mass:=by
    have hC:Continuous (fun y:BVSpace d=>φ.normed volume (x-y)):=φ.continuous_normed.comp (by fun_prop)
    have hK:HasCompactSupport (fun y:BVSpace d=>φ.normed volume (x-y)):=
      (isCompact_closedBall x φ.rOut).of_isClosed_subset isClosed_closure (shifted_bump_support φ x)
    obtain ⟨B,hB⟩:=hK.exists_bound_of_continuous hC
    exact (integrable_const B).mono' hC.aestronglyMeasurable (Eventually.of_forall hB)
  have H:‖fderiv ℝ (mollification u n) x‖ ≤ ∫ y,φ.normed volume (x-y) ∂G.mass:=by
    apply ContinuousLinearMap.opNorm_le_bound _ (integral_nonneg (fun _=>φ.nonneg_normed (μ:=volume) _))
    intro v
    rw [Real.norm_eq_abs,mul_comm]
    exact mollification_directional_bound hu G n x v (subset_univ _)
  apply (ENNReal.ofReal_le_ofReal H).trans_eq
  exact ofReal_integral_eq_lintegral_ofReal hI (Eventually.of_forall (fun _=>φ.nonneg_normed (μ:=volume) _))

lemma smoothKernel_global_mass {d:ℕ} {u:BVSpace d→ℝ}
    (G:PolarGradient univ u) (n:ℕ):(∫⁻ x,smoothKernel G n x)=G.mass univ:=by
  letI:IsFiniteMeasure G.mass:=⟨G.finite⟩
  unfold smoothKernel
  rw [lintegral_lintegral_swap]
  · simp_rw [normedBump_shift_integral,lintegral_const,one_mul]
  · exact ((((shrinkingBump d n).contDiff_normed (μ:=volume) (n:=0)).continuous.measurable.comp
      (measurable_fst.sub measurable_snd)).ennreal_ofReal).aemeasurable

theorem mollification_total_energy {d:ℕ} {u:BVSpace d→ℝ} (hu:LocallyIntegrable u volume)
    (G:PolarGradient univ u) (n:ℕ):
    (∫⁻ x,ENNReal.ofReal ‖fderiv ℝ (mollification u n) x‖)≤ G.mass univ:=
  (lintegral_mono (mollification_norm_fderiv_bound hu G n)).trans_eq (smoothKernel_global_mass G n)

end
end R136

end

/-! ## R136.BVLayerEnergy -/

@[expose] public section
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical Convolution
noncomputable section
set_option maxHeartbeats 1600000

def layerScale (n:ℕ):ℝ:=1/((n:ℝ)+1)
lemma layerScale_pos (n:ℕ):0< layerScale n:=by unfold layerScale;positivity
lemma layerScale_tends: Tendsto layerScale atTop (𝓝 0):=tendsto_one_div_add_atTop_nhds_zero_nat

def layerApprox {d:ℕ} (u:BVSpace d→ℝ) (n:ℕ) (t:ℝ) (x:BVSpace d):ℝ:=
  layerRamp ((mollification u n x-t)/layerScale n)
def layerEnergyIntegrand {d:ℕ} (u:BVSpace d→ℝ) (n:ℕ) (t:ℝ) (x:BVSpace d):ℝ≥0∞:=
  ENNReal.ofReal (layerTent ((mollification u n x-t)/layerScale n)/layerScale n) *
    ENNReal.ofReal ‖fderiv ℝ (mollification u n) x‖
def layerEnergy {d:ℕ} (u:BVSpace d→ℝ) (n:ℕ) (t:ℝ):ℝ≥0∞:=
  ∫⁻ x,layerEnergyIntegrand u n t x

lemma layerApprox_smooth {d:ℕ} {u:BVSpace d→ℝ} (hu:LocallyIntegrable u volume) (n:ℕ) (t:ℝ):
    ContDiff ℝ 1 (layerApprox u n t):=by
  unfold layerApprox
  exact layerRamp_contDiff.comp (((mollification_contDiff hu n).of_le (by norm_num)).sub contDiff_const |>.div_const _)

lemma layerApprox_deriv_energy {d:ℕ} {u:BVSpace d→ℝ} (hu:LocallyIntegrable u volume) (n:ℕ) (t:ℝ) (x:BVSpace d):
    ENNReal.ofReal ‖fderiv ℝ (layerApprox u n t) x‖=layerEnergyIntegrand u n t x:=by
  let s:=layerScale n
  let f:=fun x:BVSpace d=>(mollification u n x-t)/s
  have hf:HasFDerivAt f (s⁻¹ • fderiv ℝ (mollification u n) x) x:=by
    change HasFDerivAt (fun x=>(mollification u n x-t)/s) _ x
    have H:=(((mollification_contDiff hu n).differentiable (by norm_num) x).hasFDerivAt.sub_const t).const_smul s⁻¹
    have he : (fun x => (mollification u n x-t)/s) = s⁻¹ • (fun x => mollification u n x-t) := by
      funext y; simp only [Pi.smul_apply,smul_eq_mul,div_eq_inv_mul]
    rw [he]; exact H
  have H:HasFDerivAt (layerRamp ∘ f) (layerTent (f x) • (s⁻¹ • fderiv ℝ (mollification u n) x)) x:=
    (layerRamp_hasDerivAt (f x)).comp_hasFDerivAt x hf
  change ENNReal.ofReal ‖fderiv ℝ (layerRamp ∘ f) x‖=_
  rw [H.fderiv,smul_smul,norm_smul,Real.norm_of_nonneg (mul_nonneg (layerTent_nonneg _) (inv_nonneg.mpr (layerScale_pos n).le)),
    ENNReal.ofReal_mul (mul_nonneg (layerTent_nonneg _) (inv_nonneg.mpr (layerScale_pos n).le))]
  rfl

lemma layerEnergyIntegrand_measurable {d:ℕ} {u:BVSpace d→ℝ} (hu:LocallyIntegrable u volume) (n:ℕ):
    Measurable (fun z:ℝ×BVSpace d=>layerEnergyIntegrand u n z.1 z.2):=by
  unfold layerEnergyIntegrand
  exact (((layerTent_continuous.measurable.comp ((((mollification_contDiff hu n).continuous.measurable.comp measurable_snd).sub measurable_fst).div_const _)).div_const _).ennreal_ofReal).mul
    ((((mollification_contDiff hu n).continuous_fderiv (by norm_num)).norm.measurable.comp measurable_snd).ennreal_ofReal)

lemma layerEnergy_measurable {d:ℕ} {u:BVSpace d→ℝ} (hu:LocallyIntegrable u volume) (n:ℕ):Measurable (layerEnergy u n):=
  (layerEnergyIntegrand_measurable hu n).lintegral_prod_right

lemma layerTent_scaled_bound (a:ℝ) {s:ℝ} (hs:0< s):
    (∫⁻ t:ℝ,ENNReal.ofReal (layerTent ((a-t)/s)/s)) ≤ 2:=by
  have H(t:ℝ):ENNReal.ofReal (layerTent ((a-t)/s)/s) ≤
      (Icc (a-2*s) a).indicator (fun _=>ENNReal.ofReal (1/s)) t:=by
    by_cases ht:t∈Icc (a-2*s) a
    · rw [indicator_of_mem ht]
      exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (layerTent_le_one _) hs.le)
    · rw [indicator_of_notMem ht]
      have hz:layerTent ((a-t)/s)=0:=by
        rcases lt_or_ge a t with h|h
        · exact layerTent_zero_left (div_nonpos_of_nonpos_of_nonneg (by linarith) hs.le)
        · have hh:t< a-2*s:=lt_of_not_ge (fun hh=>ht ⟨hh,h⟩)
          exact layerTent_zero_right ((le_div_iff₀ hs).mpr (by linarith))
      rw [hz,zero_div,ENNReal.ofReal_zero]
  refine (lintegral_mono H).trans ?_
  rw [lintegral_indicator measurableSet_Icc,lintegral_const,Measure.restrict_apply_univ,Real.volume_Icc]
  rw [show a-(a-2*s)=2*s by ring,←ENNReal.ofReal_mul (div_nonneg zero_le_one hs.le)]
  rw [show (1/s)*(2*s)=2 by field_simp [hs.ne']]
  norm_num

lemma layerEnergy_integral_bound {d:ℕ} {u:BVSpace d→ℝ} (hu:LocallyIntegrable u volume)
    (G:PolarGradient univ u) (n:ℕ):
    (∫⁻ t:ℝ,layerEnergy u n t) ≤ 2*G.mass univ:=by
  unfold layerEnergy
  rw [lintegral_lintegral_swap (layerEnergyIntegrand_measurable hu n).aemeasurable]
  calc
    _ ≤ ∫⁻ x,2*ENNReal.ofReal ‖fderiv ℝ (mollification u n) x‖:=by
      apply lintegral_mono
      intro x
      change (∫⁻ t:ℝ,ENNReal.ofReal (layerTent ((mollification u n x-t)/layerScale n)/layerScale n)*
        ENNReal.ofReal ‖fderiv ℝ (mollification u n) x‖)≤_
      rw [lintegral_mul_const _ (by unfold layerTent;fun_prop)]
      exact mul_le_mul_left (layerTent_scaled_bound (mollification u n x) (layerScale_pos n)) _
    _ = 2*(∫⁻ x,ENNReal.ofReal ‖fderiv ℝ (mollification u n) x‖):=by
      rw [lintegral_const_mul' _ _ (by norm_num)]
    _ ≤ _:=mul_le_mul_right (mollification_total_energy hu G n) _

lemma layerEnergy_finite {d:ℕ} {u:BVSpace d→ℝ} (hu:LocallyIntegrable u volume)
    (G:PolarGradient univ u) (n:ℕ) (t:ℝ):layerEnergy u n t<⊤:=by
  unfold layerEnergy
  have H:∀ x,layerEnergyIntegrand u n t x≤ ENNReal.ofReal (1/layerScale n)*
      ENNReal.ofReal ‖fderiv ℝ (mollification u n) x‖:=by
    intro x
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (layerTent_le_one _) (layerScale_pos n).le)) _
  refine (lintegral_mono H).trans_lt ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ((mollification_total_energy hu G n).trans_lt G.finite)

end
end R136

end

/-! ## R136.SmoothTestL2 -/

@[expose] public section
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1600000

def BVTestSpace (d:ℕ):Submodule ℝ (BVSpace d→ℝ) where
  carrier:={φ|ContDiff ℝ ((⊤:ℕ∞):WithTop ℕ∞) φ ∧ HasCompactSupport φ}
  zero_mem':=⟨contDiff_const,HasCompactSupport.zero⟩
  add_mem':=fun h k=>⟨h.1.add k.1,h.2.add k.2⟩
  smul_mem':=by
    intro c φ h
    change ContDiff ℝ ((⊤:ℕ∞):WithTop ℕ∞) (fun x=>c*φ x) ∧ HasCompactSupport (fun x=>c*φ x)
    exact ⟨contDiff_const.mul h.1,(show HasCompactSupport ((fun _:BVSpace d=>c)*φ) from h.2.mul_left)⟩

lemma BVTestSpace_memLp {d:ℕ} (μ:Measure (BVSpace d)) [IsFiniteMeasure μ] (φ:BVTestSpace d):
    MemLp (φ:BVSpace d→ℝ) 2 μ:=by
  obtain ⟨C,hC⟩:=φ.2.2.exists_bound_of_continuous φ.2.1.continuous
  exact MemLp.of_bound φ.2.1.continuous.aestronglyMeasurable C (Eventually.of_forall hC)

def BVTestL2 {d:ℕ} (μ:Measure (BVSpace d)) [IsFiniteMeasure μ]:BVTestSpace d→ₗ[ℝ] Lp ℝ 2 μ where
  toFun φ:=(BVTestSpace_memLp μ φ).toLp (φ:BVSpace d→ℝ)
  map_add' φ ψ:=by
    change (BVTestSpace_memLp μ (φ+ψ)).toLp ((φ:BVSpace d→ℝ)+(ψ:BVSpace d→ℝ))=_
    exact MemLp.toLp_add (BVTestSpace_memLp μ φ) (BVTestSpace_memLp μ ψ)
  map_smul' c φ:=by
    change (BVTestSpace_memLp μ (c•φ)).toLp (↑(c•φ):BVSpace d→ℝ)=c • (BVTestSpace_memLp μ φ).toLp (↑φ:BVSpace d→ℝ)
    apply Lp.ext
    filter_upwards [MemLp.coeFn_toLp (BVTestSpace_memLp μ (c•φ)),
      Lp.coeFn_smul (c:ℝ) (((BVTestSpace_memLp μ φ).toLp (↑φ:BVSpace d→ℝ)):Lp ℝ 2 μ),MemLp.coeFn_toLp (BVTestSpace_memLp μ φ)] with x h1 h2 h3
    rw [h1,h2]
    change c*φ.1 x=c*(((BVTestSpace_memLp μ φ).toLp (↑φ:BVSpace d→ℝ)):Lp ℝ 2 μ) x
    rw [h3]

def BVTestAction {d:ℕ} (u:BVSpace d→ℝ) (hu:LocallyIntegrable u volume) (v:BVSpace d):BVTestSpace d→ₗ[ℝ] ℝ where
  toFun φ:= -(∫ x,u x*fderiv ℝ (φ:BVSpace d→ℝ) x v)
  map_add' φ ψ:=by
    have hφ:ContDiff ℝ 1 (φ:BVSpace d→ℝ):=φ.2.1.of_le (by norm_num)
    have hψ:ContDiff ℝ 1 (ψ:BVSpace d→ℝ):=ψ.2.1.of_le (by norm_num)
    change -(∫ x,u x*fderiv ℝ ((φ:BVSpace d→ℝ)+(ψ:BVSpace d→ℝ)) x v)=_
    have HD(x:BVSpace d):fderiv ℝ ((φ:BVSpace d→ℝ)+(ψ:BVSpace d→ℝ)) x v=
        fderiv ℝ (φ:BVSpace d→ℝ) x v+fderiv ℝ (ψ:BVSpace d→ℝ) x v:=by
      rw [fderiv_add (hφ.differentiable (by norm_num) x) (hψ.differentiable (by norm_num) x),_root_.add_apply]
    simp_rw [HD,mul_add]
    rw [integral_add (local_test_product_integrable hu φ hφ φ.2.2 v)
      (local_test_product_integrable hu ψ hψ ψ.2.2 v)]
    ring

  map_smul' c φ:=by
    change -(∫ x,u x*fderiv ℝ (c • (φ:BVSpace d→ℝ)) x v)=c*-(∫ x,u x*fderiv ℝ (φ:BVSpace d→ℝ) x v)
    have HD(x:BVSpace d):fderiv ℝ (c•(φ:BVSpace d→ℝ)) x v=c*fderiv ℝ (φ:BVSpace d→ℝ) x v:=by
      rw [fderiv_const_smul (φ.2.1.differentiable (by norm_num) x) c,_root_.smul_apply,smul_eq_mul]
    simp_rw [HD,mul_left_comm (u _) c,integral_const_mul,mul_neg]

/-- The exact distribution action, when bounded by the actual L² norm for
a finite reference measure, is represented by a genuine real L² density.
The proof descends to the range and uses Hahn–Banach and Hilbert Riesz. -/
theorem BVTestAction_representation {d:ℕ} (μ:Measure (BVSpace d)) [IsFiniteMeasure μ]
    (u:BVSpace d→ℝ) (hu:LocallyIntegrable u volume) (v:BVSpace d) {C:ℝ} (hC:0≤ C)
    (hBound:∀ φ:BVTestSpace d,‖BVTestAction u hu v φ‖≤ C*‖BVTestL2 μ φ‖):
    ∃ F:Lp ℝ 2 μ,∀ φ:BVTestSpace d,BVTestAction u hu v φ=∫ x,φ.1 x*F x ∂μ:=by
  let T:=BVTestL2 μ
  let A:=BVTestAction u hu v
  have hk:LinearMap.ker T≤ LinearMap.ker A:=by
    intro φ hφ
    rw [LinearMap.mem_ker] at hφ ⊢
    have hb:=hBound φ
    change ‖A φ‖≤ C*‖T φ‖ at hb
    rw [hφ,norm_zero,mul_zero] at hb
    exact norm_eq_zero.mp (le_antisymm hb (norm_nonneg _))
  let Q:LinearMap.range T→ₗ[ℝ] ℝ:=((LinearMap.ker T).liftQ A hk).comp T.quotKerEquivRange.symm.toLinearMap
  have hQ(φ:BVTestSpace d):Q ⟨T φ,LinearMap.mem_range_self _ _⟩=A φ:=by simp [Q]
  have hQB(ψ:LinearMap.range T):‖Q ψ‖ ≤ C*‖ψ‖:=by
    obtain ⟨φ,hφ⟩:=ψ.2
    have he:ψ= ⟨T φ,LinearMap.mem_range_self _ _⟩:=Subtype.ext hφ.symm
    rw [he,hQ]
    exact hBound φ
  obtain ⟨E,hE,hEn⟩:=exists_extension_norm_eq (LinearMap.range T) (Q.mkContinuous C hQB)
  let F:= (InnerProductSpace.toDual ℝ (Lp ℝ 2 μ)).symm E
  refine ⟨F,?_⟩
  intro φ
  have he:E (T φ)=A φ:=by
    rw [←hQ φ]
    exact hE ⟨T φ,LinearMap.mem_range_self _ _⟩
  rw [←he,←InnerProductSpace.toDual_symm_apply (𝕜:=ℝ),L2.inner_def]
  apply integral_congr_ae
  filter_upwards [MemLp.coeFn_toLp (BVTestSpace_memLp μ φ)] with x hx
  change @inner ℝ ℝ _ (F x) ((BVTestL2 μ φ) x)=φ.1 x*F x
  change @inner ℝ ℝ _ (F x) (((BVTestSpace_memLp μ φ).toLp ↑φ) x)=φ.1 x*F x
  rw [hx]
  rfl

end
end R136

end

/-! ## R136.BVSupTestExtension -/

@[expose] public section
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap CompactlySupported
open scoped ENNReal NNReal Topology Classical BoundedContinuousFunction
noncomputable section
set_option maxHeartbeats 1600000

def compactToBounded {X:Type*} [TopologicalSpace X] (f:C_c(X,ℝ)):X→ᵇℝ:=by
  let B:=Classical.choose (f.hasCompactSupport.exists_bound_of_continuous f.continuous)
  have hB:∀ x,‖f x‖≤ B:=Classical.choose_spec (f.hasCompactSupport.exists_bound_of_continuous f.continuous)
  exact BoundedContinuousFunction.mkOfBound ⟨f,f.continuous⟩ (2*B)
    (BoundedContinuousFunction.dist_le_two_norm' hB)

@[simp] lemma compactToBounded_apply {X:Type*} [TopologicalSpace X] (f:C_c(X,ℝ)) (x:X):
    compactToBounded f x=f x:=rfl

def compactToBoundedLinear {X:Type*} [TopologicalSpace X]:C_c(X,ℝ)→ₗ[ℝ] (X→ᵇℝ) where
  toFun:=compactToBounded
  map_add' f g:=by ext x;rfl
  map_smul' c f:=by ext x;rfl

def BVTestCc {d:ℕ}:BVTestSpace d→ₗ[ℝ] C_c(BVSpace d,ℝ) where
  toFun f:=⟨⟨f,f.2.1.continuous⟩,f.2.2⟩
  map_add' f g:=by ext x;rfl
  map_smul' c f:=by ext x;rfl

theorem linear_action_extend_from_range {V W:Type*} [AddCommGroup V] [Module ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (T:V→ₗ[ℝ] W) (A:V→ₗ[ℝ] ℝ) {C:ℝ} (hC:0≤ C) (hB:∀ φ:V,‖A φ‖≤ C*‖T φ‖):
    ∃ E:W→L[ℝ] ℝ,‖E‖≤ C ∧ ∀ φ:V,E (T φ)=A φ:=by
  have hk:LinearMap.ker T≤ LinearMap.ker A:=by
    intro φ hφ
    rw [LinearMap.mem_ker] at hφ ⊢
    have hb:=hB φ
    rw [hφ,norm_zero,mul_zero] at hb
    exact norm_eq_zero.mp (le_antisymm hb (norm_nonneg _))
  let Q:LinearMap.range T→ₗ[ℝ] ℝ:=((LinearMap.ker T).liftQ A hk).comp T.quotKerEquivRange.symm.toLinearMap
  have hQ(φ:V):Q ⟨T φ,LinearMap.mem_range_self _ _⟩=A φ:=by simp [Q]
  have hQB(ψ:LinearMap.range T):‖Q ψ‖≤ C*‖ψ‖:=by
    obtain ⟨φ,hφ⟩:=ψ.2
    have he:ψ=⟨T φ,LinearMap.mem_range_self _ _⟩:=Subtype.ext hφ.symm
    rw [he,hQ]
    exact hB φ
  obtain ⟨E,hE,hEn⟩:=exists_extension_norm_eq (LinearMap.range T) (Q.mkContinuous C hQB)
  refine ⟨E,hEn.trans_le (Q.mkContinuous_norm_le hC hQB),?_⟩
  intro φ
  rw [←hQ φ]
  exact hE ⟨T φ,LinearMap.mem_range_self _ _⟩

theorem BVTestAction_sup_extension {d:ℕ} (u:BVSpace d→ℝ) (hu:LocallyIntegrable u volume)
    (v:BVSpace d) {C:ℝ} (hC:0≤ C)
    (hBound:∀ φ:BVTestSpace d,∀ B:ℝ,0≤ B→(∀ x,|φ.1 x|≤ B)→‖BVTestAction u hu v φ‖≤ C*B):
    ∃ L:C_c(BVSpace d,ℝ)→ₗ[ℝ] ℝ,
      (∀ f:C_c(BVSpace d,ℝ),∀ B:ℝ,0≤ B→(∀ x,|f x|≤ B)→|L f|≤ C*B) ∧
      ∀ φ:BVTestSpace d,L (BVTestCc φ)=BVTestAction u hu v φ:=by
  let T:BVTestSpace d→ₗ[ℝ] (BVSpace d→ᵇℝ):=compactToBoundedLinear.comp BVTestCc
  let A:=BVTestAction u hu v
  have hB(φ:BVTestSpace d):‖A φ‖≤ C*‖T φ‖:=by
    apply hBound φ _ (norm_nonneg _)
    intro x
    change ‖(T φ) x‖≤‖T φ‖
    exact (T φ).norm_coe_le_norm x
  obtain ⟨E,hEbound,hE⟩:=linear_action_extend_from_range T A hC hB
  let L:=E.toLinearMap.comp compactToBoundedLinear
  refine ⟨L,?_,?_⟩
  · intro f B hB hb
    change ‖E (compactToBounded f)‖ ≤ C*B
    have hfb:‖compactToBounded f‖≤ B:=(BoundedContinuousFunction.norm_le hB).mpr
      (fun x=>by simpa only [compactToBounded_apply,Real.norm_eq_abs] using hb x)
    exact (E.le_opNorm _).trans (mul_le_mul hEbound hfb (norm_nonneg _) hC)
  · intro φ
    change E (T φ)=A φ
    exact hE φ

end
end R136

end

/-! ## R136.SignedCcPositive -/

@[expose] public section
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap CompactlySupported CompactlySupportedContinuousMap
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1800000

variable {X:Type*} [TopologicalSpace X]

def CcSupBound (L:C_c(X,ℝ)→ₗ[ℝ] ℝ) (C:ℝ):Prop:=
  ∀ f:C_c(X,ℝ),∀ B:ℝ,0≤ B→(∀ x,|f x|≤ B)→|L f|≤ C*B

def CcPositiveAux (L:C_c(X,ℝ)→ₗ[ℝ] ℝ) (f:C_c(X,ℝ)):ℝ:=
  sSup (L '' Icc 0 f)

lemma CcPositiveAux_nonempty (L:C_c(X,ℝ)→ₗ[ℝ] ℝ) {f:C_c(X,ℝ)} (hf:0≤ f):
    (L '' Icc 0 f).Nonempty:=⟨L 0,Set.mem_image_of_mem L ⟨le_rfl,hf⟩⟩

lemma CcPositiveAux_bdd (L:C_c(X,ℝ)→ₗ[ℝ] ℝ) {C:ℝ} (hL:CcSupBound L C)
    (f:C_c(X,ℝ)):BddAbove (L '' Icc 0 f):=by
  obtain ⟨B,hB⟩:=f.hasCompactSupport.exists_bound_of_continuous f.continuous
  refine ⟨C*max B 0,?_⟩
  rintro y ⟨g,hg,rfl⟩
  exact (le_abs_self _).trans (hL g _ (le_max_right _ _) (fun x=>by
    have h0:0 ≤ g x:=hg.1 x
    have hgf:g x≤ f x:=hg.2 x
    rw [abs_of_nonneg h0]
    exact hgf.trans ((le_abs_self _).trans ((hB x).trans (le_max_left _ _)))))

lemma CcPositiveAux_ge (L:C_c(X,ℝ)→ₗ[ℝ] ℝ) {C:ℝ} (hL:CcSupBound L C)
    {f g:C_c(X,ℝ)} (hg:0≤ g) (hgf:g≤ f):L g≤ CcPositiveAux L f:=
  le_csSup (CcPositiveAux_bdd L hL f) ⟨g,⟨hg,hgf⟩,rfl⟩

lemma CcPositiveAux_nonneg (L:C_c(X,ℝ)→ₗ[ℝ] ℝ) {C:ℝ} (hL:CcSupBound L C)
    {f:C_c(X,ℝ)} (hf:0≤ f):0≤ CcPositiveAux L f:=by
  simpa only [map_zero] using CcPositiveAux_ge L hL (g:=0) le_rfl hf

lemma CcPositiveAux_bound (L:C_c(X,ℝ)→ₗ[ℝ] ℝ) {C:ℝ} (hL:CcSupBound L C)
    {f:C_c(X,ℝ)} (hf:0≤ f) {B:ℝ} (hB:0≤ B) (hb:∀ x,f x≤ B):
    CcPositiveAux L f≤ C*B:=by
  apply csSup_le (CcPositiveAux_nonempty L hf)
  rintro y ⟨g,hg,rfl⟩
  exact (le_abs_self _).trans (hL g B hB (fun x=>by rw [abs_of_nonneg (hg.1 x)];exact (hg.2 x).trans (hb x)))

lemma CcPositiveAux_mono (L:C_c(X,ℝ)→ₗ[ℝ] ℝ) {C:ℝ} (hL:CcSupBound L C)
    {f g:C_c(X,ℝ)} (hf:0≤ f) (hfg:f≤ g):CcPositiveAux L f≤ CcPositiveAux L g:=by
  apply csSup_le (CcPositiveAux_nonempty L hf)
  rintro y ⟨h,hh,rfl⟩
  exact CcPositiveAux_ge L hL hh.1 (hh.2.trans hfg)

lemma CcPositiveAux_zero (L:C_c(X,ℝ)→ₗ[ℝ] ℝ) {C:ℝ} (hL:CcSupBound L C):
    CcPositiveAux L 0=0:=by
  have H:=CcPositiveAux_bound L hL (f:=0) le_rfl (B:=0) le_rfl (fun x=>le_rfl)
  rw [mul_zero] at H
  exact le_antisymm H (CcPositiveAux_nonneg L hL le_rfl)

lemma CcPositiveAux_add (L:C_c(X,ℝ)→ₗ[ℝ] ℝ) {C:ℝ} (hL:CcSupBound L C)
    {f g:C_c(X,ℝ)} (hf:0≤ f) (hg:0≤ g):
    CcPositiveAux L (f+g)=CcPositiveAux L f+CcPositiveAux L g:=by
  have hfg:0≤ f+g:=fun x=>add_nonneg (hf x) (hg x)
  apply le_antisymm
  · apply csSup_le (CcPositiveAux_nonempty L hfg)
    rintro y ⟨h,hh,rfl⟩
    let h1:=h⊓f
    let h2:=h-h1
    have h10:0≤ h1:=le_inf hh.1 hf
    have h1f:h1≤ f:=inf_le_right
    have h20:0≤ h2:=by
      intro x
      change 0≤ h x-min (h x) (f x)
      exact sub_nonneg.mpr (min_le_left _ _)
    have h2g:h2≤ g:=by
      intro x
      change h x-min (h x) (f x)≤ g x
      rcases le_total (h x) (f x) with hx|hx
      · rw [min_eq_left hx,_root_.sub_self];exact hg x
      · rw [min_eq_right hx]
        have H:=hh.2 x
        change h x≤ f x+g x at H
        linarith
    have hEq:h=h1+h2:=by unfold h2;abel
    rw [hEq,map_add]
    exact add_le_add (CcPositiveAux_ge L hL h10 h1f) (CcPositiveAux_ge L hL h20 h2g)
  · have Hf:∀ a∈L '' Icc 0 f,a+CcPositiveAux L g≤ CcPositiveAux L (f+g):=by
      rintro a ⟨h,hh,rfl⟩
      have Hg:CcPositiveAux L g≤ CcPositiveAux L (f+g)-L h:=by
        apply csSup_le (CcPositiveAux_nonempty L hg)
        rintro b ⟨k,hk,rfl⟩
        have hk0:0≤ h+k:=fun x=>add_nonneg (hh.1 x) (hk.1 x)
        have hkfg:h+k≤ f+g:=fun x=>add_le_add (hh.2 x) (hk.2 x)
        have H:=CcPositiveAux_ge L hL hk0 hkfg
        rw [map_add] at H
        linarith
      linarith
    have HH:CcPositiveAux L f≤ CcPositiveAux L (f+g)-CcPositiveAux L g:=by
      apply csSup_le (CcPositiveAux_nonempty L hf)
      intro a ha
      have H:=Hf a ha
      linarith
    linarith

lemma CcPositiveAux_smul (L:C_c(X,ℝ)→ₗ[ℝ] ℝ) {C:ℝ} (hL:CcSupBound L C)
    {f:C_c(X,ℝ)} (hf:0≤ f) {c:ℝ} (hc:0≤ c):CcPositiveAux L (c • f)=c*CcPositiveAux L f:=by
  rcases hc.eq_or_lt with h|h
  · rw [←h,zero_smul,zero_mul,CcPositiveAux_zero L hL]
  have hcf:0≤ c•f:=fun x=>mul_nonneg hc (hf x)
  apply le_antisymm
  · apply csSup_le (CcPositiveAux_nonempty L hcf)
    rintro y ⟨g,hg,rfl⟩
    have hg0:0≤ c⁻¹•g:=fun x=>mul_nonneg (inv_nonneg.mpr hc) (hg.1 x)
    have hgf:c⁻¹•g≤ f:=by
      intro x
      change c⁻¹*g x≤ f x
      rw [inv_mul_le_iff₀ h]
      have hG : g x ≤ (c • f) x := hg.2 x
      simpa only [CompactlySupportedContinuousMap.smul_apply,smul_eq_mul] using hG
    have H:=CcPositiveAux_ge L hL hg0 hgf
    rw [map_smul,smul_eq_mul] at H
    exact (inv_mul_le_iff₀ h).mp H
  · have H:CcPositiveAux L f ≤ (CcPositiveAux L (c•f))/c:=by
      apply csSup_le (CcPositiveAux_nonempty L hf)
      rintro y ⟨g,hg,rfl⟩
      apply (le_div_iff₀ h).mpr
      have h1:0≤ c•g:=fun x=>mul_nonneg hc (hg.1 x)
      have h2:c•g≤ c•f:=fun x=>mul_le_mul_of_nonneg_left (hg.2 x) hc
      have HH:=CcPositiveAux_ge L hL h1 h2
      rwa [map_smul,smul_eq_mul,mul_comm c] at HH
    simpa only [mul_comm c] using (le_div_iff₀ h).mp H

def CcPosPart (f:C_c(X,ℝ)):C_c(X,ℝ):=f⊔0
def CcNegPart (f:C_c(X,ℝ)):C_c(X,ℝ):=(-f)⊔0
lemma CcPosPart_nonneg (f:C_c(X,ℝ)):0≤ CcPosPart f:=le_sup_right
lemma CcNegPart_nonneg (f:C_c(X,ℝ)):0≤ CcNegPart f:=le_sup_right
lemma CcPart_sub (f:C_c(X,ℝ)):CcPosPart f-CcNegPart f=f:=by
  ext x
  change max (f x) 0-max (-f x) 0=f x
  rcases le_total (f x) 0 with h|h
  · rw [max_eq_right h,max_eq_left (by linarith:0≤ -f x)];ring
  · rw [max_eq_left h,max_eq_right (by linarith: -f x ≤ 0)];ring

/-- The genuine Jordan positive functional, constructed by pointwise
Riesz decomposition on compactly supported continuous real functions. -/
def CcPositivePart (L:C_c(X,ℝ)→ₗ[ℝ] ℝ) {C:ℝ} (hL:CcSupBound L C):C_c(X,ℝ)→ₗ[ℝ] ℝ where
  toFun f:=CcPositiveAux L (CcPosPart f)-CcPositiveAux L (CcNegPart f)
  map_add' f g:=by
    have H:(CcPosPart (f+g)+CcNegPart f)+CcNegPart g=
        (CcNegPart (f+g)+CcPosPart f)+CcPosPart g:=by
      -- compare pointwise, avoiding any Archimedean constraint on functions
      ext x
      have E1:=congrArg (fun h:C_c(X,ℝ)=>h x) (CcPart_sub f)
      have E2:=congrArg (fun h:C_c(X,ℝ)=>h x) (CcPart_sub g)
      have E3:=congrArg (fun h:C_c(X,ℝ)=>h x) (CcPart_sub (f+g))
      dsimp at E1 E2 E3
      change CcPosPart (f+g) x+CcNegPart f x+CcNegPart g x=
        CcNegPart (f+g) x+CcPosPart f x+CcPosPart g x
      linarith
    have H1:=congrArg (CcPositiveAux L) H
    simp_rw [CcPositiveAux_add L hL (show 0≤ CcPosPart (f+g)+CcNegPart f from fun x=>add_nonneg (CcPosPart_nonneg _ x) (CcNegPart_nonneg _ x)) (CcNegPart_nonneg _),
      CcPositiveAux_add L hL (show 0≤ CcNegPart (f+g)+CcPosPart f from fun x=>add_nonneg (CcNegPart_nonneg _ x) (CcPosPart_nonneg _ x)) (CcPosPart_nonneg _),
      CcPositiveAux_add L hL (CcPosPart_nonneg _) (CcNegPart_nonneg _),CcPositiveAux_add L hL (CcNegPart_nonneg _) (CcPosPart_nonneg _)] at H1
    change CcPositiveAux L (CcPosPart (f+g))-CcPositiveAux L (CcNegPart (f+g))=
      (CcPositiveAux L (CcPosPart f)-CcPositiveAux L (CcNegPart f))+(CcPositiveAux L (CcPosPart g)-CcPositiveAux L (CcNegPart g))
    linarith
  map_smul' c f:=by
    rcases le_total 0 c with hc|hc
    · have hp:CcPosPart (c•f)=c•CcPosPart f:=by
        ext x
        change max (c*f x) 0=c*max (f x) 0
        rw [mul_max_of_nonneg _ _ hc,mul_zero]
      have hn:CcNegPart (c•f)=c•CcNegPart f:=by
        ext x
        change max (-(c*f x)) 0=c*max (-f x) 0
        rw [mul_max_of_nonneg _ _ hc,mul_zero,mul_neg]
      change CcPositiveAux L (CcPosPart (c•f))-CcPositiveAux L (CcNegPart (c•f))=c*(CcPositiveAux L (CcPosPart f)-CcPositiveAux L (CcNegPart f))
      rw [hp,hn,CcPositiveAux_smul L hL (CcPosPart_nonneg _) hc,CcPositiveAux_smul L hL (CcNegPart_nonneg _) hc]
      ring
    · have hc':0≤ -c:=neg_nonneg.mpr hc
      have hp:CcPosPart (c•f)=(-c)•CcNegPart f:=by
        ext x
        change max (c*f x) 0=(-c)*max (-f x) 0
        rw [mul_max_of_nonneg _ _ hc',mul_zero,neg_mul_neg]
      have hn:CcNegPart (c•f)=(-c)•CcPosPart f:=by
        ext x
        change max (-(c*f x)) 0=(-c)*max (f x) 0
        rw [mul_max_of_nonneg _ _ hc',mul_zero,neg_mul]
      change CcPositiveAux L (CcPosPart (c•f))-CcPositiveAux L (CcNegPart (c•f))=c*(CcPositiveAux L (CcPosPart f)-CcPositiveAux L (CcNegPart f))
      rw [hp,hn,CcPositiveAux_smul L hL (CcNegPart_nonneg _) hc',CcPositiveAux_smul L hL (CcPosPart_nonneg _) hc']
      ring

lemma CcPositivePart_eq_aux (L:C_c(X,ℝ)→ₗ[ℝ] ℝ) {C:ℝ} (hL:CcSupBound L C)
    {f:C_c(X,ℝ)} (hf:0≤ f):CcPositivePart L hL f=CcPositiveAux L f:=by
  have hp:CcPosPart f=f:=sup_eq_left.mpr hf
  have hn:CcNegPart f=0:=by
    apply sup_eq_right.mpr
    intro x
    exact neg_nonpos.mpr (hf x)
  change CcPositiveAux L (CcPosPart f)-CcPositiveAux L (CcNegPart f)=_
  rw [hp,hn,CcPositiveAux_zero L hL,sub_zero]

lemma CcPositivePart_pos (L:C_c(X,ℝ)→ₗ[ℝ] ℝ) {C:ℝ} (hL:CcSupBound L C)
    (f:C_c(X,ℝ)) (hf:0≤ f):0≤ CcPositivePart L hL f:=by
  rw [CcPositivePart_eq_aux L hL hf]
  exact CcPositiveAux_nonneg L hL hf

lemma CcNegativePart_pos (L:C_c(X,ℝ)→ₗ[ℝ] ℝ) {C:ℝ} (hL:CcSupBound L C)
    (f:C_c(X,ℝ)) (hf:0≤ f):0≤(CcPositivePart L hL-L) f:=by
  change 0≤ CcPositivePart L hL f-L f
  rw [CcPositivePart_eq_aux L hL hf]
  exact sub_nonneg.mpr (CcPositiveAux_ge L hL hf le_rfl)

end
end R136

end

/-! ## R136.BVLevelLocalityAction -/

@[expose] public section
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical Convolution
noncomputable section
set_option maxHeartbeats 1600000

def negativePolar {d:ℕ} {u:BVSpace d→ℝ} (G:PolarGradient univ u):PolarGradient univ (fun x=> -u x):=by
  refine { mass:=G.mass
           finite:=G.finite
           supported:=G.supported
           polar:=fun x=> -G.polar x
           polar_measurable:=G.polar_measurable.neg
           polar_unit:=by filter_upwards [G.polar_unit] with x hx;simpa using hx
           ibp:=?_ }
  intro φ hφ hK hs v
  simp only [neg_mul,integral_neg,neg_neg,inner_neg_left,mul_neg]
  have H:=G.ibp φ hφ hK hs v
  linarith

lemma strongApproxValue_neg {d:ℕ} {u:BVSpace d→ℝ} {x:BVSpace d} {L:ℝ}
    (h:strongApproxValue u x L):strongApproxValue (fun x=> -u x) x (-L):=by
  unfold strongApproxValue at *
  convert h using 2
  congr 1
  funext y
  rw [neg_sub_neg,abs_sub_comm]

lemma integral_hardMin_neg_split {d:ℕ} {u:BVSpace d→ℝ} (hu:LocallyIntegrable u volume)
    (φ:BVSpace d→ℝ) (hφ:ContDiff ℝ ((⊤:ℕ∞):WithTop ℕ∞) φ) (hK:HasCompactSupport φ) (v:BVSpace d):
    (∫ x,u x*fderiv ℝ φ x v)=(∫ x,min (u x) 0*fderiv ℝ φ x v)-(∫ x,min (-u x) 0*fderiv ℝ φ x v):=by
  change (∫ x,u x*fderiv ℝ φ x v)=(∫ x,min (u x) 0*fderiv ℝ φ x v)-(∫ x,min ((-u) x) 0*fderiv ℝ φ x v)
  rw [←integral_sub (local_test_product_integrable (lipOne_localIntegrable hu (hardMin_lipschitz 0)) φ (hφ.of_le (by norm_num)) hK v)
    (local_test_product_integrable (lipOne_localIntegrable hu.neg (hardMin_lipschitz 0)) φ (hφ.of_le (by norm_num)) hK v)]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro x
  change u x*fderiv ℝ φ x v=min (u x) 0*fderiv ℝ φ x v-min (-u x) 0*fderiv ℝ φ x v
  rcases le_total (u x) 0 with h|h
  · rw [min_eq_left h,min_eq_right (by linarith:0 ≤  -u x)];ring
  · rw [min_eq_right h,min_eq_left (by linarith: -u x ≤ 0)];ring

/-- Local test action vanishing bound on any set of true zero approximate
value. No distribution derivative chain rule or coarea assumption. -/
theorem level_zero_action_bound {d:ℕ} [Nonempty (Fin d)] {u:BVSpace d→ℝ}
    (hu:LocallyIntegrable u volume) (G:PolarGradient univ u) {A D:Set (BVSpace d)}
    (hA:MeasurableSet A) (hD:MeasurableSet D) (ha:∀ x∈A,strongApproxValue u x 0)
    (φ:BVSpace d→ℝ) (hφ:ContDiff ℝ ((⊤:ℕ∞):WithTop ℕ∞) φ) (hK:HasCompactSupport φ)
    (hs:tsupport φ⊆D) (hb:∀ x,|φ x| ≤ 1) (v:BVSpace d):
    |∫ x,φ x*@inner ℝ _ _ (G.polar x) v ∂G.mass| ≤ 2*‖v‖*(G.mass (D\A)).toReal:=by
  letI:IsFiniteMeasure G.mass:=⟨G.finite⟩
  have H1:=hardMin_action_bound hu G hD hA (l:=0) (fun x hx=>⟨0,le_rfl,ha x hx⟩) φ hφ hK hs hb v
  have H2:=hardMin_action_bound hu.neg (negativePolar G) hD hA (l:=0) (fun x hx=>⟨0,le_rfl,by
      have he : -u = (fun y => -u y) := by funext y; simp only [Pi.neg_apply]
      rw [he]; simpa only [neg_zero] using strongApproxValue_neg (ha x hx)⟩) φ hφ hK hs hb v
  change ENNReal.ofReal |∫ x,min (-u x) 0*fderiv ℝ φ x v| ≤ ENNReal.ofReal ‖v‖*(ENNReal.ofReal 1*G.mass (D\A)) at H2
  simp only [ENNReal.ofReal_one,one_mul] at H1 H2
  have H1':|∫ x,min (u x) 0*fderiv ℝ φ x v| ≤ ‖v‖*(G.mass (D\A)).toReal:=by
    have H:=ENNReal.toReal_mono (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)).ne H1
    simpa [ENNReal.toReal_mul,ENNReal.toReal_ofReal (abs_nonneg _),ENNReal.toReal_ofReal (norm_nonneg _)] using H
  have H2':|∫ x,min (-u x) 0*fderiv ℝ φ x v| ≤ ‖v‖*(G.mass (D\A)).toReal:=by
    have H:=ENNReal.toReal_mono (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)).ne H2
    simpa [ENNReal.toReal_mul,ENNReal.toReal_ofReal (abs_nonneg _),ENNReal.toReal_ofReal (norm_nonneg _)] using H
  rw [←G.ibp φ hφ hK (subset_univ _) v,abs_neg,integral_hardMin_neg_split hu φ hφ hK v]
  let a : ℝ := ∫ x,min (u x) 0*fderiv ℝ φ x v
  let b : ℝ := ∫ x,min (-u x) 0*fderiv ℝ φ x v
  change |a-b| ≤ 2*‖v‖*(G.mass (D\A)).toReal
  have H : |a-b| ≤ |a|+|b| := by
    rw [sub_eq_add_neg]
    simpa only [abs_neg] using abs_add_le a (-b)
  have h1 : |a| ≤ ‖v‖ * (G.mass (D\A)).toReal := H1'
  have h2 : |b| ≤ ‖v‖ * (G.mass (D\A)).toReal := H2'
  exact H.trans (by linarith only [h1,h2])


end
end R136

end

/-! ## R136.BVLevelLocality -/

@[expose] public section
open scoped Manifold ContDiff
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap Function
open scoped ENNReal NNReal Topology Classical Convolution
noncomputable section
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 200000

/-- Smooth compact cutoff between a compact set and any open neighborhood. -/
lemma compact_smooth_cutoff {d:ℕ} {K D:Set (BVSpace d)} (hK:IsCompact K) (hD:IsOpen D) (hKD:K⊆D):
    ∃ φ:BVSpace d→ℝ,ContDiff ℝ ((⊤:ℕ∞):WithTop ℕ∞) φ ∧ HasCompactSupport φ ∧ tsupport φ⊆D ∧
      (∀ x,0 ≤ φ x ∧ φ x ≤ 1) ∧ (∀ x∈K,φ x=1):=by
  obtain ⟨δ,hδ,hδsub⟩:=hK.exists_cthickening_subset_open hD hKD
  obtain ⟨ε,hε,hεK⟩:=hK.exists_isCompact_cthickening
  let r:=min δ ε
  have hr:0< r:=lt_min hδ hε
  have hX:IsCompact (cthickening r K):=hεK.of_isClosed_subset isClosed_cthickening (cthickening_mono (min_le_right _ _) _)
  have hXD:cthickening r K⊆D:=(cthickening_mono (min_le_left _ _) _).trans hδsub
  obtain ⟨φ,hφ,hRange,hSupport,hOne⟩:=exists_contDiff_support_eq_eq_one_iff (n:=(⊤:ℕ∞))
    (isOpen_thickening (δ:=r) (E:=K)) hK.isClosed (self_subset_thickening hr K)
  have hs:tsupport φ⊆cthickening r K:=by
    unfold tsupport;rw [hSupport];exact closure_thickening_subset_cthickening r K
  exact ⟨φ,hφ,hX.of_isClosed_subset isClosed_closure hs,hs.trans hXD,fun x=>hRange (mem_range_self x),fun x hx=>(hOne x).mp hx⟩

lemma polar_inner_integrable {d:ℕ} {u:BVSpace d→ℝ} (G:PolarGradient univ u) (v:BVSpace d):
    Integrable (fun x=>@inner ℝ _ _ (G.polar x) v) G.mass:=by
  letI:IsFiniteMeasure G.mass:=⟨G.finite⟩
  apply (integrable_const ‖v‖).mono' (G.polar_measurable.aestronglyMeasurable.inner aestronglyMeasurable_const)
  filter_upwards [G.polar_unit] with x hx
  rw [Real.norm_eq_abs]
  exact (abs_real_inner_le_norm (G.polar x) v).trans_eq (by rw [hx,one_mul])

lemma compact_test_inner_error {d:ℕ} {u:BVSpace d→ℝ} (G:PolarGradient univ u) (v:BVSpace d)
    {K D:Set (BVSpace d)} (hK:MeasurableSet K) (hD:MeasurableSet D) (hKD:K⊆D)
    (φ:BVSpace d→ℝ) (hφ:Continuous φ) (hφK:HasCompactSupport φ)
    (hs:tsupport φ⊆D) (hb:∀ x,0 ≤ φ x ∧ φ x ≤ 1) (hOne:∀ x∈K,φ x=1):
    |(∫ x,φ x*@inner ℝ _ _ (G.polar x) v ∂G.mass)-(∫ x in K,@inner ℝ _ _ (G.polar x) v ∂G.mass)| ≤ 
      ‖v‖*(G.mass (D\K)).toReal:=by
  letI:IsFiniteMeasure G.mass:=⟨G.finite⟩
  let f:=fun x=>@inner ℝ _ _ (G.polar x) v
  have hI:Integrable f G.mass:=polar_inner_integrable G v
  rw [←integral_indicator hK,←integral_sub (polar_test_integrable G φ hφ hφK v) (hI.indicator hK),←Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  have H:‖v‖*(G.mass (D\K)).toReal=∫ x,(D\K).indicator (fun _=>‖v‖) x ∂G.mass:=by
    rw [integral_indicator (hD.diff hK),integral_const,smul_eq_mul,Measure.real_def,Measure.restrict_apply_univ,mul_comm]
  rw [H]
  apply integral_mono_ae ((polar_test_integrable G φ hφ hφK v).sub (hI.indicator hK)).norm
    ((integrable_const _).indicator (hD.diff hK))
  filter_upwards [G.polar_unit] with x hx
  change ‖φ x*f x-K.indicator f x‖ ≤ (D\K).indicator (fun _=>‖v‖) x
  by_cases hKx:x∈K
  · rw [hOne x hKx,indicator_of_mem hKx,one_mul,_root_.sub_self,norm_zero,indicator_of_notMem (show x∉D\K from fun h=>h.2 hKx)]
  · by_cases hDx:x∈D
    · rw [indicator_of_notMem hKx,indicator_of_mem (show x∈D\K from ⟨hDx,hKx⟩),sub_zero,norm_mul,Real.norm_of_nonneg (hb x).1]
      refine (mul_le_mul_of_nonneg_right (hb x).2 (norm_nonneg _)).trans ?_
      rw [one_mul,Real.norm_eq_abs]
      exact (abs_real_inner_le_norm (G.polar x) v).trans_eq (by rw [hx,one_mul])
    · have hz:φ x=0:=image_eq_zero_of_notMem_tsupport (fun h=>hDx (hs h))
      simp [indicator_of_notMem hKx,indicator_of_notMem (show x∉D\K from fun h=>hDx h.1),hz]

lemma polar_integral_zero_on_compact_level {d:ℕ} [Nonempty (Fin d)] {u:BVSpace d→ℝ}
    (hu:LocallyIntegrable u volume) (G:PolarGradient univ u) {A K:Set (BVSpace d)}
    (hA:MeasurableSet A) (ha:∀ x∈A,strongApproxValue u x 0) (hK:IsCompact K) (hKA:K⊆A) (v:BVSpace d):
    (∫ x in K,@inner ℝ _ _ (G.polar x) v ∂G.mass)=0:=by
  letI:IsFiniteMeasure G.mass:=⟨G.finite⟩
  have H:∀ ε:ℝ,0<ε→|∫ x in K,@inner ℝ _ _ (G.polar x) v ∂G.mass| ≤ 3*‖v‖*ε:=by
    intro ε hε
    obtain ⟨D,hKD,hD,hDt,hDdiff⟩:=hK.measurableSet.exists_isOpen_diff_lt (μ:=G.mass)
      (measure_ne_top _ _) (ENNReal.ofReal_ne_zero_iff.mpr hε)
    obtain ⟨φ,hφ,hφK,hs,hb,hOne⟩:=compact_smooth_cutoff hK hD hKD
    have HA:=level_zero_action_bound hu G hA hD.measurableSet ha φ hφ hφK hs (fun x=>by rw [abs_of_nonneg (hb x).1];exact (hb x).2) v
    have HB:=compact_test_inner_error G v hK.measurableSet hD.measurableSet hKD φ hφ.continuous hφK hs hb hOne
    have HA':(G.mass (D\A)).toReal ≤ ε:=by
      have HH:G.mass (D\A) ≤ G.mass (D\K):=measure_mono (Set.diff_subset_diff_right hKA)
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (HH.trans hDdiff.le)).trans_eq (ENNReal.toReal_ofReal hε.le)
    have HB':(G.mass (D\K)).toReal ≤ ε:=(ENNReal.toReal_mono ENNReal.ofReal_ne_top hDdiff.le).trans_eq (ENNReal.toReal_ofReal hε.le)
    let X : ℝ := ∫ x,φ x*@inner ℝ _ _ (G.polar x) v ∂G.mass
    let Y : ℝ := ∫ x in K,@inner ℝ _ _ (G.polar x) v ∂G.mass
    change |Y| ≤ 3*‖v‖*ε
    change |X| ≤ 2*‖v‖*(G.mass (D\A)).toReal at HA
    change |X-Y| ≤ ‖v‖*(G.mass (D\K)).toReal at HB
    have HC : |Y| ≤ |X|+|X-Y| := by
      calc
        |Y| = |X+(Y-X)| := congrArg abs (by ring)
        _ ≤ |X|+|Y-X| := abs_add_le _ _
        _ = |X|+|X-Y| := by rw [abs_sub_comm Y X]
    nlinarith [mul_le_mul_of_nonneg_left HA' (show 0 ≤ 2*‖v‖ by positivity),
      mul_le_mul_of_nonneg_left HB' (norm_nonneg v)]
  have H0:|∫ x in K,@inner ℝ _ _ (G.polar x) v ∂G.mass| ≤ 0:=by
    have HT:Tendsto (fun n:ℕ=>3*‖v‖*(1/((n:ℝ)+1))) atTop (𝓝 0):=by
      simpa using ((tendsto_const_nhds (x:=3*‖v‖)).mul tendsto_one_div_add_atTop_nhds_zero_nat)
    refine ge_of_tendsto' HT ?_
    intro n
    exact H (1/((n:ℝ)+1)) (by positivity)

  exact abs_eq_zero.mp (le_antisymm H0 (abs_nonneg _))

/-- Genuine BV diffuse locality at level zero, from clipping and real
compact test approximation, with no coarea or BV structure assumption. -/
theorem actualBV_mass_zero_strongLevel {d:ℕ} [Nonempty (Fin d)] {u:BVSpace d→ℝ}
    (hu:LocallyIntegrable u volume) (G:PolarGradient univ u) {A:Set (BVSpace d)}
    (hA:MeasurableSet A) (ha:∀ x∈A,strongApproxValue u x 0):G.mass A=0:=by
  letI:IsFiniteMeasure G.mass:=⟨G.finite⟩
  by_contra h
  obtain ⟨K,hKA,hK,hKpos⟩:=hA.exists_lt_isCompact (zero_lt_iff.mpr h)
  have hAll(S:Set (BVSpace d)) (hS:IsCompact S):(∫ x in S,G.polar x ∂G.mass.restrict K)=0:=by
    rw [Measure.restrict_restrict hS.measurableSet]
    apply ext_inner_left ℝ
    intro v
    rw [←integral_inner ((polarGradient_integrable G).integrableOn) v,inner_zero_right]
    calc
      (∫ x in S∩K,@inner ℝ _ _ v (G.polar x) ∂G.mass) =
          ∫ x in S∩K,@inner ℝ _ _ (G.polar x) v ∂G.mass :=
        integral_congr_ae (Eventually.of_forall fun x=>(real_inner_comm v (G.polar x)).symm)
      _=0:=polar_integral_zero_on_compact_level hu G hA ha (hS.inter_right hK.isClosed) (inter_subset_right.trans hKA) v
  have H:=ae_eq_zero_of_forall_setIntegral_isCompact_eq_zero ((polarGradient_integrable G).integrableOn (s:=K)) hAll
  letI:NeBot (ae (G.mass.restrict K)):=measure_restrict_neBot G.mass hKpos
  obtain ⟨x,hx,hxunit⟩:=(H.and (ae_restrict_of_ae G.polar_unit)).exists
  change G.polar x=0 at hx
  rw [hx,norm_zero] at hxunit
  norm_num at hxunit

end
end R136

end

/-! ## R136.SignedCcMeasure -/

@[expose] public section
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap CompactlySupported CompactlySupportedContinuousMap
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1500000

lemma positive_rieszMeasure_univ_le {d:ℕ} (P:C_c(BVSpace d,ℝ)→ₗ[ℝ] ℝ)
    (hP:∀ f,0≤ f→0≤ P f) {C:ℝ} (hBound:∀ f:C_c(BVSpace d,ℝ),(∀ x,0≤ f x ∧ f x≤1)→P f≤ C):
    RealRMK.rieszMeasure (PositiveLinearMap.mk₀ P hP) univ≤ ENNReal.ofReal C:=by
  let μ:=RealRMK.rieszMeasure (PositiveLinearMap.mk₀ P hP)
  change μ univ≤_
  haveI:Measure.Regular μ:=by unfold μ RealRMK.rieszMeasure;infer_instance
  rw [isOpen_univ.measure_eq_iSup_isCompact μ]
  refine iSup_le (fun K=>iSup_le (fun hKU=>iSup_le (fun hK=>?_)))
  obtain ⟨f,hf,hfc,hfs,hf01,hf1⟩:=compact_smooth_cutoff hK isOpen_univ hKU
  let g:C_c(BVSpace d,ℝ):=⟨⟨f,hf.continuous⟩,hfc⟩
  exact (RealRMK.rieszMeasure_le_of_eq_one (PositiveLinearMap.mk₀ P hP) (f:=g) (fun x=>(hf01 x).1) hK hf1).trans
    (ENNReal.ofReal_le_ofReal (hBound g hf01))

/-- A bounded signed compact-test functional is actually represented by the
difference of two finite positive regular Borel measures. -/
theorem signedCc_measure_representation {d:ℕ} (L:C_c(BVSpace d,ℝ)→ₗ[ℝ] ℝ)
    {C:ℝ} (hC:0≤ C) (hL:CcSupBound L C):
    ∃ μp μm:Measure (BVSpace d),μp univ≤ ENNReal.ofReal C ∧ μm univ≤ ENNReal.ofReal (2*C) ∧
      ∀ f:C_c(BVSpace d,ℝ),L f=(∫ x,f x ∂μp)-(∫ x,f x ∂μm):=by
  let P:=CcPositivePart L hL
  let N:=P-L
  have hp:∀ f,0≤ f→0≤ P f:=CcPositivePart_pos L hL
  have hn:∀ f,0≤ f→0≤ N f:=CcNegativePart_pos L hL
  let μp:=RealRMK.rieszMeasure (PositiveLinearMap.mk₀ P hp)
  let μm:=RealRMK.rieszMeasure (PositiveLinearMap.mk₀ N hn)
  have hpb(f:C_c(BVSpace d,ℝ)) (h01:∀ x,0≤ f x ∧ f x≤1):P f≤ C:=by
    change CcPositivePart L hL f≤ C
    rw [CcPositivePart_eq_aux L hL (show 0≤ f from fun x=>(h01 x).1)]
    simpa only [mul_one] using CcPositiveAux_bound L hL (show 0≤ f from fun x=>(h01 x).1) zero_le_one (fun x=>(h01 x).2)
  have hnb(f:C_c(BVSpace d,ℝ)) (h01:∀ x,0≤ f x ∧ f x≤1):N f≤2*C:=by
    change P f-L f≤2*C
    have H:=hL f 1 zero_le_one (fun x=>by rw [abs_of_nonneg (h01 x).1];exact (h01 x).2)
    rw [mul_one] at H
    linarith [hpb f h01,neg_abs_le (L f)]
  refine ⟨μp,μm,positive_rieszMeasure_univ_le P hp hpb,positive_rieszMeasure_univ_le N hn hnb,?_⟩
  intro f
  rw [RealRMK.integral_rieszMeasure (PositiveLinearMap.mk₀ P hp),RealRMK.integral_rieszMeasure (PositiveLinearMap.mk₀ N hn)]
  change L f=P f-(P f-L f)
  ring

end
end R136

end

/-! ## R136.BVDensityPolar -/

@[expose] public section
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1600000

def vectorDensity {d:ℕ} (μ:Measure (BVSpace d)) (F:BVSpace d→BVSpace d):Measure (BVSpace d):=
  μ.withDensity (fun x=>ENNReal.ofReal ‖F x‖)

def unitVectorOf {d:ℕ} (F:BVSpace d→BVSpace d) (x:BVSpace d):BVSpace d:=
  ‖F x‖⁻¹ • F x

lemma vectorDensity_finite {d:ℕ} {μ:Measure (BVSpace d)} {F:BVSpace d→BVSpace d}
    (hF:Integrable F μ):vectorDensity μ F univ < ⊤:=by
  rw [vectorDensity,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
  have H:=hF.2
  exact (hasFiniteIntegral_iff_norm F).mp H

lemma unitVectorOf_measurable {d:ℕ} {F:BVSpace d→BVSpace d} (hF:Measurable F):Measurable (unitVectorOf F):=
  hF.norm.inv.smul hF

lemma unitVectorOf_unit {d:ℕ} {μ:Measure (BVSpace d)} {F:BVSpace d→BVSpace d} (hF:Measurable F):
    ∀ᵐ x ∂vectorDensity μ F,‖unitVectorOf F x‖=1:=by
  unfold vectorDensity
  rw [ae_withDensity_iff hF.norm.ennreal_ofReal]
  apply Eventually.of_forall
  intro x hx
  have hn:‖F x‖≠0:=by intro h;apply hx;simp [h]
  rw [unitVectorOf,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),inv_mul_cancel₀ hn]

lemma norm_smul_unitVectorOf {d:ℕ} (F:BVSpace d→BVSpace d) (x:BVSpace d):
    ‖F x‖ • unitVectorOf F x=F x:=by
  by_cases hx:F x=0
  · simp [unitVectorOf,hx]
  · rw [unitVectorOf,smul_smul,mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx),one_smul]

lemma vectorDensity_test {d:ℕ} {μ:Measure (BVSpace d)} {F:BVSpace d→BVSpace d}
    (hF:Measurable F) (φ:BVSpace d→ℝ) (v:BVSpace d):
    (∫ x,φ x*@inner ℝ _ _ (unitVectorOf F x) v ∂vectorDensity μ F) =
      ∫ x,φ x*@inner ℝ _ _ (F x) v ∂μ:=by
  unfold vectorDensity
  rw [integral_withDensity_eq_integral_toReal_smul hF.norm.ennreal_ofReal (Eventually.of_forall fun x=>ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro x
  change (ENNReal.ofReal ‖F x‖).toReal • (φ x*@inner ℝ _ _ (unitVectorOf F x) v)=φ x*@inner ℝ _ _ (F x) v
  rw [ENNReal.toReal_ofReal (norm_nonneg _),smul_eq_mul,mul_left_comm,
    ←real_inner_smul_left,norm_smul_unitVectorOf]

/-- Convert an actual finite reference-measure vector density satisfying
the distributional test identity to the canonical unit polar certificate. -/
def densityPolar {d:ℕ} {u:BVSpace d→ℝ} (μ:Measure (BVSpace d))
    (F:BVSpace d→BVSpace d) (hF:Measurable F) (hI:Integrable F μ)
    (hIBP:∀ (φ:BVSpace d→ℝ),ContDiff ℝ ((⊤:ℕ∞):WithTop ℕ∞) φ→HasCompactSupport φ→
      ∀ v:BVSpace d,-(∫ x,u x*fderiv ℝ φ x v ∂volume)=∫ x,φ x*@inner ℝ _ _ (F x) v ∂μ):
    PolarGradient univ u where
  mass:=vectorDensity μ F
  finite:=vectorDensity_finite hI
  supported:=by simp
  polar:=unitVectorOf F
  polar_measurable:=unitVectorOf_measurable hF
  polar_unit:=unitVectorOf_unit hF
  ibp:=by intro φ hφ hK hs v;rw [vectorDensity_test hF];exact hIBP φ hφ hK v

lemma vectorDensity_zero_ae {d:ℕ} {μ:Measure (BVSpace d)} {F:BVSpace d→BVSpace d}
    (hF:Measurable F) {A:Set (BVSpace d)} (hA:MeasurableSet A)
    (h0:vectorDensity μ F A=0):∀ᵐ x ∂μ.restrict A,F x=0:=by
  rw [vectorDensity,withDensity_apply _ hA,lintegral_eq_zero_iff hF.norm.ennreal_ofReal] at h0
  filter_upwards [h0] with x hx
  have H:‖F x‖ ≤ 0:=ENNReal.ofReal_eq_zero.mp hx
  exact norm_eq_zero.mp (le_antisymm H (norm_nonneg _))

end
end R136

end

/-! ## R136.BVGradientFromSup -/

@[expose] public section
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap CompactlySupported
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 2000000

lemma finite_rn_toReal_integrable {X:Type*} [MeasurableSpace X] (μ ν:Measure X) [IsFiniteMeasure μ]:
    Integrable (fun x=>(μ.rnDeriv ν x).toReal) ν:=by
  simpa only [integrableOn_univ] using (Measure.integrableOn_toReal_rnDeriv (ν:=ν) (s:=univ) (measure_ne_top μ univ))

lemma finite_rn_test {X:Type*} [MeasurableSpace X] (μ ν:Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (ha:μ≪ν) (φ:X→ℝ):
    (∫ x,φ x*(μ.rnDeriv ν x).toReal ∂ν)=∫ x,φ x ∂μ:=by
  have H:=integral_rnDeriv_smul ha (f:=φ)
  simpa only [smul_eq_mul,mul_comm] using H

/-- A true multidimensional distributional BV existence/closedness receiver.
Coordinate tests bounded by C_i times the global sup norm yield an actual
finite polar gradient, with total variation at most 3 Σ_i C_i. Hahn–Banach,
Jordan decomposition on C_c, Riesz–Markov and actual RN densities are proved
or imported theorems, not assumptions about the input derivative. -/
theorem actualGradient_of_sup_actions {d:ℕ} (u:BVSpace d→ℝ) (hu:LocallyIntegrable u volume)
    (C:Fin d→ℝ) (hC:∀ i,0≤ C i)
    (hBound:∀ (i:Fin d) (φ:BVTestSpace d) (B:ℝ),0≤ B→(∀ x,|φ.1 x|≤ B)→
      ‖BVTestAction u hu (EuclideanSpace.single i 1) φ‖≤ C i*B):
    ∃ G:PolarGradient univ u,G.mass univ≤∑ i:Fin d,ENNReal.ofReal (3*C i):=by
  have H(i:Fin d):∃ μp μm:Measure (BVSpace d),μp univ≤ ENNReal.ofReal (C i) ∧ μm univ≤ ENNReal.ofReal (2*C i) ∧
      ∀ φ:BVTestSpace d,BVTestAction u hu (EuclideanSpace.single i 1) φ=
        (∫ x,φ.1 x ∂μp)-(∫ x,φ.1 x ∂μm):=by
    obtain ⟨L,hL,hA⟩:=BVTestAction_sup_extension u hu (EuclideanSpace.single i 1) (hC i) (hBound i)
    obtain ⟨μp,μm,hp,hm,hr⟩:=signedCc_measure_representation L (hC i) hL
    refine ⟨μp,μm,hp,hm,?_⟩
    intro φ
    rw [←hA φ,hr]
    rfl
  choose p m hp hm hpm using H
  letI(i:Fin d):IsFiniteMeasure (p i):=⟨(hp i).trans_lt ENNReal.ofReal_lt_top⟩
  letI(i:Fin d):IsFiniteMeasure (m i):=⟨(hm i).trans_lt ENNReal.ofReal_lt_top⟩
  let ν:=Measure.sum (fun i:Fin d=>p i+m i)
  haveI:IsFiniteMeasure ν:=by unfold ν;infer_instance
  have hpa(i:Fin d):p i≪ν:=Measure.absolutelyContinuous_of_le ((Measure.le_add_right le_rfl).trans (Measure.le_sum (fun k : Fin d => p k+m k) i))
  have hma(i:Fin d):m i≪ν:=Measure.absolutelyContinuous_of_le ((Measure.le_add_left le_rfl).trans (Measure.le_sum (fun k : Fin d => p k+m k) i))
  let f(i:Fin d):BVSpace d→ℝ:=fun x=>( (p i).rnDeriv ν x).toReal-((m i).rnDeriv ν x).toReal
  have hfm(i:Fin d):Measurable (f i):=
    (Measure.measurable_rnDeriv _ _).ennreal_toReal.sub (Measure.measurable_rnDeriv _ _).ennreal_toReal
  have hfi(i:Fin d):Integrable (f i) ν:=(finite_rn_toReal_integrable (p i) ν).sub (finite_rn_toReal_integrable (m i) ν)
  let V:=fun x:BVSpace d=>∑ i:Fin d,f i x • EuclideanSpace.single i (1:ℝ)
  have hVm:Measurable V:=Finset.measurable_sum _ (fun i _=>(hfm i).smul measurable_const)
  have hVi:Integrable V ν:=integrable_finsetSum _ (fun i _=>(hfi i).smul_const _)
  have hDeriv:∀ (φ:BVSpace d→ℝ),ContDiff ℝ ((⊤:ℕ∞):WithTop ℕ∞) φ→HasCompactSupport φ→
      ∀ v:BVSpace d,-(∫ x,u x*fderiv ℝ φ x v)=∫ x,φ x*@inner ℝ _ _ (V x) v ∂ν:=by
    intro φ hφ hφK v
    let ψ:BVTestSpace d:=⟨φ,hφ,hφK⟩
    have hv:v=∑ i:Fin d,v i • EuclideanSpace.single i (1:ℝ):=by
      simpa only [EuclideanSpace.basisFun_repr,EuclideanSpace.basisFun_apply] using ((EuclideanSpace.basisFun (Fin d) ℝ).sum_repr v).symm
    obtain ⟨B,hB⟩:=hφK.exists_bound_of_continuous hφ.continuous
    have hId(i:Fin d):-(∫ x,u x*fderiv ℝ φ x (EuclideanSpace.single i 1))=
        ∫ x,φ x*f i x ∂ν:=by
      have H:=hpm i ψ
      change -(∫ x,u x*fderiv ℝ φ x (EuclideanSpace.single i 1))=
        (∫ x,φ x ∂p i)-(∫ x,φ x ∂m i) at H
      rw [H]
      unfold f
      simp_rw [mul_sub]
      rw [integral_sub ((finite_rn_toReal_integrable (p i) ν).bdd_mul (c:=B) hφ.continuous.aestronglyMeasurable (Filter.Eventually.of_forall (hB)))
        ((finite_rn_toReal_integrable (m i) ν).bdd_mul (c:=B) hφ.continuous.aestronglyMeasurable (Filter.Eventually.of_forall (hB))),
        finite_rn_test (p i) ν (hpa i),finite_rn_test (m i) ν (hma i)]
    have hT(i:Fin d):Integrable (fun x=>φ x*f i x) ν:=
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
      _ = ∑ i:Fin d,v i*(∫ x,φ x*f i x ∂ν) := by simp_rw [hId]
      _ = ∫ x,∑ i:Fin d,v i*(φ x*f i x) ∂ν:=by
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
  refine ⟨densityPolar ν V hVm hVi hDeriv,?_⟩
  change vectorDensity ν V univ≤_
  rw [vectorDensity,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
  calc
    _ ≤ ∫⁻ x,∑ i:Fin d,((p i).rnDeriv ν x+(m i).rnDeriv ν x) ∂ν:=by
      apply lintegral_mono
      intro x
      have hn:‖V x‖≤∑ i:Fin d,(((p i).rnDeriv ν x).toReal+((m i).rnDeriv ν x).toReal):=by
        unfold V
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi=>?_)
        rw [norm_smul,PiLp.norm_single,norm_one,mul_one,Real.norm_eq_abs]
        unfold f
        rw [sub_eq_add_neg]
        have H:=abs_add_le (((p i).rnDeriv ν x).toReal) (-((m i).rnDeriv ν x).toReal)
        rwa [abs_of_nonneg ENNReal.toReal_nonneg,abs_neg,abs_of_nonneg ENNReal.toReal_nonneg] at H
      refine (ENNReal.ofReal_le_ofReal hn).trans ?_
      rw [ENNReal.ofReal_sum_of_nonneg (fun i _=>add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)]
      apply Finset.sum_le_sum
      intro i hi
      rw [ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg]
      exact add_le_add ENNReal.ofReal_toReal_le ENNReal.ofReal_toReal_le
    _ = ∑ i:Fin d,(p i univ+m i univ):=by
      rw [lintegral_finsetSum _ (f:=fun i x => (p i).rnDeriv ν x+(m i).rnDeriv ν x) (fun i _=>(Measure.measurable_rnDeriv _ _).add (Measure.measurable_rnDeriv _ _))]
      apply Finset.sum_congr rfl
      intro i hi
      rw [lintegral_add_left (Measure.measurable_rnDeriv _ _)]
      letI : (p i).HaveLebesgueDecomposition ν := Measure.haveLebesgueDecomposition_of_finiteMeasure
      letI : (m i).HaveLebesgueDecomposition ν := Measure.haveLebesgueDecomposition_of_finiteMeasure
      have hpI : (∫⁻ x, (p i).rnDeriv ν x ∂ν) = p i univ := Measure.lintegral_rnDeriv (hpa i)
      have hmI : (∫⁻ x, (m i).rnDeriv ν x ∂ν) = m i univ := Measure.lintegral_rnDeriv (hma i)
      rw [hpI,hmI]
    _ ≤ ∑ i:Fin d,ENNReal.ofReal (3*C i):=by
      apply Finset.sum_le_sum
      intro i hi
      have H:=add_le_add (hp i) (hm i)
      rw [←ENNReal.ofReal_add (hC i) (mul_nonneg (by norm_num) (hC i)),show C i+2*C i=3*C i by ring] at H
      exact H

end
end R136

end

/-! ## R136.BVLevelSets -/

@[expose] public section
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1800000

def superlevelIndicator {d:ℕ} (u:BVSpace d→ℝ) (t:ℝ) (x:BVSpace d):ℝ:=if t< u x then 1 else 0

lemma layerApprox_tends {d:ℕ} {u:BVSpace d→ℝ} {x:BVSpace d} {t:ℝ}
    (h:Tendsto (fun n=>mollification u n x) atTop (𝓝 (u x))) (hne:u x≠t):
    Tendsto (fun n=>layerApprox u n t x) atTop (𝓝 (superlevelIndicator u t x)):=by
  rcases lt_or_gt_of_ne hne with hl|hl
  · rw [superlevelIndicator,if_neg (not_lt_of_ge hl.le)]
    apply tendsto_const_nhds.congr'
    filter_upwards [h.eventually (Iio_mem_nhds hl)] with n hn
    exact (layerRamp_zero_left (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hn.le) (layerScale_pos n).le)).symm
  · rw [superlevelIndicator,if_pos hl]
    apply tendsto_const_nhds.congr'
    have H:Tendsto (fun n=>t+2*layerScale n) atTop (𝓝 t):=by
      simpa using (tendsto_const_nhds (x:=t)).add ((tendsto_const_nhds (x:=(2:ℝ))).mul layerScale_tends)
    filter_upwards [H.eventually_lt h hl] with n hn
    exact (layerRamp_one_right ((le_div_iff₀ (layerScale_pos n)).mpr (by linarith))).symm

lemma ae_superlevel_nonatom {d:ℕ} {u:BVSpace d→ℝ} (hm:AEMeasurable u volume):
    ∀ᵐ t:ℝ ∂volume,∀ᵐ x:BVSpace d ∂volume,u x≠t:=by
  let U:=hm.mk u
  have hU:Measurable U:=hm.measurable_mk
  have H:∀ᵐ x:BVSpace d ∂volume,∀ᵐ t:ℝ ∂volume,U x≠t:=by
    apply Eventually.of_forall
    intro x
    rw [ae_iff]
    simp
  have H':∀ᵐ t:ℝ ∂volume,∀ᵐ x:BVSpace d ∂volume,U x≠t:=
    (ae_ae_comm (μ:=(volume:Measure (BVSpace d))) (ν:=(volume:Measure ℝ))
      ((measurableSet_eq_fun (hU.comp measurable_fst) measurable_snd).compl)).mp H
  filter_upwards [H'] with t ht
  filter_upwards [ht,hm.ae_eq_mk] with x hx he
  rw [he]
  exact hx

lemma superlevelIndicator_locallyIntegrable {d:ℕ} {u:BVSpace d→ℝ}
    (hu:LocallyIntegrable u volume) (t:ℝ):LocallyIntegrable (superlevelIndicator u t) volume:=by
  have hm:AEMeasurable (superlevelIndicator u t) volume:=by
    have H:AEMeasurable (({x|t< u x}:Set (BVSpace d)).indicator (fun _=>(1:ℝ))) volume:=
      aemeasurable_const.indicator₀ (nullMeasurableSet_lt aemeasurable_const hu.aestronglyMeasurable.aemeasurable)
    exact H
  apply (locallyIntegrable_const (1:ℝ)).mono hm.aestronglyMeasurable
  exact Eventually.of_forall (fun x=>by unfold superlevelIndicator;split_ifs <;> simp)

lemma layerApprox_test_tends {d:ℕ} {u:BVSpace d→ℝ} (hu:LocallyIntegrable u volume)
    {t:ℝ} (ht:∀ᵐ x ∂volume,u x≠t) (φ:BVSpace d→ℝ)
    (hφ:ContDiff ℝ ((⊤:ℕ∞):WithTop ℕ∞) φ) (hK:HasCompactSupport φ) (v:BVSpace d):
    Tendsto (fun n=>∫ x,layerApprox u n t x*fderiv ℝ φ x v) atTop
      (𝓝 (∫ x,superlevelIndicator u t x*fderiv ℝ φ x v)):=by
  have hDerivI:Integrable (fun x=>fderiv ℝ φ x v) volume:=
    ((hφ.continuous_fderiv (by norm_num)).clm_apply continuous_const).integrable_of_hasCompactSupport (hK.fderiv_apply ℝ v)
  apply tendsto_integral_filter_of_dominated_convergence (fun x=>‖fderiv ℝ φ x v‖)
  · exact Eventually.of_forall fun n=>(layerApprox_smooth hu n t).continuous.aestronglyMeasurable.mul hDerivI.aestronglyMeasurable
  · apply Eventually.of_forall
    intro n
    apply Eventually.of_forall
    intro x
    change ‖layerApprox u n t x*fderiv ℝ φ x v‖≤‖fderiv ℝ φ x v‖
    rw [norm_mul]
    unfold layerApprox
    rw [Real.norm_of_nonneg (layerRamp_bounds _).1]
    exact (mul_le_mul_of_nonneg_right (layerRamp_bounds _).2 (norm_nonneg _)).trans_eq (one_mul _)
  · exact hDerivI.norm
  · filter_upwards [mollification_ae_tends hu,ht] with x hx hxt
    exact (layerApprox_tends hx hxt).mul_const _

lemma layerEnergy_liminf_finite_ae {d:ℕ} {u:BVSpace d→ℝ} (hu:LocallyIntegrable u volume)
    (G:PolarGradient univ u):∀ᵐ t:ℝ ∂volume,liminf (fun n=>layerEnergy u n t) atTop<⊤:=by
  have H:(∫⁻ t:ℝ,liminf (fun n=>layerEnergy u n t) atTop)≤2*G.mass univ:=
    (lintegral_liminf_le (layerEnergy_measurable hu)).trans
      (liminf_le_of_frequently_le' (Eventually.of_forall (layerEnergy_integral_bound hu G)).frequently)
  exact ae_lt_top (Measurable.liminf (layerEnergy_measurable hu)) (H.trans_lt (ENNReal.mul_lt_top (by norm_num) G.finite)).ne

lemma layerApprox_energy_integrable {d:ℕ} {u:BVSpace d→ℝ} (hu:LocallyIntegrable u volume)
    (G:PolarGradient univ u) (n:ℕ) (t:ℝ):
    Integrable (fun x=>‖fderiv ℝ (layerApprox u n t) x‖) volume:=
  ⟨((layerApprox_smooth hu n t).continuous_fderiv (by norm_num)).norm.aestronglyMeasurable,
    (hasFiniteIntegral_iff_norm _).mpr (by
      simp_rw [Real.norm_of_nonneg (norm_nonneg _),layerApprox_deriv_energy hu]
      exact layerEnergy_finite hu G n t)⟩

/-- Almost every true superlevel set of a finite BV derivative has finite
perimeter, constructed through smooth layer ramps, actual Fatou and genuine
signed Riesz-Markov BV closedness. No coarea equality is assumed. -/
theorem actualBV_superlevel_perimeter_ae {d:ℕ} {u:BVSpace d→ℝ}
    (hu:LocallyIntegrable u volume) (G:PolarGradient univ u):
    ∀ᵐ t:ℝ ∂volume,Nonempty (PolarGradient univ (superlevelIndicator u t)):=by
  filter_upwards [layerEnergy_liminf_finite_ae hu G,ae_superlevel_nonatom hu.aestronglyMeasurable.aemeasurable] with t ht htn
  let E:=liminf (fun n=>layerEnergy u n t) atTop
  let C:=E.toReal+1
  have hC:0≤ C:=by unfold C;positivity
  have hlt:E< ENNReal.ofReal C:=by
    have HH:ENNReal.ofReal C=E+1:=by
      unfold C
      rw [ENNReal.ofReal_add ENNReal.toReal_nonneg zero_le_one,ENNReal.ofReal_toReal ht.ne,ENNReal.ofReal_one]
    rw [HH]
    exact ENNReal.lt_add_right ht.ne one_ne_zero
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
  exact ⟨H⟩

end
end R136

end

/-! ## R136.BVIndicatorMean -/

@[expose] public section
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1500000

def setIndicator {d:ℕ} (E:Set (BVSpace d)):BVSpace d→ℝ:=E.indicator (fun _=>1)
lemma setIndicator_bounds {d:ℕ} (E:Set (BVSpace d)) (x:BVSpace d):
    0 ≤ setIndicator E x ∧ setIndicator E x ≤ 1:=by
  unfold setIndicator
  by_cases hx:x∈E <;> simp [hx]
lemma setIndicator_localIntegrable {d:ℕ} {E:Set (BVSpace d)} (hE:MeasurableSet E):
    LocallyIntegrable (setIndicator E) volume:=
  (locallyIntegrable_const (1:ℝ)).mono ((measurable_const.indicator hE).aestronglyMeasurable)
    (Eventually.of_forall (fun x=>by rw [Real.norm_of_nonneg (setIndicator_bounds E x).1,norm_one];exact (setIndicator_bounds E x).2))

lemma setIndicator_mean_bounds {d:ℕ} {E:Set (BVSpace d)} (hE:MeasurableSet E) (x:BVSpace d)
    {r:ℝ} (hr:0< r):0≤ realBallMean (setIndicator E) x r ∧ realBallMean (setIndicator E) x r ≤ 1:=by
  let μ:=volume.restrict (ball x r)
  let V:ℝ:= (volume (ball x r)).toReal
  have hV:0< V:=ENNReal.toReal_pos (measure_ball_pos volume x hr).ne' measure_ball_lt_top.ne
  haveI:IsFiniteMeasure μ:=⟨by unfold μ;rw [Measure.restrict_apply_univ];exact measure_ball_lt_top⟩
  have hI:Integrable (setIndicator E) μ:=localIntegrable_ball (setIndicator_localIntegrable hE) x r
  have hUpper:∫ y,setIndicator E y ∂μ ≤ V:=by
    calc
      _ ≤ ∫ _y:BVSpace d,(1:ℝ) ∂μ:=integral_mono hI (integrable_const _) (fun y=>(setIndicator_bounds E y).2)
      _=V:=by rw [integral_const,smul_eq_mul,mul_one,Measure.real_def,Measure.restrict_apply_univ]
  have hLower:0≤∫ y,setIndicator E y ∂μ:=integral_nonneg (fun y=>(setIndicator_bounds E y).1)
  unfold realBallMean
  change 0≤ V⁻¹*(∫ y,setIndicator E y ∂μ) ∧ V⁻¹*(∫ y,setIndicator E y ∂μ)≤1
  exact ⟨mul_nonneg (inv_nonneg.mpr hV.le) hLower,(mul_le_mul_of_nonneg_left hUpper (inv_nonneg.mpr hV.le)).trans_eq (inv_mul_cancel₀ hV.ne')⟩

lemma setIndicator_dev_identity {d:ℕ} {E:Set (BVSpace d)} (hE:MeasurableSet E) (x:BVSpace d)
    {r:ℝ} (hr:0< r):
    let p:=realBallMean (setIndicator E) x r
    (∫⁻ y in ball x r,ENNReal.ofReal |setIndicator E y-p|)=ENNReal.ofReal
      (2*p*(1-p)*(volume (ball x r)).toReal):=by
  let p:=realBallMean (setIndicator E) x r
  let μ:=volume.restrict (ball x r)
  let V:ℝ:=(volume (ball x r)).toReal
  have hV:0< V:=ENNReal.toReal_pos (measure_ball_pos volume x hr).ne' measure_ball_lt_top.ne
  haveI:IsFiniteMeasure μ:=⟨by unfold μ;rw [Measure.restrict_apply_univ];exact measure_ball_lt_top⟩
  have hp0:0≤ p:=(setIndicator_mean_bounds hE x hr).1
  have hp1:p≤1:=(setIndicator_mean_bounds hE x hr).2
  have hI:Integrable (setIndicator E) μ:=localIntegrable_ball (setIndicator_localIntegrable hE) x r
  have hE':Integrable (fun y=>|setIndicator E y-p|) μ:=(hI.sub (integrable_const _)).abs
  change (∫⁻ y,ENNReal.ofReal |setIndicator E y-p| ∂μ)=ENNReal.ofReal (2*p*(1-p)*V)
  rw [←ofReal_integral_eq_lintegral_ofReal hE' (Eventually.of_forall fun _=>abs_nonneg _)]
  congr 1
  have hLin(y:BVSpace d):|setIndicator E y-p|=p+(1-2*p)*setIndicator E y:=by
    unfold setIndicator
    by_cases hy:y∈E
    · rw [indicator_of_mem hy,abs_of_nonneg (by linarith:0≤(1:ℝ)-p)]
      ring
    · rw [indicator_of_notMem hy,_root_.zero_sub,abs_neg,abs_of_nonneg hp0]
      ring
  simp_rw [hLin]
  rw [integral_add (integrable_const _) (hI.const_mul _),integral_const,smul_eq_mul,Measure.real_def,Measure.restrict_apply_univ,integral_const_mul]
  have hInt:∫ y,setIndicator E y ∂μ=p*V:=by
    unfold p realBallMean
    change (∫ y,setIndicator E y ∂μ)=V⁻¹*(∫ y,setIndicator E y ∂μ)*V
    field_simp [hV.ne']
  rw [hInt]
  ring

/-- A quantitative density-midpoint forces positive codimension-one
variation density at the doubled ball, using true BV Poincaré. -/
theorem setIndicator_density_midpoint {n:ℕ} {E:Set (BVSpace (n+1))} (hE:MeasurableSet E)
    (G:PolarGradient univ (setIndicator E)) (x:BVSpace (n+1))
    {r δ:ℝ} (hr:0< r) (hδ:0<δ)
    (hmid:δ≤ realBallMean (setIndicator E) x r*(1-realBallMean (setIndicator E) x r)):
    ENNReal.ofReal (δ*(unitVolume (n+1)).toReal/((2:ℝ)^(n+1)*2^n))*(ENNReal.ofReal (2*r))^n ≤
      G.mass (ball x (2*r)):=by
  letI:IsFiniteMeasure G.mass:=⟨G.finite⟩
  let p:=realBallMean (setIndicator E) x r
  let V:ℝ:=(unitVolume (n+1)).toReal
  have hV:0< V:=ENNReal.toReal_pos (unitVolume_pos _).ne' (unitVolume_ne_top _)
  have H:=bv_poincare_ball (setIndicator_localIntegrable hE) G x hr (show r<2*r by linarith)
  rw [setIndicator_dev_identity hE x hr] at H
  have htop:(2:ℝ≥0∞)^(n+1)*ENNReal.ofReal (2*r)*G.mass (ball x (2*r))<⊤:=
    ENNReal.mul_lt_top (ENNReal.mul_lt_top (ENNReal.pow_lt_top (by norm_num)) ENNReal.ofReal_lt_top) (measure_lt_top _ _)
  have Hreal:=ENNReal.toReal_mono htop.ne H
  rw [ENNReal.toReal_ofReal (by
      exact mul_nonneg (mul_nonneg (mul_nonneg zero_le_two (setIndicator_mean_bounds hE x hr).1)
        (sub_nonneg.mpr (setIndicator_mean_bounds hE x hr).2)) ENNReal.toReal_nonneg),
    ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_ofNat,volume_ball_scale x hr,ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity)] at Hreal
  change 2*p*(1-p)*(r^(n+1)*V)≤(2:ℝ)^(n+1)*(2*r)*(G.mass (ball x (2*r))).toReal at Hreal
  have H1:δ*V*r^n ≤ (2:ℝ)^(n+1)*(G.mass (ball x (2*r))).toReal:=by
    apply le_of_mul_le_mul_left ?_ (show 0<2*r by positivity)
    have HH:=mul_le_mul_of_nonneg_right hmid (show 0 ≤ (2*r)*(V*r^n) by positivity)
    rw [pow_succ] at Hreal
    nlinarith [HH]
  have H2:(δ*V/((2:ℝ)^(n+1)*2^n))*(2*r)^n≤(G.mass (ball x (2*r))).toReal:=by
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity:0<((2:ℝ)^(n+1)*2^n)),mul_pow]
    calc
      _ = δ*V*r^n*2^n:=by ring
      _ ≤ (2:ℝ)^(n+1)*(G.mass (ball x (2*r))).toReal*2^n:=
        mul_le_mul_of_nonneg_right H1 (by positivity)
      _ = _ := by ring
  rw [←ENNReal.ofReal_pow (by positivity),←ENNReal.ofReal_mul (by positivity)]
  exact (ENNReal.ofReal_le_ofReal H2).trans ENNReal.ofReal_toReal_le

end
end R136

end

/-! ## R136.DensityEndpoint -/

@[expose] public section
namespace R136
open Set Metric Filter Real
open scoped Topology Classical
noncomputable section
set_option maxHeartbeats 1200000

/-- A continuous [0,1]-valued function of a positive radius with variance
vanishing at zero has exactly one limiting endpoint. -/
theorem continuous_density_endpoint {p:ℝ→ℝ} (hp:ContinuousOn p (Ioi 0))
    (hB:∀ r:ℝ,0 < r → 0≤ p r ∧ p r≤1)
    (hVar:Tendsto (fun r=>p r*(1-p r)) (𝓝[>] (0:ℝ)) (𝓝 0)):
    Tendsto p (𝓝[>] (0:ℝ)) (𝓝 0) ∨ Tendsto p (𝓝[>] (0:ℝ)) (𝓝 1):=by
  have hE:∀ᶠ r:ℝ in 𝓝[>] (0:ℝ),p r*(1-p r)<1/16:=hVar.eventually (Iio_mem_nhds (by norm_num))
  rw [eventually_nhdsWithin_iff] at hE
  obtain ⟨R,hR,hsmall⟩:=Metric.mem_nhds_iff.mp hE
  have hsmall'(r:ℝ) (hr:0< r) (hrR:r< R):p r < 1/4 ∨ 3/4 < p r:=by
    have H:=hsmall (show r∈ball 0 R from by simpa [Real.dist_eq,abs_of_pos hr] using hrR) hr
    by_contra hh
    push_neg at hh
    have H1:0≤ p r-1/4:=sub_nonneg.mpr hh.1
    have H2:0≤3/4-p r:=sub_nonneg.mpr hh.2
    nlinarith [mul_nonneg H1 H2]
  let r0:=R/2
  have h0:0< r0:=by unfold r0;positivity
  have h0R:r0< R:=by unfold r0;linarith
  rcases hsmall' r0 h0 h0R with hl|hu
  · left
    have Hside:∀ r:ℝ,0 < r → r < R → p r < 1/4:=by
      intro r hr hrR
      rcases hsmall' r hr hrR with h|h
      · exact h
      · exfalso
        have Hc:ContinuousOn p (Ioo 0 R):=hp.mono (fun x hx=>hx.1)
        have HH:=isPreconnected_Ioo.intermediate_value (show r0∈Ioo 0 R from ⟨h0,h0R⟩)
          (show r∈Ioo 0 R from ⟨hr,hrR⟩) Hc
        obtain ⟨s,hs,hps⟩:=HH (show (1/2:ℝ)∈Icc (p r0) (p r) from ⟨by linarith,by linarith⟩)
        rcases hsmall' s hs.1 hs.2 with h'|h' <;> linarith
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (h:=fun r=>2*(p r*(1-p r)))
      (by simpa using (tendsto_const_nhds (x:=(2:ℝ))).mul hVar)
    · filter_upwards [self_mem_nhdsWithin] with r hr
      exact (hB r hr).1
    · filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hR)] with r hr hrR
      have H:=Hside r hr hrR
      nlinarith [mul_nonneg (hB r hr).1 (show 0≤1/2-p r by linarith)]
  · right
    have Hside:∀ r:ℝ,0 < r → r < R → 3/4 < p r:=by
      intro r hr hrR
      rcases hsmall' r hr hrR with h|h
      · exfalso
        have Hc:ContinuousOn p (Ioo 0 R):=hp.mono (fun x hx=>hx.1)
        have HH:=isPreconnected_Ioo.intermediate_value (show r∈Ioo 0 R from ⟨hr,hrR⟩)
          (show r0∈Ioo 0 R from ⟨h0,h0R⟩) Hc
        obtain ⟨s,hs,hps⟩:=HH (show (1/2:ℝ)∈Icc (p r) (p r0) from ⟨by linarith,by linarith⟩)
        rcases hsmall' s hs.1 hs.2 with h'|h' <;> linarith
      · exact h
    have H:Tendsto (fun r=>1-p r) (𝓝[>] (0:ℝ)) (𝓝 0):=by
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (h:=fun r=>2*(p r*(1-p r)))
        (by simpa using (tendsto_const_nhds (x:=(2:ℝ))).mul hVar)
      · filter_upwards [self_mem_nhdsWithin] with r hr
        exact sub_nonneg.mpr (hB r hr).2
      · filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hR)] with r hr hrR
        have H:=Hside r hr hrR
        nlinarith [mul_nonneg (sub_nonneg.mpr (hB r hr).2) (show 0≤ p r-1/2 by linarith)]
    simpa using (tendsto_const_nhds (x:=(1:ℝ))).sub H

end
end R136

end
