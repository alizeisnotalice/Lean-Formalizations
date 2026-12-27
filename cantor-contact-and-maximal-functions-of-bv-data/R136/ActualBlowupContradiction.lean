module

public import R136.ActualWeakType
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.Topology.Instances.EReal.Lemmas
public import Mathlib.Topology.Order.LeftRightLim
public import Mathlib

/-! ## R136.StepGeometry -/

@[expose] public section
namespace R136
open MeasureTheory Set Metric Filter Real
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 250000

def highHalf {d:ℕ} (x e:X d):Set (X d):={y|0<@inner ℝ _ _ (y-x) e}
def capSet {d:ℕ} (β:ℝ) (e:X d):Set (X d):=ball 0 1∩{z| -β<@inner ℝ _ _ z e}
def capRate {d:ℕ} (β:ℝ) (e:X d):ℝ≥0∞:=volume (capSet β e)/unitVolume d

def stepData {d:ℕ} (a b:ℝ≥0∞) (x e:X d) (y:X d):ℝ≥0∞:=
  a+(b-a)*(highHalf x e).indicator (fun _=>1) y

lemma measurableSet_highHalf {d:ℕ} (x e:X d):MeasurableSet (highHalf x e) := by
  unfold highHalf
  exact measurableSet_lt measurable_const (by fun_prop)
lemma measurableSet_capSet {d:ℕ} (β:ℝ) (e:X d):MeasurableSet (capSet β e) :=
  measurableSet_ball.inter (measurableSet_lt measurable_const (by fun_prop))
lemma stepData_measurable {d:ℕ} (a b:ℝ≥0∞) (x e:X d):Measurable (stepData a b x e) :=
  measurable_const.add (measurable_const.mul (measurable_const.indicator (measurableSet_highHalf x e)))

lemma capRate_mono {d:ℕ} (e:X d) {a b:ℝ} (h:a≤ b):capRate a e≤ capRate b e := by
  unfold capRate
  apply ENNReal.div_le_div_right
  apply measure_mono
  intro y hy
  exact ⟨hy.1,(neg_le_neg h).trans_lt hy.2⟩

lemma capRate_le_one {d:ℕ} (β:ℝ) (e:X d):capRate β e≤1 := by
  unfold capRate
  apply (ENNReal.div_le_iff_le_mul (Or.inl (unitVolume_pos d).ne') (Or.inl (unitVolume_ne_top d))).mpr
  rw [one_mul]
  exact measure_mono inter_subset_left

lemma capRate_eq_one {d:ℕ} {α:ℝ} (hα:1≤α) (e:X d) (he:‖e‖=1):capRate α e=1 := by
  have hC:capSet α e=ball 0 1:=sphericalCap_eq_ball_of_ge_one hα he.le
  unfold capRate
  rw [hC]
  exact ENNReal.div_self (unitVolume_pos d).ne' (unitVolume_ne_top d)

lemma step_cap_preimage {d:ℕ} (x y e:X d) {r:ℝ} (hr:0< r):
    (fun z:X d=> y+r•z) ⁻¹' (ball y r∩highHalf x e)=capSet (@inner ℝ _ _ (y-x) e/r) e := by
  ext z
  change (dist (y+r•z) y< r ∧ 0<@inner ℝ _ _ (y+r•z-x) e) ↔
    (dist z 0<1 ∧ -(@inner ℝ _ _ (y-x) e/r)<@inner ℝ _ _ z e)
  rw [dist_eq_norm,show y+r•z-y=r•z by abel, norm_smul,Real.norm_of_nonneg hr.le,
    dist_zero_right,mul_lt_iff_lt_one_right hr,
    show y+r•z-x=(y-x)+r•z by abel,inner_add_left,real_inner_smul_left]
  constructor
  · rintro ⟨h1,h2⟩
    refine ⟨h1,?_⟩
    rw [← neg_div,(div_lt_iff₀ hr)]
    nlinarith only [h2]
  · rintro ⟨h1,h2⟩
    refine ⟨h1,?_⟩
    rw [← neg_div,(div_lt_iff₀ hr)] at h2
    nlinarith only [h2]

end
end R136

end

/-! ## R136.AffineVolume -/

@[expose] public section
namespace R136
open MeasureTheory Set Metric Filter Real
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 250000

lemma affine_preimage_volume {d:ℕ} (x:X d) (r:ℝ) (hr:0< r) (S:Set (X d)):
    volume ((fun z:X d=>x+r•z) ⁻¹' S)=(ENNReal.ofReal (r^d))⁻¹*volume S := by
  have hD:Module.finrank ℝ (X d)=d:=by simp [X]
  have hE:ENNReal.ofReal |(r ^ Module.finrank ℝ (X d))⁻¹|=(ENNReal.ofReal (r^d))⁻¹:=by
    rw [hD,abs_of_nonneg (inv_nonneg.mpr (pow_nonneg hr.le d)),ENNReal.ofReal_inv_of_pos (pow_pos hr d)]
  calc
    volume ((fun z:X d=>x+r•z) ⁻¹' S)=volume
      ((fun z:X d=>r•z) ⁻¹' ((fun z:X d=>x+z) ⁻¹' S)):=rfl
    _ = ENNReal.ofReal |(r ^ Module.finrank ℝ (X d))⁻¹| *
       volume ((fun z:X d=>x+z) ⁻¹' S) :=
       Measure.addHaar_preimage_smul volume hr.ne' _
    _ = _ := by rw [hE,measure_preimage_add]

end
end R136

end

/-! ## R136.BVAffine -/

@[expose] public section
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical Convolution
noncomputable section
set_option maxHeartbeats 1600000

def rescaleHomeo {d:ℕ} (c:BVSpace d) (r:ℝ) (hr:r≠0):BVSpace d ≃ₜ BVSpace d:=
  (Homeomorph.smulOfNeZero r hr).trans (Homeomorph.addLeft c)

lemma rescaleHomeo_apply {d:ℕ} (c x:BVSpace d) {r:ℝ} (hr:r≠0):
    rescaleHomeo c r hr x=c+r•x:=rfl
lemma rescaleHomeo_symm_apply {d:ℕ} (c x:BVSpace d) {r:ℝ} (hr:r≠0):
    (rescaleHomeo c r hr).symm x=r⁻¹•(x-c):=by
  change (Homeomorph.smulOfNeZero r hr).symm ((Homeomorph.addLeft c).symm x)=_
  rw [Homeomorph.smulOfNeZero_symm_apply]
  change r⁻¹•(-c+x)=_
  congr 1
  abel

lemma rescaleHomeo_map_volume {d:ℕ} (c:BVSpace d) {r:ℝ} (hr:0< r):
    Measure.map (rescaleHomeo c r hr.ne') volume=(ENNReal.ofReal (r^d))⁻¹ • volume:=by
  apply Measure.ext
  intro S hS
  rw [Measure.map_apply (rescaleHomeo c r hr.ne').continuous.measurable hS,Measure.smul_apply,smul_eq_mul]
  exact affine_preimage_volume c r hr S

lemma affine_integral {d:ℕ} (c:BVSpace d) {r:ℝ} (hr:0< r) (f:BVSpace d→ℝ):
    (∫ x,f (rescaleHomeo c r hr.ne' x))=(r^d)⁻¹*(∫ x,f x):=by
  calc
    _ = ∫ x,f x ∂Measure.map (rescaleHomeo c r hr.ne') volume := (integral_map_equiv (rescaleHomeo c r hr.ne').toMeasurableEquiv f).symm
    _ = _ := by rw [rescaleHomeo_map_volume c hr,integral_smul_measure,ENNReal.toReal_inv,ENNReal.toReal_ofReal (pow_nonneg hr.le d),smul_eq_mul]

lemma affine_localIntegrable {d:ℕ} {u:BVSpace d→ℝ} (hu:LocallyIntegrable u volume)
    (c:BVSpace d) {r:ℝ} (hr:0< r):LocallyIntegrable (fun x=>u (rescaleHomeo c r hr.ne' x)) volume:=by
  apply (locallyIntegrable_map_homeomorph (rescaleHomeo c r hr.ne')).mp
  rw [rescaleHomeo_map_volume c hr]
  intro x
  obtain ⟨S,hS,hI⟩:=hu x
  refine ⟨S,hS,?_⟩
  unfold IntegrableOn at *
  rw [Measure.restrict_smul]
  exact hI.smul_measure (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_ne_zero_iff.mpr (pow_pos hr d)))

lemma rescale_pull_test {d:ℕ} (c:BVSpace d) {r:ℝ} (hr:0< r) (φ:BVSpace d→ℝ)
    (hφ:ContDiff ℝ ((⊤:ℕ∞):WithTop ℕ∞) φ):
    ContDiff ℝ ((⊤:ℕ∞):WithTop ℕ∞) (fun y=>φ ((rescaleHomeo c r hr.ne').symm y)):=by
  simp_rw [rescaleHomeo_symm_apply]
  exact hφ.comp (by fun_prop)

lemma rescale_pull_test_deriv {d:ℕ} (c y v:BVSpace d) {r:ℝ} (hr:0< r) (φ:BVSpace d→ℝ)
    (hφ:ContDiff ℝ ((⊤:ℕ∞):WithTop ℕ∞) φ):
    fderiv ℝ (fun y=>φ ((rescaleHomeo c r hr.ne').symm y)) y v=
      r⁻¹*fderiv ℝ φ ((rescaleHomeo c r hr.ne').symm y) v:=by
  simp_rw [rescaleHomeo_symm_apply]
  have H:=((hφ.differentiable (by norm_num) (r⁻¹•(y-c))).hasFDerivAt.comp y
    (((hasFDerivAt_id y).sub (hasFDerivAt_const c y)).const_smul r⁻¹))
  change fderiv ℝ (φ ∘ fun y=>r⁻¹•(y-c)) y v=_
  have he : (fun z : BVSpace d => r⁻¹ • (z-c)) = r⁻¹ • (_root_.id - fun _ : BVSpace d => c) := by
    funext z; simp only [Pi.smul_apply,Pi.sub_apply,id_eq]
  rw [he,H.fderiv]
  simp

lemma rescale_pull_test_support {d:ℕ} (c:BVSpace d) {r:ℝ} (hr:0< r) (φ:BVSpace d→ℝ)
    (hK:HasCompactSupport φ):HasCompactSupport (fun y=>φ ((rescaleHomeo c r hr.ne').symm y)):=by
  exact hK.comp_homeomorph (rescaleHomeo c r hr.ne').symm

lemma integral_test_deriv_zero {d:ℕ} (φ:BVSpace d→ℝ)
    (hφ:ContDiff ℝ ((⊤:ℕ∞):WithTop ℕ∞) φ) (hK:HasCompactSupport φ) (v:BVSpace d):
    (∫ x,fderiv ℝ φ x v)=0:=by
  have H:=smooth_test_ibp (f:=fun _=>1) (by fun_prop) (hφ.of_le (by norm_num)) hK v
  simpa using H

end
end R136

end

/-! ## R136.BVRescale -/

@[expose] public section
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical Convolution
noncomputable section
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000

def rescaleDatum {d:ℕ} (u:BVSpace d→ℝ) (c:BVSpace d) (r a m:ℝ) (hr:r≠0):BVSpace d→ℝ:=
  fun x=>(u (rescaleHomeo c r hr x)-m)/a

lemma rescaleDatum_locallyIntegrable {d:ℕ} {u:BVSpace d→ℝ} (hu:LocallyIntegrable u volume)
    (c:BVSpace d) {r:ℝ} (hr:0< r) (a m:ℝ):LocallyIntegrable (rescaleDatum u c r a m hr.ne') volume:=by
  have H:= (affine_localIntegrable hu c hr).sub (locallyIntegrable_const m)
  convert H.smul a⁻¹ using 1
  funext x
  simp [rescaleDatum,div_eq_inv_mul,smul_eq_mul]

/-- Actual polar gradient certificate under positive affine change of spatial
variables, subtraction of a constant, and positive scalar normalization. -/
def rescalePolarGradient {d:ℕ} {u:BVSpace d→ℝ} (hu:LocallyIntegrable u volume)
    (G:PolarGradient univ u) (c:BVSpace d) {r a:ℝ} (hr:0< r) (ha:0< a) (m:ℝ):
    PolarGradient univ (rescaleDatum u c r a m hr.ne') :=by
  let T:=rescaleHomeo c r hr.ne'
  let b:ℝ:=r/(r^d*a)
  have hb:0< b:=by dsimp [b];positivity
  let ν:=Measure.map T.symm G.mass
  let C:=ENNReal.ofReal b
  letI:IsFiniteMeasure G.mass:=⟨G.finite⟩
  have hν:ν univ=G.mass univ:=by simp [ν,Measure.map_apply T.symm.continuous.measurable]
  refine { mass:=C • ν
           finite:=by rw [Measure.smul_apply,smul_eq_mul,hν];exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top G.finite
           supported:=by simp
           polar:=G.polar ∘ T
           polar_measurable:=G.polar_measurable.comp T.continuous.measurable
           polar_unit:=?_
           ibp:=?_ }
  · apply ae_smul_measure
    change ∀ᵐ x ∂Measure.map T.symm G.mass,‖G.polar (T x)‖=1
    have hM:MeasurableSet {x:BVSpace d|‖G.polar (T x)‖=1}:=measurableSet_eq_fun ((G.polar_measurable.comp T.continuous.measurable).norm) measurable_const
    exact (ae_map_iff T.symm.continuous.measurable.aemeasurable hM).mpr (by simpa using G.polar_unit)
  · intro φ hφ hK _ v
    let ψ:=fun y=>φ (T.symm y)
    have hψ:ContDiff ℝ ((⊤:ℕ∞):WithTop ℕ∞) ψ:=rescale_pull_test c hr φ hφ
    have hψK:HasCompactSupport ψ:=rescale_pull_test_support c hr φ hK
    have hder(y:BVSpace d):fderiv ℝ ψ y v=r⁻¹*fderiv ℝ φ (T.symm y) v:=rescale_pull_test_deriv c y v hr φ hφ
    have hψI:Integrable (fun y=>u y*fderiv ℝ ψ y v) volume:=local_test_product_integrable hu ψ (hψ.of_le (by norm_num)) hψK v
    have hU:LocallyIntegrable (fun x=>u (T x)) volume:=affine_localIntegrable hu c hr
    have hUI:Integrable (fun x=>u (T x)*fderiv ℝ φ x v) volume:=local_test_product_integrable hU φ (hφ.of_le (by norm_num)) hK v
    have hCI:Integrable (fun x=>m*fderiv ℝ φ x v) volume:=local_test_product_integrable (locallyIntegrable_const _) φ (hφ.of_le (by norm_num)) hK v
    have hconst:(∫ x,m*fderiv ℝ φ x v)=0:=by rw [integral_const_mul,integral_test_deriv_zero φ hφ hK v,mul_zero]
    have hcomp:(∫ x,u (T x)*fderiv ℝ φ x v) = r*(∫ x,u (T x)*fderiv ℝ ψ (T x) v):=by
      rw [←integral_const_mul]
      apply integral_congr_ae
      apply Eventually.of_forall
      intro x
      change u (T x)*fderiv ℝ φ x v=r*(u (T x)*fderiv ℝ ψ (T x) v)
      rw [hder,T.symm_apply_apply]
      field_simp [hr.ne']
    have hscale:(∫ x,u (T x)*fderiv ℝ ψ (T x) v)=(r^d)⁻¹*(∫ y,u y*fderiv ℝ ψ y v):=
      affine_integral c hr (fun y=>u y*fderiv ℝ ψ y v)
    have hL: -(∫ x,rescaleDatum u c r a m hr.ne' x*fderiv ℝ φ x v) = b * (-(∫ y,u y*fderiv ℝ ψ y v)) :=by
      simp only [rescaleDatum,div_eq_inv_mul]
      simp_rw [mul_assoc]
      rw [integral_const_mul]
      simp_rw [sub_mul]
      rw [integral_sub hUI hCI,hconst,sub_zero,hcomp,hscale]
      unfold b
      ring
    rw [hL,G.ibp ψ hψ hψK (subset_univ _) v,integral_smul_measure]
    change b*(∫ y,φ (T.symm y)*@inner ℝ _ _ (G.polar y) v ∂G.mass)=C.toReal • (∫ x,φ x*@inner ℝ _ _ (G.polar (T x)) v ∂ν)
    rw [ENNReal.toReal_ofReal hb.le,smul_eq_mul]
    congr 1
    have H:=integral_map_equiv (μ:=G.mass) T.symm.toMeasurableEquiv (fun x=>φ x*@inner ℝ _ _ (G.polar (T x)) v)
    simpa [ν] using H.symm

lemma rescalePolarGradient_mass {d:ℕ} {u:BVSpace d→ℝ} (hu:LocallyIntegrable u volume)
    (G:PolarGradient univ u) (c:BVSpace d) {r a:ℝ} (hr:0< r) (ha:0< a) (m:ℝ)
    {S:Set (BVSpace d)} (hS:MeasurableSet S):
    (rescalePolarGradient hu G c hr ha m).mass S=ENNReal.ofReal (r/(r^d*a))*G.mass ((rescaleHomeo c r hr.ne') '' S) :=by
  change (ENNReal.ofReal (r/(r^d*a)) • Measure.map (rescaleHomeo c r hr.ne').symm G.mass) S=_
  rw [Measure.smul_apply,smul_eq_mul,Measure.map_apply (rescaleHomeo c r hr.ne').symm.continuous.measurable hS]
  have hEq:(rescaleHomeo c r hr.ne').symm ⁻¹' S=(rescaleHomeo c r hr.ne') '' S:=by
    ext x
    constructor
    · intro hx
      exact ⟨(rescaleHomeo c r hr.ne').symm x,hx,(rescaleHomeo c r hr.ne').apply_symm_apply x⟩
    · rintro ⟨y,hy,rfl⟩
      simpa using hy
  rw [hEq]

end
end R136

end

/-! ## R136.BVAffineBall -/

@[expose] public section
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical Convolution
noncomputable section
set_option maxHeartbeats 1900000

lemma rescaleHomeo_dist {d:ℕ} (c x y:BVSpace d) {r:ℝ} (hr:0< r):
    dist (rescaleHomeo c r hr.ne' x) (rescaleHomeo c r hr.ne' y)=r*dist x y:=by
  rw [rescaleHomeo_apply,rescaleHomeo_apply,dist_eq_norm,dist_eq_norm,
    show (c+r•x)-(c+r•y)=r•(x-y) by rw [smul_sub];abel,norm_smul,Real.norm_eq_abs,abs_of_pos hr]

lemma rescaleHomeo_ball_preimage {d:ℕ} (c x:BVSpace d) {r:ℝ} (hr:0< r) (s:ℝ):
    (rescaleHomeo c r hr.ne') ⁻¹' (ball (rescaleHomeo c r hr.ne' x) (r*s))=ball x s:=by
  ext y
  change dist (rescaleHomeo c r hr.ne' y) (rescaleHomeo c r hr.ne' x)< r*s ↔ dist y x< s
  rw [rescaleHomeo_dist c y x hr,mul_lt_mul_iff_of_pos_left hr]

lemma rescaleHomeo_ball_image {d:ℕ} (c x:BVSpace d) {r:ℝ} (hr:0< r) (s:ℝ):
    (rescaleHomeo c r hr.ne') '' (ball x s)=ball (rescaleHomeo c r hr.ne' x) (r*s):=by
  rw [←rescaleHomeo_ball_preimage c x hr s,Set.image_preimage_eq _ (rescaleHomeo c r hr.ne').surjective]

lemma rescaleHomeo_ball_volume {d:ℕ} (c x:BVSpace d) {r:ℝ} (hr:0< r) (s:ℝ):
    volume (ball x s)=(ENNReal.ofReal (r^d))⁻¹*volume (ball (rescaleHomeo c r hr.ne' x) (r*s)):=by
  have H:=congrArg (fun μ:Measure (BVSpace d)=>μ (ball (rescaleHomeo c r hr.ne' x) (r*s))) (rescaleHomeo_map_volume c hr)
  change Measure.map (rescaleHomeo c r hr.ne') volume (ball (rescaleHomeo c r hr.ne' x) (r*s))=(ENNReal.ofReal (r^d))⁻¹ • volume (ball (rescaleHomeo c r hr.ne' x) (r*s)) at H
  rw [Measure.map_apply (rescaleHomeo c r hr.ne').continuous.measurable measurableSet_ball,smul_eq_mul,rescaleHomeo_ball_preimage c x hr s] at H
  exact H

lemma affine_ball_integral {d:ℕ} (c x:BVSpace d) {r:ℝ} (hr:0< r) (s:ℝ) (f:BVSpace d→ℝ):
    (∫ y in ball x s,f (rescaleHomeo c r hr.ne' y))=(r^d)⁻¹*(∫ y in ball (rescaleHomeo c r hr.ne' x) (r*s),f y):=by
  let T:=rescaleHomeo c r hr.ne'
  let Q:=ball (T x) (r*s)
  rw [←integral_indicator measurableSet_ball,←integral_indicator (measurableSet_ball (x:=T x) (ε:=r*s))]
  have H:(fun y=> (ball x s).indicator (fun y=>f (T y)) y)=fun y=>(Q.indicator f) (T y):=by
    funext y
    by_cases hy:y∈ball x s
    · have hy':T y∈Q:=by
        change y∈T ⁻¹' Q
        rw [rescaleHomeo_ball_preimage c x hr s];exact hy
      rw [indicator_of_mem hy,indicator_of_mem hy']
    · have hy':T y∉Q:=by
        change y∉T ⁻¹' Q
        rw [rescaleHomeo_ball_preimage c x hr s];exact hy
      rw [indicator_of_notMem hy,indicator_of_notMem hy']
  rw [H]
  exact affine_integral c hr (Q.indicator f)

lemma affine_ball_lintegral {d:ℕ} (c x:BVSpace d) {r:ℝ} (hr:0< r) (s:ℝ) (f:BVSpace d→ℝ≥0∞):
    (∫⁻ y in ball x s,f (rescaleHomeo c r hr.ne' y))=(ENNReal.ofReal (r^d))⁻¹*(∫⁻ y in ball (rescaleHomeo c r hr.ne' x) (r*s),f y):=by
  let T:=rescaleHomeo c r hr.ne'
  let Q:=ball (T x) (r*s)
  rw [←lintegral_indicator measurableSet_ball,←lintegral_indicator (measurableSet_ball (x:=T x) (ε:=r*s))]
  have H:(fun y=> (ball x s).indicator (fun y=>f (T y)) y)=fun y=>(Q.indicator f) (T y):=by
    funext y
    by_cases hy:y∈ball x s
    · have hy':T y∈Q:=by
        change y∈T ⁻¹' Q
        rw [rescaleHomeo_ball_preimage c x hr s];exact hy
      rw [indicator_of_mem hy,indicator_of_mem hy']
    · have hy':T y∉Q:=by
        change y∉T ⁻¹' Q
        rw [rescaleHomeo_ball_preimage c x hr s];exact hy
      rw [indicator_of_notMem hy,indicator_of_notMem hy']
  rw [H]
  calc
    _ = ∫⁻ y,Q.indicator f y ∂Measure.map T volume := (lintegral_map_equiv (Q.indicator f) T.toMeasurableEquiv).symm
    _ = _ := by rw [rescaleHomeo_map_volume c hr,lintegral_smul_measure,smul_eq_mul]

lemma affine_ballAvg {d:ℕ} (c x:BVSpace d) {r:ℝ} (hr:0< r) {s:ℝ} (hs:0< s) (f:BVSpace d→ℝ):
    ballAvg (fun y=>f (rescaleHomeo c r hr.ne' y)) x s=ballAvg f (rescaleHomeo c r hr.ne' x) (r*s):=by
  unfold ballAvg
  rw [affine_ball_integral c x hr s f,rescaleHomeo_ball_volume c x hr s,ENNReal.toReal_mul,ENNReal.toReal_inv,ENNReal.toReal_ofReal (pow_nonneg hr.le _)]
  exact mul_div_mul_left _ _ (inv_ne_zero (pow_pos hr _).ne')

lemma affine_posBallAvg {d:ℕ} (c x:BVSpace d) {r:ℝ} (hr:0< r) {s:ℝ} (hs:0< s) (f:BVSpace d→ℝ≥0∞):
    posBallAvg (fun y=>f (rescaleHomeo c r hr.ne' y)) x s=posBallAvg f (rescaleHomeo c r hr.ne' x) (r*s):=by
  have h0:ENNReal.ofReal (r^d)≠0:=ENNReal.ofReal_ne_zero_iff.mpr (pow_pos hr _)
  have ht:ENNReal.ofReal (r^d)≠⊤:=ENNReal.ofReal_ne_top
  unfold posBallAvg
  rw [affine_ball_lintegral c x hr s f,rescaleHomeo_ball_volume c x hr s]
  rw [ENNReal.mul_div_mul_left _ _ (ENNReal.inv_ne_zero.mpr ht) (ENNReal.inv_ne_top.mpr h0)]

lemma rescaleDatum_ballAvg {d:ℕ} {u:BVSpace d→ℝ} (hu:LocallyIntegrable u volume)
    (c x:BVSpace d) {r a:ℝ} (hr:0< r) (ha:0< a) {s:ℝ} (hs:0< s):
    ballAvg (rescaleDatum u c r a 0 hr.ne') x s=ballAvg u (rescaleHomeo c r hr.ne' x) (r*s)/a:=by
  have heq:rescaleDatum u c r a 0 hr.ne'=fun y=>a⁻¹*u (rescaleHomeo c r hr.ne' y):=by funext y;simp [rescaleDatum,div_eq_inv_mul]
  rw [heq]
  unfold ballAvg
  rw [integral_const_mul,affine_ball_integral c x hr s u,rescaleHomeo_ball_volume c x hr s,ENNReal.toReal_mul,ENNReal.toReal_inv,ENNReal.toReal_ofReal (pow_nonneg hr.le _)]
  have hV:0<(volume (ball (rescaleHomeo c r hr.ne' x) (r*s))).toReal:=ENNReal.toReal_pos (measure_ball_pos volume _ (mul_pos hr hs)).ne' measure_ball_lt_top.ne
  field_simp [hr.ne',ha.ne',hV.ne'] <;> ring

end
end R136

end

/-! ## R136.BVAffineStrongApprox -/

@[expose] public section
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical Convolution
noncomputable section
set_option maxHeartbeats 1200000

lemma posBallAvg_const_mul {d:ℕ} (f:BVSpace d→ℝ≥0∞) (x:BVSpace d) (s:ℝ) (c:ℝ≥0∞) (hc:c≠⊤):
    posBallAvg (fun y=>c*f y) x s=c*posBallAvg f x s:=by
  unfold posBallAvg
  rw [lintegral_const_mul' _ _ hc]
  simp only [div_eq_mul_inv,mul_assoc]

lemma strongApproxValue_rescale {d:ℕ} {u:BVSpace d→ℝ} (c y:BVSpace d) {r a L:ℝ}
    (hr:0< r) (ha:0< a) (h:strongApproxValue u (rescaleHomeo c r hr.ne' y) L):
    strongApproxValue (rescaleDatum u c r a 0 hr.ne') y (L/a):=by
  unfold strongApproxValue at *
  have hR:Tendsto (fun s:ℝ=>r*s) (𝓝[>] 0) (𝓝[>] (0:ℝ)):=by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,?_⟩
    · have he : (fun s : ℝ => r*s) = (fun _ : ℝ => r) * id := by
        funext s; simp only [Pi.mul_apply,id_eq]
      rw [he]
      have H : Continuous (fun s : ℝ => r*s) := by fun_prop
      rw [←he]
      simpa only [mul_zero] using (H.continuousAt (x:=(0:ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with s hs
      exact mul_pos hr hs
  have H:=h.comp hR
  have H':Tendsto (fun s=>ENNReal.ofReal a⁻¹*posBallAvg (fun z=>ENNReal.ofReal |u z-L|) (rescaleHomeo c r hr.ne' y) (r*s))
      (𝓝[>] 0) (𝓝 0):=by
    simpa [Function.comp_def] using (ENNReal.continuous_const_mul (a:=ENNReal.ofReal a⁻¹) ENNReal.ofReal_ne_top).continuousAt.tendsto.comp H
  apply H'.congr'
  filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with s hs
  have E:(fun z=>ENNReal.ofReal |rescaleDatum u c r a 0 hr.ne' z-L/a|)=
      fun z=>ENNReal.ofReal a⁻¹*ENNReal.ofReal |u (rescaleHomeo c r hr.ne' z)-L|:=by
    funext z
    rw [show rescaleDatum u c r a 0 hr.ne' z-L/a=a⁻¹*(u (rescaleHomeo c r hr.ne' z)-L) by simp [rescaleDatum,div_eq_inv_mul];ring,
      abs_mul,abs_of_nonneg (inv_nonneg.mpr ha.le),ENNReal.ofReal_mul (inv_nonneg.mpr ha.le)]
  rw [E,posBallAvg_const_mul _ _ _ _ ENNReal.ofReal_ne_top,affine_posBallAvg c y hr hs (fun z=>ENNReal.ofReal |u z-L|)]

end
end R136

end

/-! ## R136.TruncationApproximation -/

@[expose] public section
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical Convolution
noncomputable section
set_option maxHeartbeats 1300000

lemma lipOne_abs_sub {F:ℝ→ℝ} (hF:LipschitzWith 1 F) (s t:ℝ):
    |F s-F t| ≤ |s-t|:=by
  simpa [Real.dist_eq] using hF.dist_le_mul s t

lemma lipOne_localIntegrable {d:ℕ} {u:BVSpace d→ℝ} (hu:LocallyIntegrable u volume)
    {F:ℝ→ℝ} (hF:LipschitzWith 1 F):LocallyIntegrable (fun x=>F (u x)) volume:=by
  have hn:LocallyIntegrable (fun x=>|u x|) volume:=fun x=>by simpa [Real.norm_eq_abs] using (hu x).norm
  have H:LocallyIntegrable (fun x=>|u x|+|F 0|) volume:=hn.add (locallyIntegrable_const _)
  apply H.mono (hF.continuous.comp_aestronglyMeasurable hu.aestronglyMeasurable)
  apply Eventually.of_forall
  intro x
  rw [Real.norm_eq_abs,Real.norm_of_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _))]
  calc
    _=|(F (u x)-F 0)+F 0|:=by ring_nf
    _ ≤ |F (u x)-F 0|+|F 0|:=abs_add_le _ _
    _ ≤ _:=by simpa using add_le_add_left (lipOne_abs_sub hF (u x) 0) |F 0|

lemma lipOne_mollification_error_integrable {d:ℕ} {u:BVSpace d→ℝ}
    (hu:LocallyIntegrable u volume) (G:PolarGradient univ u) {F:ℝ→ℝ}
    (hF:LipschitzWith 1 F) (n:ℕ):Integrable (fun x=>F (mollification u n x)-F (u x)) volume :=by
  refine ⟨((hF.continuous.comp (mollification_contDiff hu n).continuous).aestronglyMeasurable.sub
    (hF.continuous.comp_aestronglyMeasurable hu.aestronglyMeasurable)),?_⟩
  rw [hasFiniteIntegral_iff_enorm]
  simp only [Real.eNorm_eq_ofReal_abs]
  exact ((lintegral_mono fun x=>ENNReal.ofReal_le_ofReal (lipOne_abs_sub hF _ _)).trans
    (bv_mollification_L1_error hu G n)).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top G.finite)

theorem lipOne_mollification_test_tendsto {d:ℕ} {u:BVSpace d→ℝ}
    (hu:LocallyIntegrable u volume) (G:PolarGradient univ u) {F:ℝ→ℝ} (hF:LipschitzWith 1 F)
    (φ:BVSpace d→ℝ) (hφ:ContDiff ℝ ((⊤:ℕ∞):WithTop ℕ∞) φ) (hK:HasCompactSupport φ) (v:BVSpace d):
    Tendsto (fun n=>∫ x,F (mollification u n x)*fderiv ℝ φ x v) atTop
      (𝓝 (∫ x,F (u x)*fderiv ℝ φ x v)) :=by
  apply local_test_continuous_L1 (lipOne_localIntegrable hu hF)
    (fun n=>(hF.continuous.comp (mollification_contDiff hu n).continuous).locallyIntegrable)
    (lipOne_mollification_error_integrable hu G hF) _ φ hφ hK v
  have heq(n:ℕ): (∫ x,‖F (mollification u n x)-F (u x)‖) =
      (∫⁻ x,ENNReal.ofReal |F (mollification u n x)-F (u x)|).toReal :=by
    rw [integral_norm_eq_lintegral_enorm (lipOne_mollification_error_integrable hu G hF n).aestronglyMeasurable]
    simp [Real.eNorm_eq_ofReal_abs]
  change Tendsto (fun n=>∫ x,‖F (mollification u n x)-F (u x)‖) atTop (𝓝 0)
  simp_rw [heq]
  have H:Tendsto (fun n=>∫⁻ x,ENNReal.ofReal |F (mollification u n x)-F (u x)|) atTop (𝓝 0) :=by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (h:=fun n=>ENNReal.ofReal (shrinkingBump d n).rOut*G.mass univ) _ (fun _=>zero_le) _
    · have H:ContinuousAt (fun a:ℝ≥0∞=>a*G.mass univ) 0:=(ENNReal.continuous_mul_const G.finite.ne).continuousAt
      have H0:Tendsto (fun n=>ENNReal.ofReal (shrinkingBump d n).rOut) atTop (𝓝 0):=by
        simpa [Function.comp_def] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp (shrinkingBump_radius_tends d)
      simpa only [zero_mul,Function.comp_def] using H.tendsto.comp H0
    · intro n
      exact (lintegral_mono fun x=>ENNReal.ofReal_le_ofReal (lipOne_abs_sub hF _ _)).trans (bv_mollification_L1_error hu G n)
  simpa [Function.comp_def] using (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp H

end
end R136

end

/-! ## R136.TruncationAction -/

@[expose] public section
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical Convolution
noncomputable section
set_option maxHeartbeats 1800000

lemma mollification_deriv_kernel_bound {d:ℕ} {u:BVSpace d→ℝ} (hu:LocallyIntegrable u volume)
    (G:PolarGradient univ u) (n:ℕ) (x v:BVSpace d):
    ENNReal.ofReal |fderiv ℝ (mollification u n) x v|  ≤  ENNReal.ofReal ‖v‖*smoothKernel G n x:=by
  have H:=mollification_directional_bound hu G n x v (subset_univ _)
  let φ:=shrinkingBump d n
  letI:IsFiniteMeasure G.mass:=⟨G.finite⟩
  have hφ:Continuous (fun y:BVSpace d=>φ.normed volume (x-y)):=
    (φ.contDiff_normed (μ:=volume) (n:=0)).continuous.comp (by fun_prop)
  have hK:HasCompactSupport (fun y:BVSpace d=>φ.normed volume (x-y)):=
    (isCompact_closedBall x φ.rOut).of_isClosed_subset isClosed_closure (shifted_bump_support φ x)
  obtain ⟨B,hB⟩:=hK.exists_bound_of_continuous hφ
  have hI:Integrable (fun y:BVSpace d=>φ.normed volume (x-y)) G.mass :=
    (integrable_const B).mono' hφ.aestronglyMeasurable (Eventually.of_forall hB)
  have hE:ENNReal.ofReal (∫ y,φ.normed volume (x-y) ∂G.mass)=smoothKernel G n x:=
    ofReal_integral_eq_lintegral_ofReal hI (Eventually.of_forall (fun _=>φ.nonneg_normed (μ:=volume) _))
  exact (ENNReal.ofReal_le_ofReal H).trans_eq (by rw [ENNReal.ofReal_mul (norm_nonneg _),hE])

lemma softMin_mollification_fderiv {d:ℕ} {u:BVSpace d→ℝ} (hu:LocallyIntegrable u volume)
    (n:ℕ) (l δ:ℝ) (x v:BVSpace d):
    fderiv ℝ (fun x=>softMin l δ (mollification u n x)) x v=
      clipSlope l δ (mollification u n x)*fderiv ℝ (mollification u n) x v :=by
  have H:HasFDerivAt (softMin l δ ∘ mollification u n)
    (clipSlope l δ (mollification u n x) • fderiv ℝ (mollification u n) x) x:=
    (softMin_hasDerivAt l δ (mollification u n x)).comp_hasFDerivAt x
      (((mollification_contDiff hu n).differentiable (by norm_num) x).hasFDerivAt)
  change fderiv ℝ (softMin l δ ∘ mollification u n) x v=_
  rw [H.fderiv]
  rfl

lemma softMin_mollification_action_bound {d:ℕ} {u:BVSpace d→ℝ} (hu:LocallyIntegrable u volume)
    (G:PolarGradient univ u) (l δ:ℝ) (n:ℕ) (φ:BVSpace d→ℝ)
    (hφ:ContDiff ℝ 1 φ) (hK:HasCompactSupport φ) (v:BVSpace d):
    ENNReal.ofReal |∫ x,softMin l δ (mollification u n x)*fderiv ℝ φ x v|  ≤ 
      ENNReal.ofReal ‖v‖*(∫⁻ y,truncKernel u φ l δ n y ∂G.mass) :=by
  let f:=fun x=>softMin l δ (mollification u n x)
  have hf:ContDiff ℝ 1 f:=(softMin_contDiff l δ).comp ((mollification_contDiff hu n).of_le (by norm_num))
  change ENNReal.ofReal |∫ x,f x*fderiv ℝ φ x v|  ≤  _
  rw [smooth_test_ibp hf hφ hK v,abs_neg,←Real.norm_eq_abs]
  have hI:Integrable (fun x=>fderiv ℝ f x v*φ x) volume:=
    continuous_mul_compact_integrable ((hf.continuous_fderiv (by norm_num)).clm_apply continuous_const) hφ.continuous hK
  refine (ENNReal.ofReal_le_ofReal (norm_integral_le_integral_norm _)).trans ?_
  rw [ofReal_integral_eq_lintegral_ofReal hI.norm (Eventually.of_forall fun _=>norm_nonneg _)]
  have hp(x:BVSpace d):ENNReal.ofReal ‖fderiv ℝ f x v*φ x‖  ≤ 
      ENNReal.ofReal ‖v‖*(ENNReal.ofReal (clipSlope l δ (mollification u n x))*ENNReal.ofReal |φ x| *smoothKernel G n x) :=by
    rw [norm_mul,Real.norm_eq_abs,(show fderiv ℝ f x v=clipSlope l δ (mollification u n x)*fderiv ℝ (mollification u n) x v from
      softMin_mollification_fderiv hu n l δ x v),abs_mul,abs_of_nonneg (clipSlope_nonneg _ _ _),Real.norm_eq_abs,
      ENNReal.ofReal_mul (mul_nonneg (clipSlope_nonneg _ _ _) (abs_nonneg _)),ENNReal.ofReal_mul (clipSlope_nonneg _ _ _)]
    calc
      _ ≤ ENNReal.ofReal (clipSlope l δ (mollification u n x))*(ENNReal.ofReal ‖v‖*smoothKernel G n x)*ENNReal.ofReal |φ x|:=
        mul_le_mul_left (mul_le_mul_right (mollification_deriv_kernel_bound hu G n x v) _) _
      _=_:=by ac_rfl
  refine (lintegral_mono hp).trans_eq ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  congr 1
  unfold smoothKernel truncKernel
  simp_rw [←lintegral_const_mul' _ _ (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top).ne]
  letI:IsFiniteMeasure G.mass:=⟨G.finite⟩
  apply lintegral_lintegral_swap
  exact (((((clipSlope_continuous l δ).comp (mollification_contDiff hu n).continuous).measurable.comp measurable_fst).ennreal_ofReal.mul
      ((hφ.continuous.measurable.comp measurable_fst).abs.ennreal_ofReal)).mul
      ((((shrinkingBump d n).contDiff_normed (μ:=volume) (n:=0)).continuous.measurable.comp (measurable_fst.sub measurable_snd)).ennreal_ofReal)).aemeasurable

end
end R136

end

/-! ## R136.ActualTruncation -/

@[expose] public section
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical Convolution
noncomputable section
set_option maxHeartbeats 1600000

lemma softMin_action_bound {d:ℕ} [Nonempty (Fin d)] {u:BVSpace d→ℝ}
    (hu:LocallyIntegrable u volume) (G:PolarGradient univ u) {D A:Set (BVSpace d)}
    (hD:MeasurableSet D) (hA:MeasurableSet A) {l δ:ℝ} (hδ:0<δ)
    (hgood:∀ y∈A,∃ L:ℝ,l ≤ L ∧ strongApproxValue u y L)
    (φ:BVSpace d→ℝ) (hφ:ContDiff ℝ ((⊤:ℕ∞):WithTop ℕ∞) φ) (hK:HasCompactSupport φ)
    (hs:tsupport φ⊆D) {B:ℝ} (hb:∀ x,|φ x| ≤ B) (v:BVSpace d):
    ENNReal.ofReal |∫ x,softMin l δ (u x)*fderiv ℝ φ x v| ≤
      ENNReal.ofReal ‖v‖ * (ENNReal.ofReal B*G.mass (D\A)) :=by
  letI:IsFiniteMeasure G.mass:=⟨G.finite⟩
  have Hn:=lipOne_mollification_test_tendsto hu G (softMin_lipschitz l δ) φ hφ hK v
  have Hleft:=ENNReal.continuous_ofReal.continuousAt.tendsto.comp Hn.abs
  have Hgood:=truncKernel_good_integral_zero hu hφ.continuous hb hδ G.mass hD hA hs hgood
  have Hright:Tendsto (fun n=>ENNReal.ofReal ‖v‖ * (ENNReal.ofReal B*G.mass (D\A)+
      ∫⁻ y in (D\A)ᶜ,truncKernel u φ l δ n y ∂G.mass)) atTop
      (𝓝 (ENNReal.ofReal ‖v‖ * (ENNReal.ofReal B*G.mass (D\A)))):=by
    have H:=(tendsto_const_nhds (x:=ENNReal.ofReal B*G.mass (D\A))).add Hgood
    simpa [Function.comp_def] using (ENNReal.continuous_const_mul (a:=ENNReal.ofReal ‖v‖) ENNReal.ofReal_ne_top).continuousAt.tendsto.comp H
  apply le_of_tendsto_of_tendsto' Hleft Hright
  intro n
  refine (softMin_mollification_action_bound hu G l δ n φ (hφ.of_le (by norm_num)) hK v).trans ?_
  apply mul_le_mul_right
  rw [←lintegral_add_compl _ (hD.diff hA)]
  apply add_le_add_left
  exact (lintegral_mono (truncKernel_bound u φ hb l δ n)).trans_eq (by simp)

lemma hardMin_lipschitz (l:ℝ):LipschitzWith 1 (fun t:ℝ=>min t l):=by
  apply LipschitzWith.of_dist_le_mul
  intro s t
  simp only [NNReal.coe_one,one_mul,Real.dist_eq]
  rcases le_total s t with h|h
  · rw [abs_of_nonpos (sub_nonpos.mpr (min_le_min_right l h)),abs_of_nonpos (sub_nonpos.mpr h)]
    rcases le_total l s with hls|hsl
    · rw [min_eq_right hls,min_eq_right (hls.trans h)];linarith
    · rw [min_eq_left hsl]
      have H:=min_le_left t l
      linarith
  · rw [abs_of_nonneg (sub_nonneg.mpr (min_le_min_right l h)),abs_of_nonneg (sub_nonneg.mpr h)]
    rcases le_total l t with hlt|htl
    · rw [min_eq_right hlt,min_eq_right (hlt.trans h)];linarith
    · rw [min_eq_left htl]
      have H:=min_le_left s l
      linarith

lemma softMin_test_tendsto_hardMin {d:ℕ} {u:BVSpace d→ℝ} (hu:LocallyIntegrable u volume)
    (l:ℝ) (φ:BVSpace d→ℝ) (hφ:ContDiff ℝ 1 φ) (hK:HasCompactSupport φ) (v:BVSpace d):
    Tendsto (fun n:ℕ=>∫ x,softMin l (1/((n:ℝ)+1)) (u x)*fderiv ℝ φ x v) atTop
      (𝓝 (∫ x,min (u x) l*fderiv ℝ φ x v)) :=by
  have hI:Integrable (fun x=>fderiv ℝ φ x v) volume:=
    ((hφ.continuous_fderiv (by norm_num)).clm_apply continuous_const).integrable_of_hasCompactSupport (hK.fderiv_apply ℝ v)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  apply squeeze_zero (fun _=>norm_nonneg _) (g:=fun n:ℕ=>(2*(1/((n:ℝ)+1)))*(∫ x,‖fderiv ℝ φ x v‖))
  · intro n
    rw [←integral_sub (local_test_product_integrable (lipOne_localIntegrable hu (softMin_lipschitz l (1/((n:ℝ)+1)))) φ hφ hK v)
      (local_test_product_integrable (lipOne_localIntegrable hu (hardMin_lipschitz l)) φ hφ hK v)]
    simp_rw [←sub_mul]
    refine (norm_integral_le_integral_norm _).trans ?_
    rw [←integral_const_mul]
    apply integral_mono_of_nonneg (Eventually.of_forall fun _=>norm_nonneg _) (hI.norm.const_mul _)
    apply Eventually.of_forall
    intro x
    change ‖(softMin l (1/((n:ℝ)+1)) (u x)-min (u x) l)*fderiv ℝ φ x v‖ ≤ _
    rw [norm_mul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (softMin_uniform_error (by positivity) _) (abs_nonneg _)
  · have H:Tendsto (fun n:ℕ=>(2:ℝ)*(1/((n:ℝ)+1))) atTop (𝓝 0):=by
      simpa using (tendsto_const_nhds (x:=(2:ℝ))).mul tendsto_one_div_add_atTop_nhds_zero_nat
    simpa using H.mul_const (∫ x,‖fderiv ℝ φ x v‖)

/-- Distributional truncation estimate on a good set of actual strong
approximate continuity. Uses mollification, exact real gradient measures,
compact-test IBP and dominated convergence, without assuming coarea. -/
theorem hardMin_action_bound {d:ℕ} [Nonempty (Fin d)] {u:BVSpace d→ℝ}
    (hu:LocallyIntegrable u volume) (G:PolarGradient univ u) {D A:Set (BVSpace d)}
    (hD:MeasurableSet D) (hA:MeasurableSet A) {l:ℝ}
    (hgood:∀ y∈A,∃ L:ℝ,l ≤ L ∧ strongApproxValue u y L)
    (φ:BVSpace d→ℝ) (hφ:ContDiff ℝ ((⊤:ℕ∞):WithTop ℕ∞) φ) (hK:HasCompactSupport φ)
    (hs:tsupport φ⊆D) {B:ℝ} (hb:∀ x,|φ x| ≤ B) (v:BVSpace d):
    ENNReal.ofReal |∫ x,min (u x) l*fderiv ℝ φ x v| ≤
      ENNReal.ofReal ‖v‖ * (ENNReal.ofReal B*G.mass (D\A)) :=by
  apply le_of_tendsto_of_tendsto' (ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (softMin_test_tendsto_hardMin hu l φ (hφ.of_le (by norm_num)) hK v).abs) tendsto_const_nhds
  intro n
  exact softMin_action_bound hu G hD hA (by positivity:0<1/((n:ℝ)+1)) hgood φ hφ hK hs hb v

end
end R136

end

/-! ## R136.TruncationSequence -/

@[expose] public section
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical Convolution
noncomputable section
set_option maxHeartbeats 1700000

lemma test_action_indicator_same {d:ℕ} (f φ:BVSpace d→ℝ) (v:BVSpace d)
    {D:Set (BVSpace d)} (hs:tsupport φ⊆D):
    (∫ x,(D.indicator f) x*fderiv ℝ φ x v)=(∫ x,f x*fderiv ℝ φ x v) :=by
  apply integral_congr_ae
  apply Eventually.of_forall
  intro x
  change D.indicator f x*fderiv ℝ φ x v=f x*fderiv ℝ φ x v
  by_cases hx:x∈D
  · simp [hx]
  · rw [indicator_of_notMem hx,fderiv_of_notMem_tsupport ℝ (fun ht=>hx (hs ht))]
    simp

lemma hardMin_integrable_indicator {d:ℕ} {u:BVSpace d→ℝ} {D:Set (BVSpace d)}
    (hD:MeasurableSet D) (hDt:volume D<⊤) (hu:IntegrableOn u D volume) (l:ℝ):
    Integrable (D.indicator (fun x=>min (u x) l)) volume:=by
  rw [integrable_indicator_iff hD]
  letI:IsFiniteMeasure (volume.restrict D):=⟨by simpa using hDt⟩
  have H:Integrable (fun x=>|u x|+|min 0 l|) (volume.restrict D):=hu.norm.add (integrable_const _)
  apply H.mono' ((hardMin_lipschitz l).continuous.comp_aestronglyMeasurable hu.aestronglyMeasurable)
  apply Eventually.of_forall
  intro x
  calc
    ‖min (u x) l‖=|(min (u x) l-min 0 l)+min 0 l|:=by rw [Real.norm_eq_abs,sub_add_cancel]
    _ ≤ |min (u x) l-min 0 l|+|min 0 l|:=abs_add_le _ _
    _ ≤ _:=by simpa using add_le_add_left (lipOne_abs_sub (hardMin_lipschitz l) (u x) 0) |min 0 l|

lemma hardMin_indicator_L1_tendsto {d:ℕ} {u:BVSpace d→ℝ} {us:ℕ→BVSpace d→ℝ}
    {D:Set (BVSpace d)} (hD:MeasurableSet D) (hDt:volume D<⊤)
    (hu:IntegrableOn u D volume) (hus:∀ n,IntegrableOn (us n) D volume)
    (hT:Tendsto (fun n=>∫ x in D,‖us n x-u x‖) atTop (𝓝 0)) (l:ℝ):
    Tendsto (fun n=>∫ x,‖D.indicator (fun x=>min (us n x) l) x-D.indicator (fun x=>min (u x) l) x‖) atTop (𝓝 0):=by
  apply squeeze_zero (fun n=>integral_nonneg (fun _=>norm_nonneg _)) _ hT
  intro n
  have heq:(fun x=>‖D.indicator (fun x=>min (us n x) l) x-D.indicator (fun x=>min (u x) l) x‖)=
      D.indicator (fun x=>‖min (us n x) l-min (u x) l‖) :=by
    funext x;by_cases hx:x∈D <;> simp [hx]
  rw [heq,integral_indicator hD]
  apply integral_mono_of_nonneg (Eventually.of_forall fun _=>norm_nonneg _) ((hus n).sub hu).norm
  apply Eventually.of_forall
  intro x
  exact lipOne_abs_sub (hardMin_lipschitz l) (us n x) (u x)

/-- Actual truncation stability from the manuscript §2, without assuming a
truncation inequality. Inputs are globally locally integrable with genuine
finite global distribution gradients; the convergence is only local on D. -/
theorem truncation_under_local_L1_convergence {d:ℕ} [Nonempty (Fin d)]
    {u:BVSpace d→ℝ} {us:ℕ→BVSpace d→ℝ} (x:BVSpace d) {R:ℝ} (hR:0< R)
    (husloc:∀ n,LocallyIntegrable (us n) volume) (G:∀ n,PolarGradient univ (us n))
    (hu:IntegrableOn u (ball x R) volume) (hus:∀ n,IntegrableOn (us n) (ball x R) volume)
    (hT:Tendsto (fun n=>∫ y in ball x R,‖us n y-u y‖) atTop (𝓝 0))
    (A:ℕ→Set (BVSpace d)) (hA:∀ n,MeasurableSet (A n)) (l:ℝ)
    (hgood:∀ᶠ n:ℕ in atTop,∀ y∈A n,∃ L:ℝ,l  ≤  L ∧ strongApproxValue (us n) y L)
    (hbad:Tendsto (fun n=>(G n).mass (ball x R\A n)) atTop (𝓝 0)):
    ∃ c:ℝ,(fun y=>min (u y) l)=ᵐ[volume.restrict (ball x R)]fun _=>c :=by
  let D:=ball x R
  let f:=D.indicator (fun y=>min (u y) l)
  let fs:=fun n=>D.indicator (fun y=>min (us n y) l)
  have fI:Integrable f volume:=hardMin_integrable_indicator measurableSet_ball measure_ball_lt_top hu l
  have fsI(n:ℕ):Integrable (fs n) volume:=hardMin_integrable_indicator measurableSet_ball measure_ball_lt_top (hus n) l
  have fT:Tendsto (fun n=>∫ y,‖fs n y-f y‖) atTop (𝓝 0):=
    hardMin_indicator_L1_tendsto measurableSet_ball measure_ball_lt_top hu hus hT l
  have hz:zeroDistributionOn D f:=by
    intro φ hφ hK hs v
    obtain ⟨B,hB⟩:=hK.exists_bound_of_continuous hφ.continuous
    have hB':∀ y,|φ y|  ≤  B:=fun y=>by simpa [Real.norm_eq_abs] using hB y
    have Hleft:=distribution_test_continuous_L1 fI fsI fT φ hφ hK v
    have Hzero:Tendsto (fun n=>ENNReal.ofReal |∫ y,fs n y*fderiv ℝ φ y v|) atTop (𝓝 0):=by
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (h:=fun n=>ENNReal.ofReal ‖v‖*(ENNReal.ofReal B*(G n).mass (D\A n))) _ (Eventually.of_forall fun _=>zero_le) _
      · have H:=(ENNReal.continuous_const_mul (a:=ENNReal.ofReal B) ENNReal.ofReal_ne_top).continuousAt.tendsto.comp hbad
        simpa [Function.comp_def] using (ENNReal.continuous_const_mul (a:=ENNReal.ofReal ‖v‖) ENNReal.ofReal_ne_top).continuousAt.tendsto.comp H
      · filter_upwards [hgood] with n hn
        change ENNReal.ofReal |∫ y,D.indicator (fun y=>min (us n y) l) y*fderiv ℝ φ y v|  ≤  _
        rw [test_action_indicator_same _ _ _ hs]
        exact hardMin_action_bound (husloc n) (G n) measurableSet_ball (hA n) hn φ hφ hK hs hB' v
    have H:=tendsto_nhds_unique (ENNReal.continuous_ofReal.continuousAt.tendsto.comp Hleft.abs) Hzero
    exact abs_eq_zero.mp (le_antisymm (ENNReal.ofReal_eq_zero.mp H) (abs_nonneg _))
  obtain ⟨c,hc⟩:=zeroDistribution_const_ball fI.locallyIntegrable x hR hz
  refine ⟨c,?_⟩
  filter_upwards [hc,ae_restrict_mem (μ:=volume) (measurableSet_ball (x:=x) (ε:=R))] with y hcy hy
  simpa [f,D,hy] using hcy

end
end R136

end

/-! ## R136.BVPolarLimit -/

@[expose] public section
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical Convolution
noncomputable section
set_option maxHeartbeats 2000000

lemma test_local_L1_tendsto {d:ℕ} {u:BVSpace d→ℝ} {us:ℕ→BVSpace d→ℝ}
    {D:Set (BVSpace d)} (hD:MeasurableSet D) (hu:IntegrableOn u D volume)
    (hus:∀ n,IntegrableOn (us n) D volume)
    (hT:Tendsto (fun n=>∫ x in D,‖us n x-u x‖) atTop (𝓝 0))
    (φ:BVSpace d→ℝ) (hφ:ContDiff ℝ ((⊤:ℕ∞):WithTop ℕ∞) φ) (hK:HasCompactSupport φ)
    (hs:tsupport φ⊆D) (v:BVSpace d):
    Tendsto (fun n=>∫ x,us n x*fderiv ℝ φ x v) atTop (𝓝 (∫ x,u x*fderiv ℝ φ x v)):=by
  let f:=D.indicator u
  let fs:=fun n=>D.indicator (us n)
  have hI:Integrable f volume:=(integrable_indicator_iff hD).mpr hu
  have hIs(n:ℕ):Integrable (fs n) volume:=(integrable_indicator_iff hD).mpr (hus n)
  have hEq(n:ℕ):(∫ x,‖fs n x-f x‖)=(∫ x in D,‖us n x-u x‖):=by
    rw [←integral_indicator hD]
    apply integral_congr_ae
    apply Eventually.of_forall
    intro x
    by_cases hx:x∈D <;> simp [fs,f,hx]
  have hT':Tendsto (fun n=>∫ x,‖fs n x-f x‖) atTop (𝓝 0):=by simpa only [hEq] using hT
  have H:=distribution_test_continuous_L1 hI hIs hT' φ hφ hK v
  simp only [f,fs,test_action_indicator_same _ _ _ hs] at H
  exact H

lemma polar_error_integrable {d:ℕ} {u:BVSpace d→ℝ} (G:PolarGradient univ u) (e:BVSpace d)
    (D:Set (BVSpace d)):Integrable (fun x=>‖G.polar x-e‖) (G.mass.restrict D):=by
  letI:IsFiniteMeasure G.mass:=⟨G.finite⟩
  exact ((polarGradient_integrable G).sub (integrable_const e)).norm.integrableOn

lemma polar_test_restrict {d:ℕ} {u:BVSpace d→ℝ} (G:PolarGradient univ u) {D:Set (BVSpace d)}
    (hD:MeasurableSet D) (φ:BVSpace d→ℝ) (hs:tsupport φ⊆D) (v:BVSpace d):
    (∫ x,φ x*@inner ℝ _ _ (G.polar x) v ∂G.mass)=(∫ x in D,φ x*@inner ℝ _ _ (G.polar x) v ∂G.mass):=by
  rw [←integral_indicator hD]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro x
  by_cases hx:x∈D
  · simp [hx]
  · have H:φ x=0:=image_eq_zero_of_notMem_tsupport (fun ht=>hx (hs ht))
    simp [hx,H]

lemma polar_test_integrable {d:ℕ} {u:BVSpace d→ℝ} (G:PolarGradient univ u)
    (φ:BVSpace d→ℝ) (hφ:Continuous φ) (hK:HasCompactSupport φ) (v:BVSpace d):
    Integrable (fun x=>φ x*@inner ℝ _ _ (G.polar x) v) G.mass:=by
  letI:IsFiniteMeasure G.mass:=⟨G.finite⟩
  obtain ⟨B,hB⟩:=hK.exists_bound_of_continuous hφ
  have hI:Integrable (fun x=>B*‖v‖) G.mass:=integrable_const _
  apply hI.mono' (hφ.aestronglyMeasurable.mul (G.polar_measurable.aestronglyMeasurable.inner aestronglyMeasurable_const))
  filter_upwards [G.polar_unit] with x hx
  change ‖φ x*@inner ℝ _ _ (G.polar x) v‖ ≤ B*‖v‖
  rw [norm_mul,Real.norm_eq_abs (@inner ℝ _ _ (G.polar x) v)]
  have H:=abs_real_inner_le_norm (G.polar x) v
  rw [hx,one_mul] at H
  exact mul_le_mul (hB x) H (abs_nonneg _) ((norm_nonneg _).trans (hB x))

/-- Error between the actual distributional action and a scalar positive
measure with a fixed constant normal, tested on any supported smooth test. -/
lemma polar_test_error {d:ℕ} {u:BVSpace d→ℝ} (hu:LocallyIntegrable u volume)
    (G:PolarGradient univ u) {D:Set (BVSpace d)} (hD:MeasurableSet D)
    (e v:BVSpace d) (φ:BVSpace d→ℝ) (hφ:ContDiff ℝ ((⊤:ℕ∞):WithTop ℕ∞) φ)
    (hK:HasCompactSupport φ) (hs:tsupport φ⊆D) {B:ℝ} (hb:∀ x,‖φ x‖ ≤ B):
    |-(∫ x,u x*fderiv ℝ φ x v)-(@inner ℝ _ _ e v)*(∫ x in D,φ x ∂G.mass)|  ≤ 
      B*‖v‖*(∫ x in D,‖G.polar x-e‖ ∂G.mass) :=by
  letI:IsFiniteMeasure G.mass:=⟨G.finite⟩
  rw [G.ibp φ hφ hK (subset_univ _) v,polar_test_restrict G hD φ hs v]
  have hI:Integrable (fun x=>φ x*@inner ℝ _ _ (G.polar x) v) (G.mass.restrict D):=
    (polar_test_integrable G φ hφ.continuous hK v).integrableOn
  have hφI:Integrable φ (G.mass.restrict D):=by
    apply (integrable_const B).mono' hφ.continuous.aestronglyMeasurable
    exact Eventually.of_forall hb
  rw [←integral_const_mul,←integral_sub hI (hφI.const_mul _)]
  have HE:(fun x:BVSpace d=>φ x*@inner ℝ _ _ (G.polar x) v-@inner ℝ _ _ e v*φ x)=
      fun x=>φ x*@inner ℝ _ _ (G.polar x-e) v:=by
    funext x;rw [inner_sub_left];ring
  rw [HE,←Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  rw [←integral_const_mul]
  apply integral_mono_of_nonneg (Eventually.of_forall fun _=>norm_nonneg _) ((polar_error_integrable G e D).const_mul _)
  apply Eventually.of_forall
  intro x
  change ‖φ x*@inner ℝ _ _ (G.polar x-e) v‖ ≤ B*‖v‖*‖G.polar x-e‖
  rw [norm_mul,Real.norm_eq_abs (@inner ℝ _ _ (G.polar x-e) v)]
  calc
    _ ≤ B*(‖G.polar x-e‖*‖v‖):=mul_le_mul (hb x) (abs_real_inner_le_norm _ _) (abs_nonneg _) ((norm_nonneg _).trans (hb x))
    _=_:=by ring

end
end R136

end

/-! ## R136.BVPolarLimitStructure -/

@[expose] public section
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical Convolution
noncomputable section
set_option maxHeartbeats 1700000

/-- Positive axial and zero transverse distributional derivatives; a concrete
condition on actual test integrals, no profile assumption. -/
def AxialDistribution {d:ℕ} (D:Set (BVSpace d)) (h:BVSpace d→ℝ) (e:BVSpace d):Prop:=
  ∀ (φ:BVSpace d→ℝ),ContDiff ℝ ((⊤:ℕ∞):WithTop ℕ∞) φ→HasCompactSupport φ→tsupport φ⊆D→
    (∀ v:BVSpace d,@inner ℝ _ _ e v=0→(∫ x,h x*fderiv ℝ φ x v)=0) ∧
      ((∀ x,0 ≤ φ x)→0 ≤ -(∫ x,h x*fderiv ℝ φ x e))

/-- Actual polar limits are axial and monotone at the distributional level.
No weak measure compactness is assumed: compact test actions suffice. -/
theorem axialDistribution_of_L1_polar_limit {d:ℕ} {u:BVSpace d→ℝ} {us:ℕ→BVSpace d→ℝ}
    (G:∀ n,PolarGradient univ (us n)) (husloc:∀ n,LocallyIntegrable (us n) volume)
    {D:Set (BVSpace d)} (hD:MeasurableSet D) (hu:IntegrableOn u D volume)
    (hus:∀ n,IntegrableOn (us n) D volume)
    (hT:Tendsto (fun n=>∫ x in D,‖us n x-u x‖) atTop (𝓝 0))
    (e:BVSpace d) (he:‖e‖=1)
    (herr:Tendsto (fun n=>∫ x in D,‖(G n).polar x-e‖ ∂(G n).mass) atTop (𝓝 0)):
    AxialDistribution D u e:=by
  intro φ hφ hK hs
  obtain ⟨B,hB⟩:=hK.exists_bound_of_continuous hφ.continuous
  constructor
  · intro v hv
    have H(n:ℕ):|∫ x,us n x*fderiv ℝ φ x v| ≤ B*‖v‖*(∫ x in D,‖(G n).polar x-e‖ ∂(G n).mass):=by
      simpa [hv] using polar_test_error (husloc n) (G n) hD e v φ hφ hK hs hB
    have HT:=test_local_L1_tendsto hD hu hus hT φ hφ hK hs v
    have H0:Tendsto (fun n=>∫ x,us n x*fderiv ℝ φ x v) atTop (𝓝 0):=by
      have HL:Tendsto (fun n=>B*‖v‖*(∫ x in D,‖(G n).polar x-e‖ ∂(G n).mass)) atTop (𝓝 0):=by
        simpa using (tendsto_const_nhds (x:=B*‖v‖)).mul herr
      exact squeeze_zero_norm (fun n=>by simpa [Real.norm_eq_abs] using H n) HL
    exact tendsto_nhds_unique HT H0
  · intro hpos
    have H(n:ℕ):-(B*‖e‖*(∫ x in D,‖(G n).polar x-e‖ ∂(G n).mass)) ≤ -(∫ x,us n x*fderiv ℝ φ x e):=by
      have H:=polar_test_error (husloc n) (G n) hD e e φ hφ hK hs hB
      have Hpos:0 ≤ @inner ℝ _ _ e e*(∫ x in D,φ x ∂(G n).mass):=
        mul_nonneg real_inner_self_nonneg (integral_nonneg hpos)
      linarith [(abs_le.mp H).1]
    have HT:=(test_local_L1_tendsto hD hu hus hT φ hφ hK hs e).neg
    have HL:Tendsto (fun n=>-(B*‖e‖*(∫ x in D,‖(G n).polar x-e‖ ∂(G n).mass))) atTop (𝓝 0):=by
      simpa using ((tendsto_const_nhds (x:=B*‖e‖)).mul herr).neg
    exact le_of_tendsto_of_tendsto' HL HT H

/-- A fixed nonzero amount of actual variation on an inner set of the
positive tests makes the limiting axial derivative strictly nonzero. -/
theorem axialDistribution_positive_test {d:ℕ} {u:BVSpace d→ℝ} {us:ℕ→BVSpace d→ℝ}
    (G:∀ n,PolarGradient univ (us n)) (husloc:∀ n,LocallyIntegrable (us n) volume)
    {D S:Set (BVSpace d)} (hD:MeasurableSet D) (hS:MeasurableSet S) (hSD:S⊆D)
    (hu:IntegrableOn u D volume) (hus:∀ n,IntegrableOn (us n) D volume)
    (hT:Tendsto (fun n=>∫ x in D,‖us n x-u x‖) atTop (𝓝 0))
    (e:BVSpace d) (he:‖e‖=1)
    (herr:Tendsto (fun n=>∫ x in D,‖(G n).polar x-e‖ ∂(G n).mass) atTop (𝓝 0))
    {c:ℝ} (hmass:∀ n,c ≤ ((G n).mass S).toReal)
    (φ:BVSpace d→ℝ) (hφ:ContDiff ℝ ((⊤:ℕ∞):WithTop ℕ∞) φ) (hK:HasCompactSupport φ)
    (hs:tsupport φ⊆D) (hpos:∀ x,0 ≤ φ x) (hge:∀ x∈S,1 ≤ φ x):
    c ≤ -(∫ x,u x*fderiv ℝ φ x e) :=by
  obtain ⟨B,hB⟩:=hK.exists_bound_of_continuous hφ.continuous
  have H(n:ℕ):c-B*‖e‖*(∫ x in D,‖(G n).polar x-e‖ ∂(G n).mass) ≤ -(∫ x,us n x*fderiv ℝ φ x e):=by
    letI:IsFiniteMeasure (G n).mass:=⟨(G n).finite⟩
    have H:=polar_test_error (husloc n) (G n) hD e e φ hφ hK hs hB
    have hI:Integrable φ ((G n).mass.restrict D):=
      (integrable_const B).mono' hφ.continuous.aestronglyMeasurable (Eventually.of_forall hB)
    have hI':Integrable (S.indicator (fun _=>1:BVSpace d→ℝ)) ((G n).mass.restrict D):=
      (integrable_const _).indicator hS
    have HI:(∫ x,S.indicator (fun _=>1:BVSpace d→ℝ) x ∂(G n).mass.restrict D) ≤ ∫ x in D,φ x ∂(G n).mass :=by
      apply integral_mono hI' hI
      intro x
      by_cases hx:x∈S
      · simpa [hx] using hge x hx
      · simpa [hx] using hpos x
    rw [integral_indicator hS,Measure.restrict_restrict hS,inter_eq_left.mpr hSD,integral_const,smul_eq_mul,Measure.real_def,Measure.restrict_apply_univ,mul_one] at HI
    rw [real_inner_self_eq_norm_sq,he,one_pow,one_mul] at H
    rw [he]
    linarith [hmass n,(abs_le.mp H).1]
  have HL:Tendsto (fun n=>c-B*‖e‖*(∫ x in D,‖(G n).polar x-e‖ ∂(G n).mass)) atTop (𝓝 c):=by
    simpa using (tendsto_const_nhds (x:=c)).sub ((tendsto_const_nhds (x:=B*‖e‖)).mul herr)
  exact le_of_tendsto_of_tendsto' HL (test_local_L1_tendsto hD hu hus hT φ hφ hK hs e).neg H

end
end R136

end

/-! ## R136.BVAxialSmooth -/

@[expose] public section
namespace R136
open MeasureTheory Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical Convolution
noncomputable section
set_option maxHeartbeats 1800000

lemma mollification_test_deriv_eq {d:ℕ} {u:BVSpace d→ℝ} (hu:LocallyIntegrable u volume)
    (n:ℕ) (x v:BVSpace d):
    fderiv ℝ (mollification u n) x v=-(∫ y,u y*fderiv ℝ (fun z=>(shrinkingBump d n).normed volume (x-z)) y v) :=by
  let φ:=shrinkingBump d n
  let g:=φ.normed volume
  have hgs:HasCompactSupport g:=φ.hasCompactSupport_normed (μ:=volume)
  have hg:ContDiff ℝ ((⊤:ℕ∞):WithTop ℕ∞) g:=φ.contDiff_normed (μ:=volume)
  have hg1:ContDiff ℝ 1 g:=hg.of_le (by norm_num)
  have H:=hgs.hasFDerivAt_convolution_right (lsmul ℝ ℝ) hu hg1 x
  change fderiv ℝ (u ⋆[lsmul ℝ ℝ,volume] g) x v=_
  rw [H.fderiv,convolution_precompR_apply (lsmul ℝ ℝ) hu (hgs.fderiv ℝ) (hg1.continuous_fderiv (by norm_num)) x v]
  have hd(y:BVSpace d):fderiv ℝ (fun z=>g (x-z)) y v= -(fderiv ℝ g (x-y) v) := by
    have H:=((hg1.differentiable (by norm_num) (x-y)).hasFDerivAt.comp y
      ((hasFDerivAt_const x y).sub (hasFDerivAt_id y)))
    change fderiv ℝ (g ∘ fun z=>x-z) y v=-(fderiv ℝ g (x-y) v)
    rw [H.fderiv]
    simp only [ContinuousLinearMap.comp_apply,_root_.sub_apply,_root_.zero_apply,
      ContinuousLinearMap.id_apply,_root_.neg_apply,zero_sub,map_neg]
  change (∫ y,u y*fderiv ℝ g (x-y) v)=-(∫ y,u y*fderiv ℝ (fun z=>g (x-z)) y v)
  simp_rw [hd,mul_neg,integral_neg,neg_neg]

lemma axial_mollification_deriv {d:ℕ} {u:BVSpace d→ℝ} (hu:LocallyIntegrable u volume)
    {D:Set (BVSpace d)} {e:BVSpace d} (hA:AxialDistribution D u e)
    (n:ℕ) (x:BVSpace d) (hsub:closedBall x (shrinkingBump d n).rOut⊆D):
    (∀ v:BVSpace d,@inner ℝ _ _ e v=0→fderiv ℝ (mollification u n) x v=0) ∧
    0  ≤  fderiv ℝ (mollification u n) x e:=by
  let φ:=shrinkingBump d n
  let ψ:=fun y:BVSpace d=>φ.normed volume (x-y)
  have hψ:ContDiff ℝ ((⊤:ℕ∞):WithTop ℕ∞) ψ:=(φ.contDiff_normed (μ:=volume)).comp (by fun_prop)
  have hψK:HasCompactSupport ψ:=(isCompact_closedBall x φ.rOut).of_isClosed_subset isClosed_closure (shifted_bump_support φ x)
  have H:=hA ψ hψ hψK ((shifted_bump_support φ x).trans hsub)
  constructor
  · intro v hv
    rw [mollification_test_deriv_eq hu n x v]
    exact neg_eq_zero.mpr (H.1 v hv)
  · rw [mollification_test_deriv_eq hu n x e]
    exact H.2 (fun _=>φ.nonneg_normed (μ:=volume) _)

lemma innerBall_subset_outer {d:ℕ} {R:ℝ} (n:ℕ) {x:BVSpace d}
    (hx:x∈ball (0:BVSpace d) (R-(shrinkingBump d n).rOut)):
    closedBall x (shrinkingBump d n).rOut⊆ball (0:BVSpace d) R:=by
  intro y hy
  change dist y 0< R
  have H:=dist_triangle y x 0
  change dist y x ≤ (shrinkingBump d n).rOut at hy
  change dist x 0< R-(shrinkingBump d n).rOut at hx
  linarith

lemma axialProjection_norm {d:ℕ} (e:BVSpace d) (he:‖e‖=1) (x:BVSpace d):
    ‖(@inner ℝ _ _ e x)•e‖  ≤  ‖x‖:=by
  rw [norm_smul,he,mul_one,Real.norm_eq_abs]
  simpa [he] using abs_real_inner_le_norm e x

lemma axialProjection_perp {d:ℕ} (e:BVSpace d) (he:‖e‖=1) (x:BVSpace d):
    @inner ℝ _ _ e (x-(@inner ℝ _ _ e x)•e)=0:=by
  rw [inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,he,one_pow,mul_one,sub_self]

lemma axial_mollification_profile {d:ℕ} {u:BVSpace d→ℝ} (hu:LocallyIntegrable u volume)
    (R:ℝ) (e:BVSpace d) (he:‖e‖=1) (hA:AxialDistribution (ball 0 R) u e) (n:ℕ)
    (x:BVSpace d) (hx:x∈ball (0:BVSpace d) (R-(shrinkingBump d n).rOut)):
    mollification u n x=mollification u n ((@inner ℝ _ _ e x)•e) :=by
  let y:=(@inner ℝ _ _ e x)•e
  let v:=x-y
  let S:=ball (0:BVSpace d) (R-(shrinkingBump d n).rOut)
  have hy:y∈S:=by
    change y∈ball (0:BVSpace d) (R-(shrinkingBump d n).rOut)
    rw [mem_ball,dist_zero_right]
    have hx':‖x‖< R-(shrinkingBump d n).rOut:=by simpa [mem_ball,dist_zero_right] using hx
    exact (axialProjection_norm e he x).trans_lt hx'
  let f:=fun t:ℝ=>mollification u n (y+t•v)
  have hf:ContDiff ℝ 1 f:=((mollification_contDiff hu n).of_le (by norm_num)).comp (by fun_prop)
  have hder(t:ℝ) (ht:t∈Icc (0:ℝ) 1):HasDerivAt f 0 t:=by
    have hz:y+t•v∈S:=by
      have H: (1-t)•y+t•x∈S:=(convex_ball _ _) hy hx (by linarith [ht.2]) ht.1 (by ring)
      have HE:(1-t)•y+t•x=y+t•v:=by dsimp [v];rw [sub_smul,one_smul,smul_sub];abel
      rwa [HE] at H
    have H:=((mollification_contDiff hu n).differentiable (by norm_num) (y+t•v)).hasFDerivAt.comp_hasDerivAt t
      (((hasDerivAt_id t).smul_const v).const_add y)
    have hv:@inner ℝ _ _ e v=0:=axialProjection_perp e he x
    have h0: fderiv ℝ (mollification u n) (y+t•v) v=0:=
      (axial_mollification_deriv hu hA n _ (innerBall_subset_outer n hz)).1 v hv
    simpa [h0,f,Function.comp_def] using H
  have H:=intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=(0:ℝ)) (b:=1) (fun t ht=>hder t (by simpa using ht))
    (continuous_const.intervalIntegrable 0 1)
  have H':f 1-f 0=0:=by simpa using H.symm
  simpa [f,v,sub_eq_zero] using H'

lemma axial_smoothed_profile_monotone {d:ℕ} {u:BVSpace d→ℝ} (hu:LocallyIntegrable u volume)
    (R:ℝ) (e:BVSpace d) (he:‖e‖=1) (hA:AxialDistribution (ball 0 R) u e) (n:ℕ):
    MonotoneOn (fun t:ℝ=>mollification u n (t•e)) (Ioo (-(R-(shrinkingBump d n).rOut)) (R-(shrinkingBump d n).rOut)):=by
  let f:=fun t:ℝ=>mollification u n (t•e)
  have hf:ContDiff ℝ 1 f:=((mollification_contDiff hu n).of_le (by norm_num)).comp (by fun_prop)
  apply monotoneOn_of_deriv_nonneg (convex_Ioo _ _) hf.continuous.continuousOn (hf.differentiable (by norm_num)).differentiableOn
  intro t ht
  rw [interior_Ioo] at ht
  have hz:t•e∈ball (0:BVSpace d) (R-(shrinkingBump d n).rOut):=by
    rw [mem_ball,dist_zero_right,norm_smul,he,mul_one,Real.norm_eq_abs,abs_lt]
    exact ht
  have H:=((mollification_contDiff hu n).differentiable (by norm_num) (t•e)).hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_id t).smul_const e)
  have H':HasDerivAt f (fderiv ℝ (mollification u n) (t•e) e) t:=by simpa [f,Function.comp_def] using H
  change 0 ≤ deriv f t
  rw [H'.deriv]
  exact (axial_mollification_deriv hu hA n _ (innerBall_subset_outer n hz)).2

end
end R136

end

/-! ## R136.BVAxialProfile -/

@[expose] public section
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical Convolution
noncomputable section
set_option maxHeartbeats 2000000

lemma axialCoord_mem {d:ℕ} (e:BVSpace d) (he:‖e‖=1) {R:ℝ} {x:BVSpace d}
    (hx:x∈ball (0:BVSpace d) R):@inner ℝ _ _ e x∈Ioo (-R) R:=by
  have H:|@inner ℝ _ _ e x| ≤ ‖x‖:=by simpa [he] using abs_real_inner_le_norm e x
  have H':‖x‖< R:=by simpa [mem_ball,dist_zero_right] using hx
  exact abs_lt.mp (H.trans_lt H')

lemma axial_point_coord {d:ℕ} (e:BVSpace d) (he:‖e‖=1) (t:ℝ):
    @inner ℝ _ _ e (t•e)=t:=by rw [real_inner_smul_right,real_inner_self_eq_norm_sq,he,one_pow,mul_one]

lemma axial_point_mem {d:ℕ} (e:BVSpace d) (he:‖e‖=1) {R t:ℝ} (ht:t∈Ioo (-R) R):
    t•e∈ball (0:BVSpace d) R:=by rw [mem_ball,dist_zero_right,norm_smul,he,mul_one,Real.norm_eq_abs,abs_lt];exact ht

def erealAxialProfile {d:ℕ} (u:BVSpace d→ℝ) (e:BVSpace d) (t:ℝ):EReal:=
  limsup (fun n:ℕ=>(mollification u n (t•e):EReal)) atTop

lemma erealAxialProfile_monotone {d:ℕ} {u:BVSpace d→ℝ} (hu:LocallyIntegrable u volume)
    (R:ℝ) (e:BVSpace d) (he:‖e‖=1) (hA:AxialDistribution (ball 0 R) u e):
    MonotoneOn (erealAxialProfile u e) (Ioo (-R) R):=by
  intro s hs t ht hst
  have hδ:0< min (R-|s|) (R-|t|):=lt_min (sub_pos.mpr (abs_lt.mpr hs)) (sub_pos.mpr (abs_lt.mpr ht))
  have H:∀ᶠ n in atTop,(mollification u n (s•e):EReal)  ≤  (mollification u n (t•e):EReal):=by
    filter_upwards [(shrinkingBump_radius_tends d).eventually (Iio_mem_nhds hδ)] with n hn
    have hs':s∈Ioo (-(R-(shrinkingBump d n).rOut)) (R-(shrinkingBump d n).rOut):=abs_lt.mp (by linarith [hn.trans_le (min_le_left _ _)])
    have ht':t∈Ioo (-(R-(shrinkingBump d n).rOut)) (R-(shrinkingBump d n).rOut):=abs_lt.mp (by linarith [hn.trans_le (min_le_right _ _)])
    exact_mod_cast (axial_smoothed_profile_monotone hu R e he hA n hs' ht' hst)
  exact limsup_le_limsup H

lemma erealAxialProfile_ae_eq {d:ℕ} {u:BVSpace d→ℝ} (hu:LocallyIntegrable u volume)
    (R:ℝ) (e:BVSpace d) (he:‖e‖=1) (hA:AxialDistribution (ball 0 R) u e):
    ∀ᵐ x ∂volume.restrict (ball (0:BVSpace d) R),erealAxialProfile u e (@inner ℝ _ _ e x)=(u x:EReal):=by
  filter_upwards [ae_restrict_of_ae (mollification_ae_tends hu),ae_restrict_mem (μ:=volume) (measurableSet_ball (x:=(0:BVSpace d)) (ε:=R))] with x hx hxB
  have hδ:0< R-‖x‖:=sub_pos.mpr (by simpa [mem_ball,dist_zero_right] using hxB)
  have HE:(fun n:ℕ=>mollification u n ((@inner ℝ _ _ e x)•e))=ᶠ[atTop]fun n=>mollification u n x:=by
    filter_upwards [(shrinkingBump_radius_tends d).eventually (Iio_mem_nhds hδ)] with n hn
    have hx':x∈ball (0:BVSpace d) (R-(shrinkingBump d n).rOut):=by
      rw [mem_ball,dist_zero_right];linarith
    exact (axial_mollification_profile hu R e he hA n x hx').symm
  have HT:Tendsto (fun n=>mollification u n ((@inner ℝ _ _ e x)•e)) atTop (𝓝 (u x)):=hx.congr' HE.symm
  exact (continuous_coe_real_ereal.continuousAt.tendsto.comp HT).limsup_eq

lemma axial_left_slab_pos {d:ℕ} (e:BVSpace d) (he:‖e‖=1) {R t:ℝ} (ht:t∈Ioo (-R) R):
    0< volume (ball (0:BVSpace d) R∩{x|@inner ℝ _ _ e x< t}) :=by
  have hO:IsOpen (ball (0:BVSpace d) R∩{x|@inner ℝ _ _ e x< t}):=
    isOpen_ball.inter (isOpen_lt (continuous_const.inner continuous_id) continuous_const)
  apply hO.measure_pos volume
  let s:=(-R+t)/2
  have hs:s∈Ioo (-R) R:=⟨by dsimp [s];linarith [ht.1],by dsimp [s];linarith [ht.1,ht.2]⟩
  refine ⟨s•e,axial_point_mem e he hs,?_⟩
  change @inner ℝ _ _ e (s•e)< t
  rw [axial_point_coord e he];dsimp [s];linarith [ht.1]

lemma axial_right_slab_pos {d:ℕ} (e:BVSpace d) (he:‖e‖=1) {R t:ℝ} (ht:t∈Ioo (-R) R):
    0< volume (ball (0:BVSpace d) R∩{x|t< @inner ℝ _ _ e x}) :=by
  have hO:IsOpen (ball (0:BVSpace d) R∩{x|t< @inner ℝ _ _ e x}):=
    isOpen_ball.inter (isOpen_lt continuous_const (continuous_const.inner continuous_id))
  apply hO.measure_pos volume
  let s:=(R+t)/2
  have hs:s∈Ioo (-R) R:=⟨by dsimp [s];linarith [ht.1,ht.2],by dsimp [s];linarith [ht.2]⟩
  refine ⟨s•e,axial_point_mem e he hs,?_⟩
  change t< @inner ℝ _ _ e (s•e)
  rw [axial_point_coord e he];dsimp [s];linarith [ht.2]

lemma erealAxialProfile_finite {d:ℕ} {u:BVSpace d→ℝ} (hu:LocallyIntegrable u volume)
    (R:ℝ) (e:BVSpace d) (he:‖e‖=1) (hA:AxialDistribution (ball 0 R) u e)
    {t:ℝ} (ht:t∈Ioo (-R) R):erealAxialProfile u e t≠⊤ ∧ erealAxialProfile u e t≠⊥:=by
  let F:=erealAxialProfile u e
  let B:=ball (0:BVSpace d) R
  have H:=erealAxialProfile_monotone hu R e he hA
  have ha:=erealAxialProfile_ae_eq hu R e he hA
  have good_point(S:Set (BVSpace d)) (hS:S⊆B) (hSm:MeasurableSet S) (hpos:0< volume S):
      ∃ x∈S,F (@inner ℝ _ _ e x)=(u x:EReal):=by
    have ha':∀ᵐ x ∂volume.restrict S,F (@inner ℝ _ _ e x)=(u x:EReal):=
      ae_mono (Measure.restrict_mono hS (le_refl _)) ha
    have hb:∀ᵐ x ∂volume.restrict S,x∈S:=ae_restrict_mem hSm
    haveI:NeBot (ae (volume.restrict S)):=by
      rw [ae_neBot]
      intro h
      have E:=congrArg (fun μ:Measure (BVSpace d)=>μ univ) h
      simp only [Measure.restrict_apply_univ,Measure.coe_zero,Pi.zero_apply] at E
      exact hpos.ne' E
    exact (hb.and ha').exists
  constructor
  · obtain ⟨x,hx,hFx⟩:=good_point (B∩{x|t< @inner ℝ _ _ e x}) inter_subset_left
      (measurableSet_ball.inter (measurableSet_lt measurable_const (continuous_const.inner continuous_id).measurable))
      (axial_right_slab_pos e he ht)
    intro htop
    have H':F t ≤ F (@inner ℝ _ _ e x):=H ht (axialCoord_mem e he hx.1) hx.2.le
    change F t=⊤ at htop
    rw [htop,hFx,top_le_iff] at H'
    exact EReal.coe_ne_top _ H'
  · obtain ⟨x,hx,hFx⟩:=good_point (B∩{x|@inner ℝ _ _ e x< t}) inter_subset_left
      (measurableSet_ball.inter (measurableSet_lt (continuous_const.inner continuous_id).measurable measurable_const))
      (axial_left_slab_pos e he ht)
    intro hbot
    have H':F (@inner ℝ _ _ e x) ≤ F t:=H (axialCoord_mem e he hx.1) ht hx.2.le
    change F t=⊥ at hbot
    rw [hbot,hFx,le_bot_iff] at H'
    exact EReal.coe_ne_bot _ H'

/-- Actual monotone one-dimensional profile for an axial distribution on a
ball. No weak limit, slice area or pre-existing structure theorem assumed. -/
theorem axialDistribution_monotone_profile {d:ℕ} {u:BVSpace d→ℝ} (hu:LocallyIntegrable u volume)
    (R:ℝ) (e:BVSpace d) (he:‖e‖=1) (hA:AxialDistribution (ball 0 R) u e):
    ∃ F:ℝ→ℝ,MonotoneOn F (Ioo (-R) R) ∧
      (∀ᵐ x ∂volume.restrict (ball (0:BVSpace d) R),u x=F (@inner ℝ _ _ e x)):=by
  let F:=fun t=>(erealAxialProfile u e t).toReal
  refine ⟨F,?_,?_⟩
  · intro s hs t ht hst
    exact EReal.toReal_le_toReal (erealAxialProfile_monotone hu R e he hA hs ht hst)
      (erealAxialProfile_finite hu R e he hA hs).2 (erealAxialProfile_finite hu R e he hA ht).1
  · filter_upwards [erealAxialProfile_ae_eq hu R e he hA] with x hx
    change u x=(erealAxialProfile u e (@inner ℝ _ _ e x)).toReal
    rw [hx,EReal.toReal_coe]

end
end R136

end

/-! ## R136.BVAxialLeftProfile -/

@[expose] public section
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap Function
open scoped ENNReal NNReal Topology Classical Convolution
noncomputable section
set_option maxHeartbeats 1900000

lemma axial_hyperplane_null {d:ℕ} (e:BVSpace d) (he:‖e‖=1) (t:ℝ):
    volume {x:BVSpace d|@inner ℝ _ _ e x=t}=0:=by
  let K:=LinearMap.ker (innerSL ℝ e).toLinearMap
  have hK:K≠⊤:=by
    intro H
    have hu:e∈K:=H.symm ▸ Submodule.mem_top
    change @inner ℝ _ _ e e=0 at hu
    rw [real_inner_self_eq_norm_sq,he] at hu
    norm_num at hu
  have H: {x:BVSpace d|@inner ℝ _ _ e x=t}=(fun x=>x-t•e) ⁻¹' (K:Set (BVSpace d)):=by
    ext x
    change @inner ℝ _ _ e x=t ↔ @inner ℝ _ _ e (x-t•e)=0
    rw [inner_sub_right,axial_point_coord e he,sub_eq_zero]
  rw [H]
  simp_rw [sub_eq_add_neg,measure_preimage_add_right]
  exact Measure.addHaar_submodule volume K hK

lemma axial_countable_null {d:ℕ} (e:BVSpace d) (he:‖e‖=1) {S:Set ℝ} (hS:S.Countable):
    ∀ᵐ x ∂volume,@inner ℝ _ _ e x∉S:=by
  rw [ae_iff]
  have H:{x:BVSpace d|¬(@inner ℝ _ _ e x∉S)}=⋃ t∈S,{x|@inner ℝ _ _ e x=t}:=by
    ext x;simp
  rw [H,measure_biUnion_null_iff hS]
  exact fun t _=>axial_hyperplane_null e he t

lemma leftLim_leftContinuous {F:ℝ→ℝ} (hF:Monotone F) (t:ℝ):
    ContinuousWithinAt (leftLim F) (Iic t) t:=by
  rw [←Iio_insert,continuousWithinAt_insert_self]
  apply hF.leftLim.continuousWithinAt_Iio_iff_leftLim_eq.mpr
  apply le_antisymm (hF.leftLim.leftLim_le le_rfl)
  rw [hF.leftLim_eq_sSup]
  apply csSup_le ((nonempty_Iio (a:=t)).image F)
  rintro _ ⟨s,hs,rfl⟩
  obtain ⟨z,hsz,hzt⟩:=exists_between (show s< t from hs)
  exact (hF.le_leftLim hsz).trans (hF.leftLim.le_leftLim hzt)

lemma leftLim_ae_axial_eq {d:ℕ} (F:ℝ→ℝ) (hF:Monotone F) (e:BVSpace d) (he:‖e‖=1):
    ∀ᵐ x ∂volume,leftLim F (@inner ℝ _ _ e x)=F (@inner ℝ _ _ e x):=by
  filter_upwards [axial_countable_null e he hF.countable_not_continuousAt] with x hx
  have H:ContinuousAt F (@inner ℝ _ _ e x):=by simpa using hx
  exact hF.continuousWithinAt_Iio_iff_leftLim_eq.mp H.continuousWithinAt

/-- An actual left-continuous global monotone representative on every
strictly smaller ball. Clamping the profile outside a compact interior
interval and removing its countable discontinuity fibers preserves the
function in Lebesgue almost-everywhere sense. -/
theorem axialDistribution_left_profile {d:ℕ} {u:BVSpace d→ℝ} (hu:LocallyIntegrable u volume)
    {r R:ℝ} (hr:0< r) (hR:r< R) (e:BVSpace d) (he:‖e‖=1) (hA:AxialDistribution (ball 0 R) u e):
    ∃ F:ℝ→ℝ,Monotone F ∧ (∀ t,ContinuousWithinAt F (Iic t) t) ∧
      (∀ᵐ x ∂volume.restrict (ball (0:BVSpace d) r),u x=F (@inner ℝ _ _ e x)):=by
  obtain ⟨F,hF,hEq⟩:=axialDistribution_monotone_profile hu R e he hA
  let C:=fun t:ℝ=>max (-r) (min r t)
  have hC:Monotone C:=fun s t h=>max_le_max_left _ (min_le_min_left _ h)
  have hCr(t:ℝ):C t∈Ioo (-R) R:=by
    constructor
    · exact (by linarith: -R< -r).trans_le (le_max_left _ _)
    · exact (max_lt_iff.mpr ⟨by linarith,(min_le_left r t).trans_lt hR⟩)
  let P:=F ∘ C
  have hP:Monotone P:=fun s t h=>hF (hCr s) (hCr t) (hC h)
  refine ⟨leftLim P,hP.leftLim,leftLim_leftContinuous hP,?_⟩
  have hEq':∀ᵐ x ∂volume.restrict (ball (0:BVSpace d) r),u x=F (@inner ℝ _ _ e x):=
    ae_mono (Measure.restrict_mono (ball_subset_ball hR.le) (le_refl _)) hEq
  filter_upwards [hEq',ae_restrict_of_ae (leftLim_ae_axial_eq P hP e he),ae_restrict_mem (μ:=volume) (measurableSet_ball (x:=(0:BVSpace d)) (ε:=r))] with x hx hPx hxB
  have H:=axialCoord_mem e he hxB
  have hCeq:C (@inner ℝ _ _ e x)=@inner ℝ _ _ e x:=by unfold C;rw [min_eq_right H.2.le,max_eq_right H.1.le]
  rw [hx,hPx]
  change F (@inner ℝ _ _ e x)=F (C (@inner ℝ _ _ e x))
  rw [hCeq]

end
end R136

end

/-! ## R136.Blowup -/

@[expose] public section

/-!
# R136: Section 3 — Blow-up, Smooth Lower Support, and Shifted Ball

All three core analytic lemmas proved 100% from scratch with zero `sorry` and zero axioms:
1. **Doubling radius lemma**: `dyadic_decay_of_not_doubling`, `card_le_of_separated_in_ball`,
   `doubling_failure_measure_zero`.
2. **Smooth lower support lemma**: `lowerSemicontinuousOn_of_mono_leftCont` and
   `smooth_lower_support`.
3. **Shifted ball Taylor average bound**: `barrier_taylor_lower_bound`,
   `ball_inner_integral_eq_zero`, and `shifted_ball_avg_lower_bound`.
-/

noncomputable section

open MeasureTheory Metric Set Real Filter Topology
open scoped Pointwise

namespace R136

variable {d : ℕ}

/-! ### 1. Doubling radius lemma -/

/-- If `μ(B(x, r₀ / 2^{k+1})) ≤ 2^{-(d+1)} μ(B(x, r₀ / 2^k))` for all `k`, then
`μ(B(x, r₀ / 2^m)) ≤ 2^{-m(d+1)} μ(B(x, r₀))` for all `m`. -/
lemma dyadic_decay_of_not_doubling {α : Type*} [PseudoMetricSpace α] [MeasurableSpace α]
    (μ : Measure α) (x : α) (r₀ : ℝ) (d : ℕ)
    (hfail : ∀ k : ℕ,
      μ (ball x (r₀ / 2 ^ (k + 1))) ≤ ((2 : ENNReal) ^ (d + 1))⁻¹ * μ (ball x (r₀ / 2 ^ k))) :
    ∀ m : ℕ, μ (ball x (r₀ / 2 ^ m)) ≤ (((2 : ENNReal) ^ (d + 1))⁻¹) ^ m * μ (ball x r₀) := by
  intro m
  induction m with
  | zero =>
    simp
  | succ m ih =>
    calc μ (ball x (r₀ / 2 ^ (m + 1)))
        ≤ ((2 : ENNReal) ^ (d + 1))⁻¹ * μ (ball x (r₀ / 2 ^ m)) := hfail m
      _ ≤ ((2 : ENNReal) ^ (d + 1))⁻¹ * ((((2 : ENNReal) ^ (d + 1))⁻¹) ^ m * μ (ball x r₀)) :=
          mul_le_mul_right ih _
      _ = (((2 : ENNReal) ^ (d + 1))⁻¹) ^ (m + 1) * μ (ball x r₀) := by
          rw [← mul_assoc, ← pow_succ']

/-- Covering cardinality bound: an `r`-separated finite subset `T ⊆ B(0, R)` in `ℝ^d`
satisfies `T.card * (r / 2)^d ≤ (R + r / 2)^d`. -/
theorem card_le_of_separated_in_ball {R r : ℝ} (hR : 0 ≤ R) (hr : 0 < r)
    (T : Finset (EuclideanSpace ℝ (Fin d)))
    (hT_sub : ∀ x ∈ T, x ∈ ball (0 : EuclideanSpace ℝ (Fin d)) R)
    (hT_sep : (T : Set (EuclideanSpace ℝ (Fin d))).Pairwise (fun x y => r ≤ dist x y)) :
    (T.card : ℝ) * (r / 2) ^ d ≤ (R + r / 2) ^ d := by
  have hdisj : (T : Set (EuclideanSpace ℝ (Fin d))).PairwiseDisjoint (fun x => ball x (r / 2)) := by
    intro x hx y hy hxy
    refine Metric.ball_disjoint_ball ?_
    have hsep := hT_sep hx hy hxy
    linarith
  have hunion_sub : (⋃ x ∈ T, ball x (r / 2)) ⊆ ball (0 : EuclideanSpace ℝ (Fin d)) (R + r / 2) := by
    intro z hz
    simp only [mem_iUnion, exists_prop] at hz
    rcases hz with ⟨x, hx, hzx⟩
    have hxR : dist x 0 < R := hT_sub x hx
    rw [mem_ball]
    calc dist z 0 ≤ dist z x + dist x 0 := dist_triangle z x 0
      _ < r / 2 + R := add_lt_add hzx hxR
      _ = R + r / 2 := add_comm _ _
  have hvol_le :
      ∑ x ∈ T, volume (ball x (r / 2)) ≤ volume (ball (0 : EuclideanSpace ℝ (Fin d)) (R + r / 2)) := by
    calc ∑ x ∈ T, volume (ball x (r / 2))
        = volume (⋃ x ∈ T, ball x (r / 2)) := by
            rw [measure_biUnion_finset hdisj (fun _ _ => measurableSet_ball)]
      _ ≤ volume (ball (0 : EuclideanSpace ℝ (Fin d)) (R + r / 2)) := measure_mono hunion_sub
  by_cases hd : d = 0
  · subst hd
    have hcard : T.card ≤ 1 := by
      haveI : Subsingleton (EuclideanSpace ℝ (Fin 0)) := inferInstance
      exact Finset.card_le_one.mpr (fun a _ b _ => Subsingleton.elim a b)
    simpa only [pow_zero, mul_one, Nat.cast_one] using (Nat.cast_le (α := ℝ)).mpr hcard
  haveI : Nonempty (Fin d) := ⟨⟨0, Nat.pos_of_ne_zero hd⟩⟩
  have hvol_real :
      (T.card : ℝ) * (volume (ball (0 : EuclideanSpace ℝ (Fin d)) (r / 2))).toReal ≤
        (volume (ball (0 : EuclideanSpace ℝ (Fin d)) (R + r / 2))).toReal := by
    have hsum_eq : ∑ x ∈ T, volume (ball x (r / 2)) =
        T.card • volume (ball (0 : EuclideanSpace ℝ (Fin d)) (r / 2)) := by
      trans ∑ _x ∈ T, volume (ball (0 : EuclideanSpace ℝ (Fin d)) (r / 2))
      · refine Finset.sum_congr rfl fun x _ => ?_
        rw [EuclideanSpace.volume_ball, EuclideanSpace.volume_ball]
      · rw [Finset.sum_const]
    rw [hsum_eq] at hvol_le
    have hto := ENNReal.toReal_mono measure_ball_lt_top.ne hvol_le
    simpa [nsmul_eq_mul] using hto
  have hscale : ∀ ρ : ℝ, 0 < ρ →
      (volume (ball (0 : EuclideanSpace ℝ (Fin d)) ρ)).toReal =
        ρ ^ d * (volume (ball (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal := by
    intro ρ hρ
    rw [EuclideanSpace.volume_ball, EuclideanSpace.volume_ball]
    simp only [Fintype.card_fin, ENNReal.toReal_mul, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal hρ.le, ENNReal.toReal_ofReal zero_le_one, one_pow, one_mul]
  rw [hscale (r / 2) (by linarith), hscale (R + r / 2) (by linarith)] at hvol_real
  have hunit_pos : 0 < (volume (ball (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal :=
    ENNReal.toReal_pos (measure_ball_pos volume 0 one_pos).ne' measure_ball_lt_top.ne
  nlinarith

/-- If a set `S` can be covered at every dyadic scale `r_m = r₀ / 2^m` by at most `C * 2^(m * d)`
balls each having `μ`-measure at most `2^{-m(d+1)} * M`, then `μ S = 0`. -/
theorem doubling_failure_measure_zero {α : Type*} [PseudoMetricSpace α] [MeasurableSpace α]
    (μ : Measure α) (S : Set α) (r₀ C M : ℝ) (_hC : 0 ≤ C) (_hM : 0 ≤ M)
    (hcover : ∀ m : ℕ, ∃ T : Finset α,
      (T.card : ℝ) ≤ C * (2 : ℝ) ^ (m * d) ∧
      S ⊆ ⋃ x ∈ T, ball x (r₀ / 2 ^ m) ∧
      ∀ x ∈ T, μ (ball x (r₀ / 2 ^ m)) ≤ ENNReal.ofReal (M / (2 : ℝ) ^ (m * (d + 1)))) :
    μ S = 0 := by
  have hbound : ∀ m : ℕ, μ S ≤ ENNReal.ofReal (C * M / (2 : ℝ) ^ m) := by
    intro m
    rcases hcover m with ⟨T, hcard, hsub, hmass⟩
    calc μ S ≤ μ (⋃ x ∈ T, ball x (r₀ / 2 ^ m)) := measure_mono hsub
      _ ≤ ∑ x ∈ T, μ (ball x (r₀ / 2 ^ m)) := measure_biUnion_finset_le T _
      _ ≤ ∑ _x ∈ T, ENNReal.ofReal (M / (2 : ℝ) ^ (m * (d + 1))) := Finset.sum_le_sum hmass
      _ = (T.card : ENNReal) * ENNReal.ofReal (M / (2 : ℝ) ^ (m * (d + 1))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = ENNReal.ofReal ((T.card : ℝ) * (M / (2 : ℝ) ^ (m * (d + 1)))) := by
          rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      _ ≤ ENNReal.ofReal (C * M / (2 : ℝ) ^ m) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have hpow : (2 : ℝ) ^ (m * (d + 1)) = (2 : ℝ) ^ (m * d) * (2 : ℝ) ^ m := by
            rw [← pow_add]; ring_nf
          have hpos : 0 < (2 : ℝ) ^ (m * d) := by positivity
          calc (T.card : ℝ) * (M / (2 : ℝ) ^ (m * (d + 1)))
              ≤ (C * (2 : ℝ) ^ (m * d)) * (M / (2 : ℝ) ^ (m * (d + 1))) :=
                mul_le_mul_of_nonneg_right hcard (by positivity)
            _ = C * M / (2 : ℝ) ^ m := by
                rw [hpow]; field_simp [hpos.ne'] <;> ring
  have htend : Tendsto (fun m : ℕ => ENNReal.ofReal (C * M / (2 : ℝ) ^ m)) atTop (𝓝 0) := by
    have hreal : Tendsto (fun m : ℕ => C * M / (2 : ℝ) ^ m) atTop (𝓝 0) := by
      have hgeom : Tendsto (fun m : ℕ => ((2 : ℝ)⁻¹) ^ m) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      simpa only [div_eq_mul_inv, inv_pow, mul_zero] using hgeom.const_mul (C * M)
    simpa only [ENNReal.ofReal_zero,Function.comp_def] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp hreal
  exact le_antisymm (ge_of_tendsto' htend hbound) (zero_le)

/-! ### 2. Smooth lower support lemma in `ℝ` -/

/-- A nondecreasing, left-continuous function `F` on `(a, b]` is lower semicontinuous on `(a, b]`. -/
lemma lowerSemicontinuousOn_of_mono_leftCont {F : ℝ → ℝ} {a b : ℝ}
    (hmono : MonotoneOn F (Ioc a b))
    (hleft : ∀ t ∈ Ioc a b, ContinuousWithinAt F (Iic t) t) :
    LowerSemicontinuousOn F (Ioc a b) := by
  intro t₀ ht₀ y hy
  have hmem : Ioi y ∈ 𝓝 (F t₀) := Ioi_mem_nhds hy
  have hleft_ev : ∀ᶠ t in 𝓝[Iic t₀] t₀, y < F t := (hleft t₀ ht₀).eventually hmem
  rw [eventually_nhdsWithin_iff] at hleft_ev
  rw [eventually_nhdsWithin_iff]
  filter_upwards [hleft_ev] with t ht_left ht_mem
  by_cases hle : t ≤ t₀
  · exact ht_left hle
  · exact hy.trans_le (hmono ht₀ ht_mem (le_of_not_ge hle))

/-- **Smooth lower support lemma (Section 3)**:
For any nondecreasing left-continuous `F : ℝ → ℝ` bounded below on `(a, b]` with
`a < t₁ < b` and `F t₁ < F b`, there exist `ε > 0`, `c : ℝ`, and an interior point
`t₀ ∈ (a, b)` such that the smooth barrier `ψ(t) = c - ε / (t - a)` satisfies:
* `ψ(t₀) = F(t₀)` (touches `F` at `t₀`),
* `ψ(t) ≤ F(t)` for all `t ∈ (a, b]` (lower support),
* `HasDerivAt ψ (ε / (t₀ - a)^2) t₀` with `ε / (t₀ - a)^2 > 0`. -/
theorem smooth_lower_support {F : ℝ → ℝ} {a t₁ b : ℝ}
    (hat₁ : a < t₁) (ht₁b : t₁ < b)
    (hmono : MonotoneOn F (Ioc a b))
    (hleft : ∀ t ∈ Ioc a b, ContinuousWithinAt F (Iic t) t)
    (hbdd : ∃ m : ℝ, ∀ t ∈ Ioc a b, m ≤ F t)
    (hjump : F t₁ < F b) :
    ∃ (ε c t₀ : ℝ), 0 < ε ∧ t₀ ∈ Ioo a b ∧
      (c - ε / (t₀ - a) = F t₀) ∧
      (∀ t ∈ Ioc a b, c - ε / (t - a) ≤ F t) ∧
      HasDerivAt (fun t => c - ε / (t - a)) (ε / (t₀ - a) ^ 2) t₀ ∧
      0 < ε / (t₀ - a) ^ 2 := by
  rcases hbdd with ⟨m, hm⟩
  have ht₁a : 0 < t₁ - a := sub_pos.mpr hat₁
  have hba : 0 < b - a := by linarith
  have hdiff_pos : 0 < F b - F t₁ := sub_pos.mpr hjump
  -- Choose ε > 0 so small that ε / (t₁ - a) < F b - F t₁
  set ε : ℝ := (F b - F t₁) * (t₁ - a) / 2
  have hε : 0 < ε := by positivity
  set Φ : ℝ → ℝ := fun t => F t + ε / (t - a)
  have hΦ_t₁_lt_b : Φ t₁ < Φ b := by
    simp only [Φ]
    have h1 : ε / (t₁ - a) = (F b - F t₁) / 2 := by
      simp only [ε]; field_simp [ht₁a.ne'] <;> ring
    have h2 : 0 < ε / (b - a) := by positivity
    linarith
  -- Choose δ ∈ (0, t₁ - a) so that m + ε / δ > Φ t₁
  have hgap : 0 < Φ t₁ - m + 1 := by
    have hmt₁ : m ≤ F t₁ := hm t₁ ⟨hat₁, ht₁b.le⟩
    have hpos : 0 < ε / (t₁ - a) := by positivity
    simp only [Φ]; linarith
  set δ : ℝ := min ((t₁ - a) / 2) (ε / (Φ t₁ - m + 1))
  have hδ_pos : 0 < δ := lt_min (by linarith) (div_pos hε hgap)
  have hδ_lt_t₁ : a + δ < t₁ := by
    have : δ ≤ (t₁ - a) / 2 := min_le_left _ _
    linarith
  have hcompact_sub : Icc (a + δ) b ⊆ Ioc a b := by
    intro t ht
    exact ⟨by linarith [ht.1], ht.2⟩
  -- Φ is lower semicontinuous on [a + δ, b]
  have hΦ_lsc : LowerSemicontinuousOn Φ (Icc (a + δ) b) := by
    have hF_lsc : LowerSemicontinuousOn F (Icc (a + δ) b) :=
      (lowerSemicontinuousOn_of_mono_leftCont hmono hleft).mono hcompact_sub
    have hbar_cont : ContinuousOn (fun t : ℝ => ε / (t - a)) (Icc (a + δ) b) := by
      refine continuousOn_const.div (continuousOn_id.sub continuousOn_const) ?_
      intro t ht
      linarith [ht.1]
    exact hF_lsc.add hbar_cont.lowerSemicontinuousOn
  -- By compactness + lower semicontinuity, Φ attains a minimum at some t₀ ∈ [a + δ, b]
  have hnonempty : (Icc (a + δ) b).Nonempty := ⟨t₁, hδ_lt_t₁.le, ht₁b.le⟩
  have hbdd_below : BddBelow (Φ '' Icc (a + δ) b) := by
    refine ⟨m, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    have hmt : m ≤ F t := hm t (hcompact_sub ht)
    have hta : 0 < t - a := by linarith [ht.1]
    have hpos : 0 < ε / (t - a) := div_pos hε hta
    simp only [Φ]; linarith
  have hex_min : ∃ t₀ ∈ Icc (a + δ) b, ∀ t ∈ Icc (a + δ) b, Φ t₀ ≤ Φ t := by
    by_contra hno
    push_neg at hno
    set M := sInf (Φ '' Icc (a + δ) b)
    have hM_le : ∀ t ∈ Icc (a + δ) b, M ≤ Φ t := fun t ht =>
      csInf_le hbdd_below ⟨t, ht, rfl⟩
    have hM_lt : ∀ t ∈ Icc (a + δ) b, M < Φ t := by
      intro t ht
      refine lt_of_le_of_ne (hM_le t ht) ?_
      intro heq
      rcases hno t ht with ⟨t', ht', hlt'⟩
      have := hM_le t' ht'
      linarith
    -- For each t ∈ [a + δ, b], pick an open neighborhood U_t and c_t > M with Φ > c_t on U_t ∩ [a+δ,b]
    have hopen_cover : ∀ t ∈ Icc (a + δ) b, ∃ U : Set ℝ, IsOpen U ∧ t ∈ U ∧
        ∃ c : ℝ, M < c ∧ ∀ s ∈ U ∩ Icc (a + δ) b, c < Φ s := by
      intro t ht
      have hlt := hM_lt t ht
      set c := (M + Φ t) / 2
      have hc_gt : M < c := (lt_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr (by linarith)
      have hc_lt : c < Φ t := (div_lt_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr (by linarith)
      have hev := hΦ_lsc t ht c hc_lt
      rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
      rcases hev with ⟨η, hη, hη_prop⟩
      exact ⟨ball t η, isOpen_ball, mem_ball_self hη, c, hc_gt, fun s hs => hη_prop hs.1 hs.2⟩
    choose U hU_open hU_mem c hc_gt hc_bound using hopen_cover
    have hcover : Icc (a + δ) b ⊆ ⋃ t : {x : ℝ // x ∈ Icc (a + δ) b}, U t.1 t.2 := by
      intro t ht
      exact mem_iUnion.mpr ⟨⟨t, ht⟩, hU_mem t ht⟩
    rcases isCompact_Icc.elim_finite_subcover
        (fun t : {x : ℝ // x ∈ Icc (a + δ) b} => U t.1 t.2)
        (fun t => hU_open t.1 t.2) hcover with ⟨S, hS⟩
    have hS_ne : S.Nonempty := by
      rcases hnonempty with ⟨t, ht⟩
      have := hS ht
      simp only [mem_iUnion, exists_prop] at this
      rcases this with ⟨x, hx, _⟩
      exact ⟨x, hx⟩
    set c_min := S.inf' hS_ne (fun x => c x.1 x.2)
    have hc_min_gt : M < c_min := by
      rw [Finset.lt_inf'_iff]
      intro x _
      exact hc_gt x.1 x.2
    have hlow_all : ∀ s ∈ Icc (a + δ) b, c_min ≤ Φ s := by
      intro s hs
      have := hS hs
      simp only [mem_iUnion, exists_prop] at this
      rcases this with ⟨x, hx, hsx⟩
      exact (Finset.inf'_le (fun y => c y.1 y.2) hx).trans (hc_bound x.1 x.2 s ⟨hsx, hs⟩).le
    have hle_cmin : c_min ≤ M :=
      le_csInf (hnonempty.image Φ) (by rintro _ ⟨s, hs, rfl⟩; exact hlow_all s hs)
    linarith
  rcases hex_min with ⟨t₀, ht₀_mem, ht₀_min⟩
  have ht₀_gt_a : a < t₀ := by linarith [ht₀_mem.1]
  have ht₀_le_b : t₀ ≤ b := ht₀_mem.2
  have ht₀_le_t₁ : Φ t₀ ≤ Φ t₁ := ht₀_min t₁ ⟨hδ_lt_t₁.le, ht₁b.le⟩
  have ht₀_lt_b : t₀ < b := by
    refine lt_of_le_of_ne ht₀_le_b ?_
    intro h_eq
    subst h_eq
    linarith
  -- t₀ is actually a global minimizer on (a, b]
  have hmin_all : ∀ t ∈ Ioc a b, Φ t₀ ≤ Φ t := by
    intro t ht
    by_cases hge : a + δ ≤ t
    · exact ht₀_min t ⟨hge, ht.2⟩
    · have hta_pos : 0 < t - a := sub_pos.mpr ht.1
      have hta_lt : t - a < δ := by linarith
      have hδ_le : δ ≤ ε / (Φ t₁ - m + 1) := min_le_right _ _
      have hta_le : t - a ≤ ε / (Φ t₁ - m + 1) := hta_lt.le.trans hδ_le
      have hbar_ge : Φ t₁ - m + 1 ≤ ε / (t - a) := by
        rw [le_div_iff₀ hta_pos]
        have := (le_div_iff₀ hgap).mp hta_le
        linarith
      have hmt : m ≤ F t := hm t ht
      have hle1 : Φ t₁ ≤ Φ t := by
        simp only [Φ] at hbar_ge ⊢
        linarith
      exact ht₀_le_t₁.trans hle1
  -- Define c = Φ t₀ and ψ(t) = c - ε / (t - a)
  set c : ℝ := Φ t₀
  refine ⟨ε, c, t₀, hε, ⟨ht₀_gt_a, ht₀_lt_b⟩, ?_, ?_, ?_, ?_⟩
  · simp only [c, Φ]; ring
  · intro t ht
    have h := hmin_all t ht
    simp only [c, Φ] at h ⊢
    linarith
  · have hsub_deriv : HasDerivAt (fun t : ℝ => t - a) 1 t₀ :=
      (hasDerivAt_id t₀).sub_const a
    have hdiv_deriv : HasDerivAt (fun t : ℝ => ε / (t - a)) (-ε / (t₀ - a) ^ 2) t₀ := by
      have h := (hasDerivAt_const t₀ ε).div hsub_deriv (sub_ne_zero.mpr ht₀_gt_a.ne')
      convert h using 1
      ring
    have hψ_deriv := (hasDerivAt_const t₀ c).sub hdiv_deriv
    convert hψ_deriv using 1
    ring
  · have : 0 < t₀ - a := sub_pos.mpr ht₀_gt_a
    positivity

/-! ### 3. Shifted ball Taylor average bound -/

/-- Explicit quadratic lower bound for the barrier `ψ(t) = c - ε / (t - a)`:
for `u = t₀ - a > 0`, `ε > 0`, and `|δ| ≤ u / 2`,
`ψ(t₀ + δ) ≥ ψ(t₀) + (ε / u^2) * δ - (2 * ε / u^3) * δ^2`. -/
lemma barrier_taylor_lower_bound {c ε a t₀ δ : ℝ} (hε : 0 < ε) (hu : 0 < t₀ - a)
    (hδ : |δ| ≤ (t₀ - a) / 2) :
    (c - ε / (t₀ - a)) + (ε / (t₀ - a) ^ 2) * δ - (2 * ε / (t₀ - a) ^ 3) * δ ^ 2 ≤
      c - ε / ((t₀ + δ) - a) := by
  set u : ℝ := t₀ - a
  have hδ_low : -u / 2 ≤ δ := by
    have := (abs_le.mp hδ).1
    linarith
  have huδ_ge : u / 2 ≤ u + δ := by linarith
  have huδ_pos : 0 < u + δ := lt_of_lt_of_le (half_pos hu) huδ_ge
  have hrew : (t₀ + δ) - a = u + δ := by simp only [u]; ring
  rw [hrew]
  have hid : (c - ε / (u + δ)) - ((c - ε / u) + (ε / u ^ 2) * δ) =
      -(ε * δ ^ 2 / (u ^ 2 * (u + δ))) := by
    field_simp [hu.ne', huδ_pos.ne']
    ring
  have hrem : ε * δ ^ 2 / (u ^ 2 * (u + δ)) ≤ (2 * ε / u ^ 3) * δ ^ 2 := by
    have hden : u ^ 2 * (u / 2) ≤ u ^ 2 * (u + δ) :=
      mul_le_mul_of_nonneg_left huδ_ge (sq_nonneg u)
    have hden_pos : 0 < u ^ 2 * (u / 2) := by positivity
    calc ε * δ ^ 2 / (u ^ 2 * (u + δ))
        ≤ ε * δ ^ 2 / (u ^ 2 * (u / 2)) :=
          div_le_div_of_nonneg_left (by positivity) hden_pos hden
      _ = (2 * ε / u ^ 3) * δ ^ 2 := by
          field_simp [hu.ne'] <;> ring
  linarith

/-- By odd symmetry `z ↦ -z` of the unit ball, `∫_{B(0, 1)} ⟪z, e⟫ dz = 0`. -/
lemma ball_inner_integral_eq_zero (e : EuclideanSpace ℝ (Fin d)) :
    ∫ z in ball (0 : EuclideanSpace ℝ (Fin d)) 1, @inner ℝ _ _ z e ∂volume = 0 := by
  have hpre : Neg.neg ⁻¹' ball (0 : EuclideanSpace ℝ (Fin d)) 1 = ball 0 1 := by
    ext z; simp [mem_ball_zero_iff]
  have hneg :
      ∫ z in ball (0 : EuclideanSpace ℝ (Fin d)) 1, @inner ℝ _ _ z e ∂volume =
        ∫ z in ball (0 : EuclideanSpace ℝ (Fin d)) 1, @inner ℝ _ _ (-z) e ∂volume := by
    have h := (Measure.measurePreserving_neg (volume : Measure (EuclideanSpace ℝ (Fin d)))).setIntegral_preimage_emb
      (MeasurableEquiv.neg _).measurableEmbedding (fun z => @inner ℝ _ _ z e) (ball 0 1)
    rw [hpre] at h
    exact h.symm
  have hneg' :
      ∫ z in ball (0 : EuclideanSpace ℝ (Fin d)) 1, @inner ℝ _ _ (-z) e ∂volume =
        -(∫ z in ball (0 : EuclideanSpace ℝ (Fin d)) 1, @inner ℝ _ _ z e ∂volume) := by
    simp only [inner_neg_left, integral_neg]
  linarith

/-- **Shifted ball Taylor average bound (Section 3)**:
For `h(y) = F(⟪y, e⟫)` with `‖e‖ = 1`, `ψ(t) = c - ε / (t - a)` supporting `F` from below on
`(a, b]` with `ψ(t₀) = F(t₀)` where `t₀ = ⟪y₀, e⟫ ∈ (a, b)`, and `s > 0` sufficiently small that
`s * (α / 2 + 1) ≤ min ((t₀ - a) / 2) (b - t₀)`, the average of `h` over the shifted ball
`Q_s = B(y₀ + (s * α / 2) • e, s)` satisfies:
`ballAvg h (y₀ + (s * α / 2) • e) s ≥ F t₀ + (1/2) * s * α * ψ'(t₀) - C_ψ * s^2`,
where `ψ'(t₀) = ε / (t₀ - a)^2` and `C_ψ = (2 * ε / (t₀ - a)^3) * (α / 2 + 1)^2`. -/
theorem shifted_ball_avg_lower_bound {F : ℝ → ℝ} {a b c ε α s : ℝ}
    {e y₀ : EuclideanSpace ℝ (Fin d)}
    (he : ‖e‖ = 1) (hα : 0 < α) (hs : 0 < s) (hε : 0 < ε)
    (ht₀_mem : @inner ℝ _ _ y₀ e ∈ Ioo a b)
    (htouch : c - ε / (@inner ℝ _ _ y₀ e - a) = F (@inner ℝ _ _ y₀ e))
    (hsupp : ∀ t ∈ Ioc a b, c - ε / (t - a) ≤ F t)
    (hs_small : s * (α / 2 + 1) ≤ min ((@inner ℝ _ _ y₀ e - a) / 2) (b - @inner ℝ _ _ y₀ e))
    (hint : IntegrableOn (fun y => F (@inner ℝ _ _ y e)) (ball (y₀ + (s * α / 2) • e) s) volume) :
    F (@inner ℝ _ _ y₀ e) + (1 / 2) * s * α * (ε / (@inner ℝ _ _ y₀ e - a) ^ 2) -
        (2 * ε / (@inner ℝ _ _ y₀ e - a) ^ 3) * (α / 2 + 1) ^ 2 * s ^ 2 ≤
      ballAvg (fun y => F (@inner ℝ _ _ y e)) (y₀ + (s * α / 2) • e) s := by
  set t₀ : ℝ := @inner ℝ _ _ y₀ e
  set u : ℝ := t₀ - a
  set ψ' : ℝ := ε / u ^ 2
  set Cψ : ℝ := (2 * ε / u ^ 3) * (α / 2 + 1) ^ 2
  set center : EuclideanSpace ℝ (Fin d) := y₀ + (s * α / 2) • e
  have hu : 0 < u := sub_pos.mpr ht₀_mem.1
  have h1 : s * (α / 2 + 1) ≤ u / 2 := hs_small.trans (min_le_left _ _)
  have h2 : s * (α / 2 + 1) ≤ b - t₀ := hs_small.trans (min_le_right _ _)
  -- Pointwise lower bound on Q_s in terms of y - center
  let q : EuclideanSpace ℝ (Fin d) → ℝ := fun z =>
    F t₀ + ψ' * (s * (α / 2 + @inner ℝ _ _ z e)) - Cψ * s ^ 2
  have hpt : ∀ z ∈ ball (0 : EuclideanSpace ℝ (Fin d)) 1,
      q z ≤ F (@inner ℝ _ _ (center + s • z) e) := by
    intro z hz
    have hz_lt : ‖z‖ < 1 := by simpa [mem_ball_zero_iff] using hz
    set δ : ℝ := s * (α / 2 + @inner ℝ _ _ z e)
    have hinner_abs : |@inner ℝ _ _ z e| ≤ 1 := by
      calc |@inner ℝ _ _ z e| ≤ ‖z‖ * ‖e‖ := abs_real_inner_le_norm z e
        _ = ‖z‖ := by rw [he, mul_one]
        _ ≤ 1 := hz_lt.le
    have hδ_abs : |δ| ≤ s * (α / 2 + 1) := by
      simp only [δ, abs_mul, abs_of_pos hs]
      refine mul_le_mul_of_nonneg_left ?_ hs.le
      calc |α / 2 + @inner ℝ _ _ z e|
          ≤ |α / 2| + |@inner ℝ _ _ z e| := abs_add_le _ _
        _ = α / 2 + |@inner ℝ _ _ z e| := by rw [abs_of_pos (by linarith)]
        _ ≤ α / 2 + 1 := by linarith
    have hδ_le_half : |δ| ≤ u / 2 := hδ_abs.trans h1
    have hδ_mem : t₀ + δ ∈ Ioc a b := by
      constructor
      · have hlow := (abs_le.mp hδ_le_half).1
        have hu_eq : u = t₀ - a := rfl
        linarith
      · have := (abs_le.mp (hδ_abs.trans h2)).2; linarith
    have harg : @inner ℝ _ _ (center + s • z) e = t₀ + δ := by
      simp only [center, t₀, δ, inner_add_left, real_inner_smul_left,
        real_inner_self_eq_norm_sq, he]
      ring
    rw [harg]
    have hδ_sq : δ ^ 2 ≤ (α / 2 + 1) ^ 2 * s ^ 2 := by
      calc δ ^ 2 = |δ| ^ 2 := (sq_abs δ).symm
        _ ≤ (s * (α / 2 + 1)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hδ_abs 2
        _ = (α / 2 + 1) ^ 2 * s ^ 2 := by ring
    have htay := barrier_taylor_lower_bound (c := c) (ε := ε) (a := a) (t₀ := t₀) (δ := δ)
      hε hu hδ_le_half
    have hsup := hsupp (t₀ + δ) hδ_mem
    have hCψ_le : (2 * ε / u ^ 3) * δ ^ 2 ≤ Cψ * s ^ 2 := by
      simp only [Cψ]
      have : 0 ≤ 2 * ε / u ^ 3 := by positivity
      calc (2 * ε / u ^ 3) * δ ^ 2
          ≤ (2 * ε / u ^ 3) * ((α / 2 + 1) ^ 2 * s ^ 2) :=
            mul_le_mul_of_nonneg_left hδ_sq this
        _ = (2 * ε / u ^ 3) * (α / 2 + 1) ^ 2 * s ^ 2 := by ring
    have hψ'_eq : ψ' = ε / (t₀ - a) ^ 2 := rfl
    have hu_eq : u = t₀ - a := rfl
    simp only [q]
    rw [htouch] at htay
    rw [hψ'_eq, ← hu_eq]
    have hδ_eq : s * (α / 2 + @inner ℝ _ _ z e) = δ := rfl
    rw [hδ_eq]
    linarith
  -- Translate/scale integral average from Q_s to B(0, 1)
  have havg_eq : ballAvg (fun y => F (@inner ℝ _ _ y e)) center s =
      ballAvg (fun z => F (@inner ℝ _ _ (center + s • z) e)) 0 1 := by
    unfold ballAvg
    have htrans : ∫ y in ball center s, F (@inner ℝ _ _ y e) ∂volume =
        ∫ w in ball (0 : EuclideanSpace ℝ (Fin d)) s, F (@inner ℝ _ _ (center + w) e) ∂volume := by
      have hmp := measurePreserving_add_left (volume : Measure (EuclideanSpace ℝ (Fin d))) center
      have hpre : (fun w => center + w) ⁻¹' ball center s = ball 0 s := by
        ext w; simp [mem_ball, dist_eq_norm]
      have h := hmp.setIntegral_preimage_emb (measurableEmbedding_addLeft center)
        (fun y => F (@inner ℝ _ _ y e)) (ball center s)
      rw [hpre] at h
      exact h.symm
    have hsmul : ∫ w in ball (0 : EuclideanSpace ℝ (Fin d)) s, F (@inner ℝ _ _ (center + w) e) ∂volume =
        s ^ d * ∫ z in ball (0 : EuclideanSpace ℝ (Fin d)) 1, F (@inner ℝ _ _ (center + s • z) e) ∂volume := by
      have hball_smul : s • ball (0 : EuclideanSpace ℝ (Fin d)) 1 = ball 0 s := by
        ext w
        simp only [mem_smul_set_iff_inv_smul_mem₀ hs.ne', mem_ball_zero_iff,
          norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hs]
        constructor
        · intro hw
          have := mul_lt_mul_of_pos_left hw hs
          simpa [hs.ne'] using this
        · intro hw
          have := mul_lt_mul_of_pos_left hw (inv_pos.mpr hs)
          simpa [hs.ne'] using this
      have h := Measure.setIntegral_comp_smul volume
        (fun w => F (@inner ℝ _ _ (center + w) e)) (ball 0 1) hs.ne'
      simp only [finrank_euclideanSpace_fin, hball_smul, smul_eq_mul,
        abs_of_pos (inv_pos.mpr (pow_pos hs d))] at h
      have hpow_pos : 0 < s ^ d := pow_pos hs d
      have hmul := congr_arg (fun t => s ^ d * t) h
      rw [← mul_assoc, mul_inv_cancel₀ hpow_pos.ne', one_mul] at hmul
      exact hmul.symm
    have hne : Nonempty (Fin d) := by
      by_contra h
      haveI : IsEmpty (Fin d) := not_nonempty_iff.mp h
      haveI : Subsingleton (EuclideanSpace ℝ (Fin d)) := inferInstance
      have h0 : e = 0 := Subsingleton.elim e 0
      rw [h0, norm_zero] at he
      norm_num at he
    have hvol_eq : (volume (ball center s)).toReal =
        s ^ d * (volume (ball (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal := by
      rw [EuclideanSpace.volume_ball, EuclideanSpace.volume_ball]
      simp only [Fintype.card_fin, ENNReal.toReal_mul, ENNReal.toReal_pow,
        ENNReal.toReal_ofReal hs.le, ENNReal.toReal_ofReal zero_le_one, one_pow, one_mul]
    rw [htrans, hsmul, hvol_eq]
    have hpow_pos : 0 < s ^ d := pow_pos hs d
    rw [mul_div_mul_left _ _ hpow_pos.ne']
  have hunit_pos : 0 < (volume (ball (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal :=
    ENNReal.toReal_pos (measure_ball_pos volume 0 one_pos).ne' measure_ball_lt_top.ne
  -- Compute ballAvg q 0 1 = F t₀ + (1/2) * s * α * ψ' - Cψ * s^2
  have hq_int : IntegrableOn q (ball (0 : EuclideanSpace ℝ (Fin d)) 1) volume := by
    have hcont : Continuous q :=
      ((continuous_const.add (continuous_const.mul
        (continuous_const.mul (continuous_const.add (continuous_id.inner continuous_const))))).sub
        continuous_const)
    exact hcont.continuousOn.integrableOn_compact (isCompact_closedBall 0 1) |>.mono_set
      ball_subset_closedBall
  have hq_avg : ballAvg q 0 1 = F t₀ + (1 / 2) * s * α * ψ' - Cψ * s ^ 2 := by
    unfold ballAvg
    have hlin_int : IntegrableOn (fun z : EuclideanSpace ℝ (Fin d) => @inner ℝ _ _ z e)
        (ball 0 1) volume :=
      (continuous_id.inner continuous_const).continuousOn.integrableOn_compact
        (isCompact_closedBall 0 1) |>.mono_set ball_subset_closedBall
    have hconst_int : IntegrableOn
        (fun _ : EuclideanSpace ℝ (Fin d) => F t₀ + (1 / 2) * s * α * ψ' - Cψ * s ^ 2)
        (ball 0 1) volume :=
      integrableOn_const (hs := measure_ball_lt_top.ne) (hC := by simp)
    have hq_eq : q = fun z =>
        (F t₀ + (1 / 2) * s * α * ψ' - Cψ * s ^ 2) + (ψ' * s) * @inner ℝ _ _ z e := by
      ext z; simp only [q]; ring
    rw [hq_eq, integral_add hconst_int (hlin_int.const_mul _),
      setIntegral_const, smul_eq_mul, Measure.real_def,
      integral_const_mul, ball_inner_integral_eq_zero e, mul_zero, add_zero]
    field_simp [hunit_pos.ne'] <;> ring
  have hF_int : IntegrableOn (fun z => F (@inner ℝ _ _ (center + s • z) e))
      (ball (0 : EuclideanSpace ℝ (Fin d)) 1) volume := by
    let g : EuclideanSpace ℝ (Fin d) → ℝ := fun w => F (@inner ℝ _ _ (center + w) e)
    have h1_int : IntegrableOn g (ball (0 : EuclideanSpace ℝ (Fin d)) s) volume := by
      have hpre : (fun w => center + w) ⁻¹' ball center s = ball 0 s := by
        ext w; simp [mem_ball, dist_eq_norm]
      have hmp : MeasurePreserving (fun w => center + w) volume volume :=
        measurePreserving_add_left volume center
      have h := (hmp.integrableOn_comp_preimage (measurableEmbedding_addLeft center)
        (f := fun y => F (@inner ℝ _ _ y e)) (s := ball center s)).mpr hint
      rwa [hpre] at h
    have hind : Integrable (Set.indicator (ball (0 : EuclideanSpace ℝ (Fin d)) s) g) volume :=
      (integrable_indicator_iff measurableSet_ball).mpr h1_int
    have hsmul_ind := hind.comp_smul hs.ne'
    have hsmul_eq : (fun z => Set.indicator (ball (0 : EuclideanSpace ℝ (Fin d)) s) g (s • z)) =
        Set.indicator (ball (0 : EuclideanSpace ℝ (Fin d)) 1) (fun z => g (s • z)) := by
      funext z
      have hmem : s • z ∈ ball (0 : EuclideanSpace ℝ (Fin d)) s ↔ z ∈ ball 0 1 := by
        simp only [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos hs]
        exact mul_lt_iff_lt_one_right hs
      by_cases hz : z ∈ ball (0 : EuclideanSpace ℝ (Fin d)) 1
      · rw [Set.indicator_of_mem (hmem.mpr hz), Set.indicator_of_mem hz]
      · rw [Set.indicator_of_notMem (mt hmem.mp hz), Set.indicator_of_notMem hz]
    rw [hsmul_eq] at hsmul_ind
    exact (integrable_indicator_iff measurableSet_ball).mp hsmul_ind
  rw [havg_eq, ← hq_avg]
  exact ballAvg_mono hq_int hF_int hpt

end R136

end
end

/-! ## R136.ShiftedWitness -/

@[expose] public section
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical Convolution
noncomputable section
set_option maxHeartbeats 2200000

def dyadicRadius (k:ℕ):ℝ:=((2:ℝ)⁻¹)^k
lemma dyadicRadius_pos (k:ℕ):0< dyadicRadius k:=by unfold dyadicRadius;positivity
lemma dyadicRadius_tends:Tendsto dyadicRadius atTop (𝓝 0):=tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

lemma globalMonotone_profile_localIntegrable {d:ℕ} (F:ℝ→ℝ) (hF:Monotone F) (e:BVSpace d):
    LocallyIntegrable (fun x=>F (@inner ℝ _ _ e x)) volume:=by
  rw [locallyIntegrable_iff]
  intro K hK
  have hC:Continuous (fun x:BVSpace d=>@inner ℝ _ _ e x):=continuous_const.inner continuous_id
  obtain ⟨B,hB⟩:=(hK.image hC).isBounded.exists_norm_le
  have hM:∀ x∈K,‖F (@inner ℝ _ _ e x)‖  ≤  max |F (-B)| |F B| :=by
    intro x hx
    have H:|@inner ℝ _ _ e x| ≤ B:=by simpa [Real.norm_eq_abs] using hB _ ⟨x,hx,rfl⟩
    rw [Real.norm_eq_abs,abs_le]
    exact ⟨(neg_le_neg (le_max_left |F (-B)| |F B|)).trans ((neg_abs_le _).trans (hF (abs_le.mp H).1)),
      (hF (abs_le.mp H).2).trans ((le_abs_self _).trans (le_max_right _ _))⟩
  letI:IsFiniteMeasure (volume.restrict K):=⟨by simpa using hK.measure_lt_top (μ:=volume)⟩
  apply (integrable_const (max |F (-B)| |F B|)).mono' ((hF.measurable.comp hC.measurable).aestronglyMeasurable)
  filter_upwards [ae_restrict_mem (μ:=volume) hK.measurableSet] with x hx
  exact hM x hx

lemma positive_open_ae_point {d:ℕ} {S D:Set (BVSpace d)} (hS:IsOpen S) (hne:S.Nonempty) (hSD:S⊆D)
    {p:BVSpace d→Prop} (hp:∀ᵐ x ∂volume.restrict D,p x):∃ x∈S,p x:=by
  have hp':∀ᵐ x ∂volume.restrict S,p x:=ae_mono (Measure.restrict_mono hSD (le_refl _)) hp
  have hx:∀ᵐ x ∂volume.restrict S,x∈S:=ae_restrict_mem hS.measurableSet
  haveI:NeBot (ae (volume.restrict S)):=by
    rw [ae_neBot]
    intro h
    have H:=congrArg (fun μ:Measure (BVSpace d)=>μ univ) h
    simp only [Measure.restrict_apply_univ,Measure.coe_zero,Pi.zero_apply] at H
    exact (hS.measure_pos volume hne).ne' H
  exact (hx.and hp').exists

lemma shifted_profile_nonconstant {d:ℕ} (F:ℝ→ℝ) (hF:Monotone F)
    (e:BVSpace d) (he:‖e‖=1) {a b c ε t ρ l:ℝ} (hε:0<ε) (ht:t∈Ioo a b)
    (hρ:0< ρ) (hρb:t+ρ< b) (hl:F t< l)
    (htouch:c-ε/(t-a)=F t) (hsupp:∀ z∈Ioc a b,c-ε/(z-a)  ≤  F z):
    ¬∃ K:ℝ,(fun x=>min (F (@inner ℝ _ _ e x)) l)=ᵐ[volume.restrict (ball (t•e) ρ)] fun _=>K:=by
  intro H
  obtain ⟨K,hK⟩:=H
  let D:=ball (t•e) ρ
  let DL:=D∩{x:BVSpace d|@inner ℝ _ _ e x< t}
  let DR:=D∩{x:BVSpace d|t< @inner ℝ _ _ e x ∧ @inner ℝ _ _ e x< b}
  have hDL:IsOpen DL:=isOpen_ball.inter (isOpen_lt (continuous_const.inner continuous_id) continuous_const)
  have hDR:IsOpen DR:=by
    change IsOpen (D ∩ ({x:BVSpace d|t< @inner ℝ _ _ e x} ∩ {x:BVSpace d|@inner ℝ _ _ e x< b}))
    exact isOpen_ball.inter ((isOpen_lt continuous_const (continuous_const.inner continuous_id)).inter (isOpen_lt (continuous_const.inner continuous_id) continuous_const))
  have hdist(z:ℝ):dist (z•e) (t•e)=|z-t|:=by rw [dist_eq_norm,←sub_smul,norm_smul,he,mul_one,Real.norm_eq_abs]
  have hDLne:DL.Nonempty:=by
    refine ⟨(t-ρ/2)•e,?_,?_⟩
    · change dist ((t-ρ/2)•e) (t•e)< ρ
      rw [hdist];rw [abs_lt];constructor <;> linarith
    · change @inner ℝ _ _ e ((t-ρ/2)•e)< t
      rw [axial_point_coord e he];linarith
  have hDRne:DR.Nonempty:=by
    refine ⟨(t+ρ/2)•e,?_,?_⟩
    · change dist ((t+ρ/2)•e) (t•e)< ρ
      rw [hdist,abs_lt];constructor <;> linarith
    · change t< @inner ℝ _ _ e ((t+ρ/2)•e) ∧ @inner ℝ _ _ e ((t+ρ/2)•e)< b
      rw [axial_point_coord e he];constructor <;> linarith
  obtain ⟨x,hx,hxK⟩:=positive_open_ae_point hDL hDLne inter_subset_left hK
  obtain ⟨y,hy,hyK⟩:=positive_open_ae_point hDR hDRne inter_subset_left hK
  have hlow:K  ≤  F t:=by
    change min (F (@inner ℝ _ _ e x)) l=K at hxK
    rw [←hxK]
    exact (min_le_left _ _).trans (hF hx.2.le)
  have hyI:@inner ℝ _ _ e y∈Ioc a b:=⟨ht.1.trans hy.2.1,hy.2.2.le⟩
  have hstrict:F t< F (@inner ℝ _ _ e y):=by
    have Hdiv:ε/(@inner ℝ _ _ e y-a)<ε/(t-a):=div_lt_div_of_pos_left hε (sub_pos.mpr ht.1) (by linarith [hy.2.1])
    linarith [hsupp _ hyI]
  have hh:F t< min (F (@inner ℝ _ _ e y)) l:=lt_min hstrict hl
  change min (F (@inner ℝ _ _ e y)) l=K at hyK
  linarith

/-- An actual dyadic shifted-ball witness and a local truncation which cannot
be constant, from a nonconstant left-continuous monotone axial profile. -/
theorem shifted_profile_witness {d:ℕ} (F:ℝ→ℝ) (hF:Monotone F) (hLeft:∀ t,ContinuousWithinAt F (Iic t) t)
    (e:BVSpace d) (he:‖e‖=1) {α R:ℝ} (hα:0<α) (hR:0< R)
    (hnc:∃ t b:ℝ,t∈Ioo (-R) R ∧ b∈Ioo (-R) R ∧ F t< F b):
    ∃ (k:ℕ) (t l:ℝ),let s:=dyadicRadius k;let y₀:=t•e;let z:=y₀+(s*α/2)•e;
      t∈Ioo (-R) R ∧ F t< l ∧ l< ballAvg (fun x=>F (@inner ℝ _ _ e x)) z s ∧
      ball z s⊆ball 0 R ∧ ball y₀ (s*α/2)⊆ball 0 R ∧
      (∀ y∈ball y₀ (s*α/2),dist z y ≤ α*s ∧ ball y (4*s)⊆ball 0 R) ∧
      ¬∃ K:ℝ,(fun x=>min (F (@inner ℝ _ _ e x)) l)=ᵐ[volume.restrict (ball y₀ (s*α/2))]fun _=>K:=by
  obtain ⟨t₁,b,ht₁,hb,hjump⟩:=hnc
  have htb:t₁< b:=lt_of_not_ge (fun hh=>not_le_of_gt hjump (hF hh))
  obtain ⟨a,ha,hate⟩:=exists_between ht₁.1
  have haR:a∈Ioo (-R) R:=⟨ha,hate.trans ht₁.2⟩
  obtain ⟨ε,c,t,hε,ht,htouch,hsupp,_,hderpos⟩:=smooth_lower_support hate htb (hF.monotoneOn _)
    (fun t _=>hLeft t) ⟨F a,fun z hz=>hF hz.1.le⟩ hjump
  have htR:t∈Ioo (-R) R:=⟨ha.trans ht.1,ht.2.trans hb.2⟩
  let A:=α*(ε/(t-a)^2)/2
  let C:=(2*ε/(t-a)^3)*(α/2+1)^2
  have hA:0< A:=by dsimp [A];positivity
  have hC:0 ≤ C:=by have H:0 < t-a:=sub_pos.mpr ht.1;dsimp [C];positivity
  let δ:=min (min ((t-a)/2) (b-t)/(α/2+1)) (min ((R-|t|)/(α/2+4)) (A/(2*(C+1))))
  have hδ:0<δ:=by
    dsimp [δ]
    exact lt_min (div_pos (lt_min (by linarith [ht.1]) (by linarith [ht.2])) (by positivity))
      (lt_min (div_pos (sub_pos.mpr (abs_lt.mpr htR)) (by positivity)) (by positivity))
  obtain ⟨k,hk⟩:=(dyadicRadius_tends.eventually (Iio_mem_nhds hδ)).exists
  let s:=dyadicRadius k
  have hs:0< s:=dyadicRadius_pos _
  have hsmall:s*(α/2+1) ≤ min ((t-a)/2) (b-t):=by
    exact ((lt_div_iff₀ (by positivity:0<α/2+1)).mp (hk.trans_le (min_le_left _ _))).le
  have hspace:|t|+(α/2+4)*s< R:=by
    have H:=hk.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have H':s*(α/2+4)< R-|t|:=(lt_div_iff₀ (by positivity:0<α/2+4)).mp H
    linarith
  have herr:s*C< A/2:=by
    have H:=hk.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    have H':s*(2*(C+1))< A:=(lt_div_iff₀ (by positivity:0<2*(C+1))).mp H
    nlinarith
  let y₀:=t•e
  let z:=y₀+(s*α/2)•e
  let ρ:=s*α/2
  have hρ:0< ρ:=by dsimp [ρ];positivity
  have hρb:t+ρ< b:=by
    have H:=hsmall.trans (min_le_right _ _)
    dsimp [ρ];nlinarith
  have hy₀:‖y₀‖=|t|:=by rw [norm_smul,he,mul_one,Real.norm_eq_abs]
  have hz:dist z y₀=ρ:=by dsimp [z,ρ];rw [dist_eq_norm,add_sub_cancel_left,norm_smul,he,mul_one,Real.norm_eq_abs,abs_of_pos hρ]
  have hzsub:ball z s⊆ball (0:BVSpace d) R:=by
    intro x hx
    rw [mem_ball,dist_zero_right]
    have H:=dist_triangle x z 0
    have H':=dist_triangle z y₀ 0
    simp only [hz,dist_zero_right,hy₀] at H'
    simp only [dist_zero_right] at H
    have hx':dist x z< s:=hx
    dsimp [ρ] at H'
    linarith
  have hDsub:ball y₀ ρ⊆ball (0:BVSpace d) R:=by
    intro x hx
    rw [mem_ball,dist_zero_right]
    have H:=dist_triangle x y₀ 0
    simp only [dist_zero_right,hy₀] at H
    have hx':dist x y₀< ρ:=hx
    dsimp [ρ] at hx';linarith
  have hL:=globalMonotone_profile_localIntegrable F hF e
  have hInt:IntegrableOn (fun x=>F (@inner ℝ _ _ x e)) (ball z s) volume:=by
    simpa only [real_inner_comm] using localIntegrable_ball hL z s
  have hycoord:@inner ℝ _ _ y₀ e=t:=by rw [real_inner_comm,axial_point_coord e he]
  have H:=shifted_ball_avg_lower_bound (F:=F) (a:=a) (b:=b) (c:=c) (ε:=ε) (α:=α) (s:=s) (e:=e) (y₀:=y₀) he hα hs hε
    (by rwa [hycoord]) (by rwa [hycoord]) hsupp (by rwa [hycoord]) hInt
  rw [hycoord] at H
  have havg:F t< ballAvg (fun x=>F (@inner ℝ _ _ e x)) z s:=by
    have H':F t+s*A-C*s^2 ≤ ballAvg (fun x=>F (@inner ℝ _ _ e x)) z s:=by
      rw [show F t+s*A-C*s^2=F t+1/2*s*α*(ε/(t-a)^2)-C*s^2 by dsimp [A];ring]
      simpa only [C,z,real_inner_comm] using H
    have HH:0< s*(A-C*s):=mul_pos hs (by linarith)
    nlinarith
  let l:=(F t+ballAvg (fun x=>F (@inner ℝ _ _ e x)) z s)/2
  have hl:F t< l:=by change F t < (F t+ballAvg (fun x=>F (@inner ℝ _ _ e x)) z s)/2;linarith
  have hla:l< ballAvg (fun x=>F (@inner ℝ _ _ e x)) z s:=by change (F t+ballAvg (fun x=>F (@inner ℝ _ _ e x)) z s)/2 < ballAvg (fun x=>F (@inner ℝ _ _ e x)) z s;linarith
  refine ⟨k,t,l,htR,hl,hla,hzsub,hDsub,?_,shifted_profile_nonconstant F hF e he hε ht hρ hρb hl htouch hsupp⟩
  intro y hy
  change y∈ball y₀ ρ at hy
  have hy':dist y y₀< ρ:=hy
  constructor
  · have H:=dist_triangle z y₀ y
    rw [hz,dist_comm y₀ y] at H
    dsimp [ρ] at H hy';linarith
  · intro x hx
    rw [mem_ball,dist_zero_right]
    have H:=dist_triangle x y 0
    have H':=dist_triangle y y₀ 0
    simp only [dist_zero_right,hy₀] at H'
    simp only [dist_zero_right] at H
    have hx':dist x y<4*s:=hx
    dsimp [ρ] at hy';linarith

end
end R136

end

/-! ## R136.ActualBlowupContradiction -/

@[expose] public section
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical Convolution
noncomputable section
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 200000

lemma localL1_mono {d:ℕ} {u:BVSpace d→ℝ} {us:ℕ→BVSpace d→ℝ} {D E:Set (BVSpace d)}
    (hDE:D⊆E) (hu:IntegrableOn u E volume) (hus:∀ n,IntegrableOn (us n) E volume)
    (hT:Tendsto (fun n=>∫ x in E,‖us n x-u x‖) atTop (𝓝 0)):
    Tendsto (fun n=>∫ x in D,‖us n x-u x‖) atTop (𝓝 0) :=by
  apply squeeze_zero (fun _=>integral_nonneg (fun _=>norm_nonneg _)) _ hT
  intro n
  exact integral_mono_measure (Measure.restrict_mono hDE (le_refl _)) (Eventually.of_forall fun _=>norm_nonneg _) ((hus n).sub hu).norm

lemma ballAvg_tendsto_localL1 {d:ℕ} {u:BVSpace d→ℝ} {us:ℕ→BVSpace d→ℝ}
    (z:BVSpace d) {s:ℝ} (hs:0< s) (hu:IntegrableOn u (ball z s) volume)
    (hus:∀ n,IntegrableOn (us n) (ball z s) volume)
    (hT:Tendsto (fun n=>∫ x in ball z s,‖us n x-u x‖) atTop (𝓝 0)):
    Tendsto (fun n=>ballAvg (us n) z s) atTop (𝓝 (ballAvg u z s)) :=by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  apply squeeze_zero (fun _=>norm_nonneg _) (g:=fun n=>(∫ x in ball z s,‖us n x-u x‖)/(volume (ball z s)).toReal)
  · intro n
    simpa only [Real.norm_eq_abs] using ballAvg_sub_abs_le (hus n) hu
  · simpa using hT.div_const (volume (ball z s)).toReal

/-- The nonconstant nature of the axial profile is forced by a strictly
positive amount of actual (normalized) variation in a smaller ball. -/
lemma genuine_profile_nonconstant {d:ℕ} {u:BVSpace d→ℝ} {us:ℕ→BVSpace d→ℝ}
    (G:∀ n,PolarGradient univ (us n)) (husloc:∀ n,LocallyIntegrable (us n) volume)
    {R r r₀:ℝ} (hr₀:0< r₀) (hsmall:r₀< r) (hR:r< R)
    (hu:IntegrableOn u (ball 0 R) volume) (hus:∀ n,IntegrableOn (us n) (ball 0 R) volume)
    (hT:Tendsto (fun n=>∫ x in ball 0 R,‖us n x-u x‖) atTop (𝓝 0))
    (e:BVSpace d) (he:‖e‖=1)
    (herr:Tendsto (fun n=>∫ x in ball 0 R,‖(G n).polar x-e‖ ∂(G n).mass) atTop (𝓝 0))
    {c:ℝ} (hc:0< c) (hmass:∀ n,c ≤ ((G n).mass (ball 0 r₀)).toReal)
    (F:ℝ→ℝ) (hF:Monotone F) (hprofile:∀ᵐ x ∂volume.restrict (ball (0:BVSpace d) r),u x=F (@inner ℝ _ _ e x)):
    ∃ t b:ℝ,t∈Ioo (-r) r ∧ b∈Ioo (-r) r ∧ F t< F b:=by
  by_contra! H
  have hr:0< r:=hr₀.trans hsmall
  have heq(t:ℝ) (ht:t∈Ioo (-r) r):F t=F 0:=by
    have h0:0∈Ioo (-r) r:=⟨by linarith,hr⟩
    exact le_antisymm (H 0 t h0 ht) (H t 0 ht h0)
  have hconst:∀ᵐ x ∂volume.restrict (ball (0:BVSpace d) r),u x=F 0:=by
    filter_upwards [hprofile,ae_restrict_mem (μ:=volume) (measurableSet_ball (x:=(0:BVSpace d)) (ε:=r))] with x hx hxB
    exact hx.trans (heq _ (axialCoord_mem e he hxB))
  let φ:ContDiffBump (0:BVSpace d):=⟨r₀,(r₀+r)/2,hr₀,by linarith⟩
  have hC:ContDiff ℝ ((⊤:ℕ∞):WithTop ℕ∞) (φ:BVSpace d→ℝ):=φ.contDiff
  have hK:HasCompactSupport (φ:BVSpace d→ℝ):=φ.hasCompactSupport
  have hs:tsupport (φ:BVSpace d→ℝ)⊆ball (0:BVSpace d) r:=by
    rw [φ.tsupport_eq]
    exact closedBall_subset_ball (by dsimp [φ];linarith)
  have hpos:∀ x:BVSpace d,0 ≤ φ x:=φ.nonneg'
  have hge:∀ x∈ball (0:BVSpace d) r₀,1 ≤ φ x:=fun x hx=>le_of_eq (φ.one_of_mem_closedBall (ball_subset_closedBall hx)).symm
  have H':c ≤  -(∫ x,u x*fderiv ℝ (φ:BVSpace d→ℝ) x e):=
    axialDistribution_positive_test G husloc measurableSet_ball measurableSet_ball (ball_subset_ball (hsmall.trans hR).le)
      hu hus hT e he herr hmass φ hC hK (hs.trans (ball_subset_ball hR.le)) hpos hge
  have heqTest:(∫ x,u x*fderiv ℝ (φ:BVSpace d→ℝ) x e)=(∫ x,F 0*fderiv ℝ (φ:BVSpace d→ℝ) x e):=by
    rw [←test_action_indicator_same u _ _ hs,←test_action_indicator_same (fun _=>F 0) _ _ hs]
    rw [show (fun x=>((ball (0:BVSpace d) r).indicator u) x*fderiv ℝ (φ:BVSpace d→ℝ) x e)=(ball (0:BVSpace d) r).indicator (fun x=>u x*fderiv ℝ (φ:BVSpace d→ℝ) x e) by
      funext x;by_cases hx:x∈ball (0:BVSpace d) r <;> simp [hx]]
    rw [show (fun x=>((ball (0:BVSpace d) r).indicator (fun _=>F 0)) x*fderiv ℝ (φ:BVSpace d→ℝ) x e)=(ball (0:BVSpace d) r).indicator (fun x=>F 0*fderiv ℝ (φ:BVSpace d→ℝ) x e) by
      funext x;by_cases hx:x∈ball (0:BVSpace d) r <;> simp [hx]]
    rw [integral_indicator measurableSet_ball,integral_indicator measurableSet_ball]
    apply integral_congr_ae
    filter_upwards [hconst] with x hx
    simp [hx]
  rw [heqTest,integral_const_mul,integral_test_deriv_zero _ hC hK e,mul_zero,neg_zero] at H'
  exact not_le_of_gt hc H'

/-- The actual blow-up contradiction, including local L¹ convergence, axial
profile and the shifted-ball/truncation step. The normalized data are actual
functions and finite gradient measures. No contact/detachment proposition,
coarea formula, or abstract profile is assumed. -/
theorem actual_blowup_contradiction {d:ℕ} [Nonempty (Fin d)]
    {u:BVSpace d→ℝ} {us:ℕ→BVSpace d→ℝ} (huLoc:LocallyIntegrable u volume)
    (G:∀ n,PolarGradient univ (us n)) (husloc:∀ n,LocallyIntegrable (us n) volume)
    {R r r₀ α c:ℝ} (hr₀:0< r₀) (hsmall:r₀< r) (hR:r< R) (hα:0<α) (hc:0< c)
    (hT:Tendsto (fun n=>∫ x in ball 0 R,‖us n x-u x‖) atTop (𝓝 0))
    (e:BVSpace d) (he:‖e‖=1)
    (herr:Tendsto (fun n=>∫ x in ball 0 R,‖(G n).polar x-e‖ ∂(G n).mass) atTop (𝓝 0))
    (hmass:∀ n,c ≤ ((G n).mass (ball 0 r₀)).toReal)
    (A:ℕ→Set (BVSpace d)) (hA:∀ n,MeasurableSet (A n)) (L:ℕ→BVSpace d→ℝ)
    (hgood:∀ n y,y∈A n→strongApproxValue (us n) y (L n y))
    (hbad:Tendsto (fun n=>(G n).mass (ball 0 R\A n)) atTop (𝓝 0))
    (err:ℕ→ℕ→ℝ) (hErr:∀ k,Tendsto (fun n=>err n k) atTop (𝓝 0))
    (hfail:∀ n y,y∈A n→∀ k z,dist z y ≤ α*dyadicRadius k→ball y (4*dyadicRadius k)⊆ball 0 R→
      ballAvg (us n) z (dyadicRadius k) ≤ L n y+err n k):False:=by
  let B:=ball (0:BVSpace d) R
  have hu:IntegrableOn u B volume:=localIntegrable_ball huLoc 0 R
  have hus(n:ℕ):IntegrableOn (us n) B volume:=localIntegrable_ball (husloc n) 0 R
  have haxial:=axialDistribution_of_L1_polar_limit G husloc measurableSet_ball hu hus hT e he herr
  have hr:0< r:=hr₀.trans hsmall
  obtain ⟨F,hF,hLeft,hprofile⟩:=axialDistribution_left_profile huLoc hr hR e he haxial
  have hnc:=genuine_profile_nonconstant G husloc hr₀ hsmall hR hu hus hT e he herr hc hmass F hF hprofile
  obtain ⟨k,t,l,H⟩:=shifted_profile_witness F hF hLeft e he hα hr hnc
  dsimp only at H
  obtain ⟨ht,hl,hla,hQ,hD,hAdmiss,hNC⟩:=H
  let s:=dyadicRadius k
  let y₀:=t•e
  let z:=y₀+(s*α/2)•e
  let D:=ball y₀ (s*α/2)
  let Q:=ball z s
  have hs:0< s:=dyadicRadius_pos _
  have hρ:0< s*α/2:=by positivity
  have hDB:D⊆B:=hD.trans (ball_subset_ball hR.le)
  have hQB:Q⊆B:=hQ.trans (ball_subset_ball hR.le)
  have hQeq:∀ᵐ x ∂volume.restrict Q,u x=F (@inner ℝ _ _ e x):=
    ae_mono (Measure.restrict_mono hQ (le_refl _)) hprofile
  have hDeq:∀ᵐ x ∂volume.restrict D,u x=F (@inner ℝ _ _ e x):=
    ae_mono (Measure.restrict_mono hD (le_refl _)) hprofile
  have hAvgEq:ballAvg u z s=ballAvg (fun x=>F (@inner ℝ _ _ e x)) z s:=by
    unfold ballAvg
    rw [integral_congr_ae hQeq]
  have hla':l< ballAvg u z s:=by rw [hAvgEq];exact hla
  have HT:=ballAvg_tendsto_localL1 z hs (hu.mono_set hQB) (fun n=>(hus n).mono_set hQB) (localL1_mono hQB hu hus hT)
  have Hgt:∀ᶠ n:ℕ in atTop,l< ballAvg (us n) z s-err n k:= by
    have H:=HT.sub (hErr k)
    simp only [sub_zero] at H
    exact H.eventually (Ioi_mem_nhds hla')
  have HG:∀ᶠ n:ℕ in atTop,∀ y∈A n∩D,∃ a:ℝ,l ≤ a ∧ strongApproxValue (us n) y a:=by
    filter_upwards [Hgt] with n hn y hy
    have H:=hAdmiss y hy.2
    have H':=hfail n y hy.1 k z H.1 (H.2.trans (ball_subset_ball hR.le))
    exact ⟨L n y,by linarith,hgood n y hy.1⟩
  have HB:Tendsto (fun n=>(G n).mass (D\(A n∩D))) atTop (𝓝 0):=by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hbad (fun _=>zero_le) _
    intro n
    apply measure_mono
    intro x hx
    exact ⟨hDB hx.1,fun h=>hx.2 ⟨h,hx.1⟩⟩
  obtain ⟨K,hK⟩:=truncation_under_local_L1_convergence y₀ hρ husloc G (hu.mono_set hDB)
    (fun n=>(hus n).mono_set hDB) (localL1_mono hDB hu hus hT)
    (fun n=>A n∩D) (fun n=>(hA n).inter measurableSet_ball) l HG HB
  apply hNC
  refine ⟨K,?_⟩
  filter_upwards [hK,hDeq] with x hx hx'
  simpa only [←hx'] using hx

end
end R136

end
