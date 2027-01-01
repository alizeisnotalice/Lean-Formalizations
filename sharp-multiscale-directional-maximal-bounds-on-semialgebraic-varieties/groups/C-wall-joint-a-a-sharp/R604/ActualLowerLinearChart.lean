module
public import R604.ActualLowerSmallBall
public import Mathlib.MeasureTheory.Measure.Haar.Disintegration
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

@[expose] public section
namespace R604
open MeasureTheory MeasureTheory.Measure Set Metric
open scoped ENNReal
noncomputable section

/-- Actual linear decomposition respecting the specified surjection.
The product Haar factor is a true finite positive scalar obtained
from uniqueness of Haar, and not a measure-comparison hypothesis. -/
theorem actual_linear_split {n k:ℕ} (L:Ambient n→ₗ[ℝ] Ambient k) (hL:Function.Surjective L):
    ∃ (e:Ambient n≃ₗ[ℝ] ((LinearMap.ker L)×Ambient k)) (c:ℝ≥0∞),
      0<c ∧ c≠⊤ ∧ (∀x,(e x).2=L x) ∧
      volume.map e=c • ((Measure.addHaar:Measure (LinearMap.ker L)).prod volume) := by
  let S:=LinearMap.ker L
  obtain ⟨T,hT⟩:∃T:Submodule ℝ (Ambient n),IsCompl S T:=Submodule.exists_isCompl S
  let M:(S×T)≃ₗ[ℝ] Ambient n:=Submodule.prodEquivOfIsCompl S T hT
  have I:Function.Bijective (LinearMap.domRestrict L T):=
    ⟨LinearMap.injective_domRestrict_iff.2 hT.disjoint.symm,
      (LinearMap.surjective_domRestrict_iff hL).2 hT.symm.codisjoint⟩
  let L':T≃ₗ[ℝ] Ambient k:=LinearEquiv.ofBijective (LinearMap.domRestrict L T) I
  let e:=M.symm.trans ((LinearEquiv.refl ℝ S).prodCongr L')
  let ν:Measure (S×Ambient k):=(Measure.addHaar:Measure S).prod volume
  haveI:IsAddHaarMeasure ((volume:Measure (Ambient n)).map e):= e.toContinuousLinearEquiv.isAddHaarMeasure_map _
  let c:=addHaarScalarFactor (volume.map e) ν
  have hc:0<c:=addHaarScalarFactor_pos_of_isAddHaarMeasure (volume.map e) ν
  refine ⟨e,c,ENNReal.coe_pos.mpr hc,ENNReal.coe_ne_top,?_,isAddLeftInvariant_eq_smul _ _⟩
  intro x
  obtain ⟨y,z,hyz⟩:∃(y:S)(z:T),M.symm x=(y,z):=⟨_,_,rfl⟩
  have hx:x=M (y,z):=by rw [←hyz];simp
  have hY:L (y:Ambient n)=0:=y.property
  change (L' ((M.symm x).2))=L x
  rw [hyz,hx]
  simp [L',M,hY]

theorem actual_linear_split_preimage_volume {n k:ℕ} {L:Ambient n→ₗ[ℝ] Ambient k}
    (e:Ambient n≃ₗ[ℝ] ((LinearMap.ker L)×Ambient k)) {c:ℝ≥0∞}
    (hc:volume.map e=c • ((Measure.addHaar:Measure (LinearMap.ker L)).prod volume))
    (S:Set (LinearMap.ker L)) (T:Set (Ambient k)) (hS:MeasurableSet S) (hT:MeasurableSet T):
    volume (e ⁻¹' (S×ˢT))=c*((Measure.addHaar:Measure (LinearMap.ker L)) S)*(volume T) := by
  have he:Measurable e:=e.toContinuousLinearEquiv.continuous.measurable
  rw [←Measure.map_apply he (hS.prod hT),hc,Measure.smul_apply,Measure.prod_prod,smul_eq_mul,mul_assoc]

theorem ker_ball_volume_growth {n k:ℕ} (L:Ambient n→ₗ[ℝ] Ambient k) {R:ℝ} (hR:0<R):
    (Measure.addHaar:Measure (LinearMap.ker L)) (ball 0 (2*R)) ≤
      (2:ℝ≥0∞)^n*(Measure.addHaar:Measure (LinearMap.ker L)) (ball 0 R) := by
  rw [Measure.addHaar_ball_mul_of_pos _ _ (by norm_num:0<(2:ℝ)) R,ENNReal.ofReal_pow (by norm_num),ENNReal.ofReal_ofNat]
  have hd:Module.finrank ℝ (LinearMap.ker L)≤n:=by
    simpa using (Submodule.finrank_le (LinearMap.ker L))
  exact mul_le_mul' (pow_le_pow_right₀ (by norm_num) hd) le_rfl

def liftedCube {n k:ℕ} {L:Ambient n→ₗ[ℝ] Ambient k}
    (e:Ambient n≃ₗ[ℝ] ((LinearMap.ker L)×Ambient k)) (R r:ℝ):Set (Ambient n):=
  e ⁻¹' (ball 0 (2*R)×ˢcubeSet k r)

def liftedCubeTest {n k:ℕ} {L:Ambient n→ₗ[ℝ] Ambient k}
    (e:Ambient n≃ₗ[ℝ] ((LinearMap.ker L)×Ambient k)) (R r:ℝ) (x:Ambient n):ℂ:=
  (liftedCube e R r).indicator (fun _=>1) x

theorem liftedCube_measurable {n k:ℕ} {L:Ambient n→ₗ[ℝ] Ambient k}
    (e:Ambient n≃ₗ[ℝ] ((LinearMap.ker L)×Ambient k)) (R r:ℝ):
    MeasurableSet (liftedCube e R r):=
  (measurableSet_ball.prod (cubeSet_measurable k r)).preimage e.toContinuousLinearEquiv.continuous.measurable

theorem liftedCubeTest_norm {n k:ℕ} {L:Ambient n→ₗ[ℝ] Ambient k}
    (e:Ambient n≃ₗ[ℝ] ((LinearMap.ker L)×Ambient k)) (R r:ℝ) (x:Ambient n):
    ‖liftedCubeTest e R r x‖=(liftedCube e R r).indicator (fun _=>1) x:=by
  unfold liftedCubeTest
  by_cases hx:x∈liftedCube e R r
  · rw [indicator_of_mem hx,indicator_of_mem hx];norm_num
  · rw [indicator_of_notMem hx,indicator_of_notMem hx,norm_zero]

theorem liftedCubeTest_lintegral_pow {n k:ℕ} {L:Ambient n→ₗ[ℝ] Ambient k}
    (e:Ambient n≃ₗ[ℝ] ((LinearMap.ker L)×Ambient k)) (R r:ℝ) {p:ℝ} (hp:0<p):
    (∫⁻x,ENNReal.ofReal (‖liftedCubeTest e R r x‖^p) ∂volume)=volume (liftedCube e R r):=by
  have he:(fun x=>ENNReal.ofReal (‖liftedCubeTest e R r x‖^p))=
      (liftedCube e R r).indicator (fun _=>1):=by
    funext x
    rw [liftedCubeTest_norm]
    by_cases hx:x∈liftedCube e R r
    · rw [indicator_of_mem hx,indicator_of_mem hx,Real.one_rpow,ENNReal.ofReal_one]
    · rw [indicator_of_notMem hx,indicator_of_notMem hx,Real.zero_rpow hp.ne',ENNReal.ofReal_zero]
  rw [he,lintegral_indicator (liftedCube_measurable e R r),lintegral_const,Measure.restrict_apply_univ,one_mul]

/-- Exact physical argument of the test after a linear chart, and
the true cancellation of the kernel coordinate on a smaller ball. -/
theorem liftedCubeTest_eq_on_shift {n k:ℕ} {L:Ambient n→ₗ[ℝ] Ambient k}
    (e:Ambient n≃ₗ[ℝ] ((LinearMap.ker L)×Ambient k)) (he:∀x,(e x).2=L x)
    {R:ℝ} (hR:0<R) {r:ℝ} (x v:Ambient n) (t:ℝ)
    (hx:‖(e x).1‖<R) (ht:|t| *‖(e v).1‖≤R):
    liftedCubeTest e R r (x-t • v)=cubeTest k r (L x-t • L v):=by
  have hA:‖(e (x-t • v)).1‖<2*R:=by
    rw [map_sub,map_smul]
    change ‖(e x).1-t • (e v).1‖<2*R
    have H:=norm_sub_le (e x).1 (t • (e v).1)
    rw [norm_smul,Real.norm_eq_abs] at H
    linarith
  have hK:(e (x-t • v)).1∈ball 0 (2*R):=by simpa [Metric.mem_ball,dist_zero_right] using hA
  have heq:x-t • v∈liftedCube e R r ↔ L x-t • L v∈cubeSet k r:=by
    change (e (x-t • v)).1∈ball 0 (2*R) ∧ (e (x-t • v)).2∈cubeSet k r ↔ _
    rw [and_iff_right hK,he,L.map_sub,L.map_smul]
  by_cases hx':L x-t • L v∈cubeSet k r
  · rw [liftedCubeTest,cubeTest,indicator_of_mem (heq.mpr hx'),indicator_of_mem hx']
  · rw [liftedCubeTest,cubeTest,indicator_of_notMem (fun h=>hx' (heq.mp h)),indicator_of_notMem hx']

theorem liftedCubeTest_zero_of_image_off {n k:ℕ} {L:Ambient n→ₗ[ℝ] Ambient k}
    (e:Ambient n≃ₗ[ℝ] ((LinearMap.ker L)×Ambient k)) (he:∀x,(e x).2=L x)
    {R r:ℝ} (x:Ambient n) (hx:L x∉cubeSet k r):
    liftedCubeTest e R r x=0 := by
  rw [liftedCubeTest,indicator_of_notMem]
  intro h
  have h2:(e x).2∈cubeSet k r:=h.2
  rw [he] at h2
  exact hx h2

end
end R604
