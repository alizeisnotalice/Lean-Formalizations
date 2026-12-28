module
public import R552.ActualDiskMobius
public import R552.ActualCircleIntegralFunctional
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R552
open Set Filter Topology MeasureTheory
open scoped ENNReal BigOperators ComplexConjugate

def circleMobius (r : ℝ) (hr0 : 0<r) (hr1 : r<1) (t : CirclePoint) : CirclePoint :=
  (AddCircle.homeomorphCircle (T:=2*Real.pi) (by positivity)).symm
    ⟨diskMobius r (AddCircle.toCircle t:ℂ),by
      change diskMobius r (AddCircle.toCircle t:ℂ) ∈ Metric.sphere (0:ℂ) 1
      rw [Metric.mem_sphere,dist_zero_right]
      exact diskMobius_norm_one hr0 hr1 (Circle.norm_coe (AddCircle.toCircle t))⟩

theorem circleMobius_toCircle (r : ℝ) (hr0 : 0<r) (hr1 : r<1) (t : CirclePoint) :
    (AddCircle.toCircle (circleMobius r hr0 hr1 t):ℂ)=diskMobius r (AddCircle.toCircle t:ℂ) := by
  unfold circleMobius
  rw [←AddCircle.homeomorphCircle_apply (by positivity : (2*Real.pi)≠0)]
  simp

theorem circleMobius_continuous (r : ℝ) (hr0 : 0<r) (hr1 : r<1) :
    Continuous (circleMobius r hr0 hr1) := by
  let z (t:CirclePoint) : ℂ := AddCircle.toCircle t
  have hz : Continuous z := continuous_induced_dom.comp AddCircle.continuous_toCircle
  have hmap : Continuous (fun t => diskMobius r (z t)) := by
    unfold diskMobius
    exact (continuous_const.sub hz).div (continuous_const.sub (continuous_const.mul hz))
      (fun t => diskMobius_den_ne hr0 hr1 (Circle.norm_coe (AddCircle.toCircle t)).le)
  have hmem (t:CirclePoint) : diskMobius r (z t)∈Metric.sphere 0 1 := by
    rw [Metric.mem_sphere,dist_zero_right]
    exact diskMobius_norm_one hr0 hr1 (Circle.norm_coe (AddCircle.toCircle t))
  have hsub : Continuous (fun t:CirclePoint => (⟨diskMobius r (z t),hmem t⟩ : Circle)) :=
    hmap.subtype_mk hmem
  exact (AddCircle.homeomorphCircle (T:=2*Real.pi) (by positivity)).symm.continuous.comp hsub

theorem circleMobius_involutive (r : ℝ) (hr0 : 0<r) (hr1 : r<1) :
    Function.Involutive (circleMobius r hr0 hr1) := by
  intro t
  apply AddCircle.injective_toCircle (by positivity : (2*Real.pi)≠0)
  apply Subtype.ext
  rw [circleMobius_toCircle,circleMobius_toCircle,diskMobius_involution hr0 hr1 (Circle.norm_coe _).le]

def circlePoisson (r : ℝ) (t : CirclePoint) : ℝ := poissonKernel 0 (r:ℂ) (AddCircle.toCircle t:ℂ)

theorem circlePoisson_continuous {r : ℝ} (hr0 : 0<r) (hr1 : r<1) :
    Continuous (circlePoisson r) := by
  have hz : Continuous (fun x:CirclePoint=>(AddCircle.toCircle x:ℂ)) :=
    continuous_induced_dom.comp AddCircle.continuous_toCircle
  have hw : (r:ℂ)∉Metric.sphere (0:ℂ) |(1:ℝ)| := by
    rw [abs_one,Metric.mem_sphere,dist_zero_right,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr0]
    exact ne_of_lt hr1
  exact (continuousOn_poissonKernel_sphere hw).comp_continuous hz
    (fun x=>by rw [abs_one,Metric.mem_sphere,dist_zero_right];exact Circle.norm_coe _)

theorem diskMobius_diffContOnCl {r : ℝ} (hr0 : 0<r) (hr1 : r<1) :
    DiffContOnCl ℂ (diskMobius r) (Metric.ball 0 1) := by
  constructor
  · intro z hz
    have hz1 : ‖z‖<1 := by simpa [Metric.mem_ball,dist_zero_right] using hz
    have hn : 1-(r:ℂ)*z≠0 := diskMobius_den_ne hr0 hr1 hz1.le
    exact ((differentiableAt_const _).sub differentiableAt_id).div
      ((differentiableAt_const _).sub ((differentiableAt_const _).mul differentiableAt_id)) hn |>.differentiableWithinAt
  · rw [closure_ball (0:ℂ) (by norm_num : (1:ℝ)≠0)]
    exact (continuous_const.sub continuous_id).continuousOn.div
      (continuous_const.sub (continuous_const.mul continuous_id)).continuousOn
      (fun z hz => diskMobius_den_ne hr0 hr1 (by simpa [Metric.mem_closedBall,dist_zero_right] using hz))

theorem actual_fourier_nat_circle (k : ℕ) (t : CirclePoint) :
    AddCircle.fourier (k:ℤ) t=(AddCircle.toCircle t:ℂ)^k := by
  induction k with
  | zero => simpa using (AddCircle.fourier_zero (x:=t))
  | succ k ih => rw [Nat.cast_succ,AddCircle.fourier_add,ih,AddCircle.fourier_one,pow_succ]

theorem circleMobius_fourier_nat {r : ℝ} (hr0 : 0<r) (hr1 : r<1) (k : ℕ) :
    (∫ t : CirclePoint,AddCircle.fourier (k:ℤ) (circleMobius r hr0 hr1 t) ∂circleProbability)=
      (r:ℂ)^k := by
  simp_rw [actual_fourier_nat_circle,circleMobius_toCircle]
  rw [←actual_circleAverage_haar (fun z => diskMobius r z^k)]
  have h0:=diskMobius_diffContOnCl hr0 hr1
  have h : DiffContOnCl ℂ (fun z=>diskMobius r z^k) (Metric.ball 0 |(1:ℝ)|) := by
    rw [abs_one]
    exact ⟨h0.differentiableOn.pow k,h0.continuousOn.pow k⟩
  simpa [diskMobius] using h.circleAverage

theorem circlePoisson_fourier_nat {r : ℝ} (hr0 : 0<r) (hr1 : r<1) (k : ℕ) :
    (∫ t : CirclePoint,(circlePoisson r t:ℂ)*AddCircle.fourier (k:ℤ) t ∂circleProbability)=(r:ℂ)^k := by
  simp_rw [actual_fourier_nat_circle,circlePoisson]
  rw [←actual_circleAverage_haar (fun z => (poissonKernel 0 (r:ℂ) z:ℂ)*z^k)]
  have h : DiffContOnCl ℂ (fun z : ℂ => z^k) (Metric.ball 0 1) :=
    (differentiable_id.pow k).diffContOnCl
  have hr : (r:ℂ)∈Metric.ball 0 1 := by simpa [Metric.mem_ball,dist_zero_right,Complex.norm_real,abs_of_pos hr0]
  have hh:=h.circleAverage_poissonKernel_smul hr
  convert hh using 1

theorem circleMobius_fourier_all {r : ℝ} (hr0 : 0<r) (hr1 : r<1) (k : ℤ) :
    (∫ t : CirclePoint,AddCircle.fourier k (circleMobius r hr0 hr1 t) ∂circleProbability)=
      (∫ t : CirclePoint,(circlePoisson r t:ℂ)*AddCircle.fourier k t ∂circleProbability) := by
  cases k with
  | ofNat k => exact (circleMobius_fourier_nat hr0 hr1 k).trans (circlePoisson_fourier_nat hr0 hr1 k).symm
  | negSucc k => 
    rw [show Int.negSucc k=-((k+1:ℕ):ℤ) by rfl]
    simp_rw [AddCircle.fourier_neg]
    rw [integral_conj]
    have he (t : CirclePoint) : (circlePoisson r t:ℂ)*conj (AddCircle.fourier ((k+1:ℕ):ℤ) t)=
      conj ((circlePoisson r t:ℂ)*AddCircle.fourier ((k+1:ℕ):ℤ) t) := by simp
    simp_rw [he]
    rw [integral_conj]
    exact congrArg conj ((circleMobius_fourier_nat hr0 hr1 (k+1)).trans (circlePoisson_fourier_nat hr0 hr1 (k+1)).symm)

theorem actual_mobiusHaar_continuous {r : ℝ} (hr0 : 0<r) (hr1 : r<1)
    (f : C(CirclePoint,ℂ)) :
    (∫ t : CirclePoint,f (circleMobius r hr0 hr1 t) ∂circleProbability)=
      (∫ t : CirclePoint,(circlePoisson r t:ℂ)*f t ∂circleProbability) := by
  let L₁ := weightedCircleFunctional _ (circleMobius_continuous r hr0 hr1) (fun _ => 1) continuous_const
  let L₂ := weightedCircleFunctional id continuous_id (circlePoisson r) (circlePoisson_continuous hr0 hr1)
  have h : L₁=L₂ := circleFunctional_eq_of_fourier _ _ fun k => by
    dsimp only [L₁,L₂]
    rw [weightedCircleFunctional_apply,weightedCircleFunctional_apply]
    simpa only [Complex.ofReal_one,one_mul,id_eq] using circleMobius_fourier_all hr0 hr1 k
  simpa [L₁,L₂] using congrArg (fun L : C(CirclePoint,ℂ)→L[ℂ]ℂ => L f) h

end R552
