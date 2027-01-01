module

public import Gap.Endpoint.CommonSpatialScore
public import Gap.Endpoint.CommonSpatialJets
public import Gap.Endpoint.RoundResidual

@[expose] public noncomputable section

namespace YauGap.Endpoint

open MeasureTheory Set Filter Moving Selection Heat Recovery InnerProductSpace
open scoped Topology ENNReal ContDiff InnerProductSpace

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}
variable {hn : 0 < n} {p : RoundDensityBounds ρ} {h : SmoothPair ρ A} {s : ℝ} {ι : Type*}

/-- Differentiation of a finite list of smooth ambient tests acts
componentwise for both spherical operators. -/
theorem round_gradient_laplacian_finsetSum (I : Finset ι) (f : ι → Amb n → ℝ)
    (hf : ∀ i ∈ I, ContDiff ℝ ∞ (f i)) :
    gradS (∑ i ∈ I, f i) = ∑ i ∈ I, gradS (f i) ∧ lapS (∑ i ∈ I, f i) = ∑ i ∈ I, lapS (f i) := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    have hG : gradS (0 : Amb n → ℝ) = 0 := by funext x; simp [gradS,gradient]
    have hL : lapS (0 : Amb n → ℝ) = 0 := by
      funext x
      rw [lapS,hG]
      simp [divS,covD]
    simpa only [Finset.sum_empty] using ⟨hG,hL⟩
  | @insert i I hi ih =>
    have hfi := hf i (Finset.mem_insert_self ..)
    have hft (j : ι) (hj : j ∈ I) := hf j (Finset.mem_insert_of_mem hj)
    have hsum : ContDiff ℝ ∞ (∑ j ∈ I, f j) := by
      rw [show (∑ j ∈ I, f j) = fun x => ∑ j ∈ I, f j x from funext (fun x => Finset.sum_apply x I f)]
      exact ContDiff.sum hft
    have hgot := ih hft
    simp only [Finset.sum_insert hi]
    exact ⟨(gradS_add hfi hsum).trans (congrArg _ hgot.1),
      (round_laplacian_add hfi hsum).trans (congrArg _ hgot.2)⟩

/-- The actual uncapped common density. Its time derivative is taken
before the jump to the artificial ceiling outside the positive interval. -/
def CommonPhysicalSources.raw (S : CommonPhysicalSources hn p h s ι) (r : ℝ) : Amb n → ℝ :=
  ∑ i ∈ S.indices, S.c i • (S.component i).density r

/-- The gradient square and Laplacian of the physical uncapped common
heat density obey the dimension-free differential estimates. -/
theorem CommonPhysicalSources.raw_spatial_bounds (S : CommonPhysicalSources hn p h s ι)
    (hs : 0 < s) {x : Amb n} (hx : ‖x‖ = Real.sqrt n) {t : ℝ} (ht : t ∈ Ioc 0 S.U) :
    ‖gradS (S.raw t) x‖^2 ≤ 32 * S.raw t x *
      (deriv (fun r => S.raw r x) t+(201/400)*S.raw t x/t) ∧
      |lapS (S.raw t) x| ≤ deriv (fun r => S.raw r x) t+(5/4)*S.raw t x/t := by
  let H := fun i r => (S.component i).density r
  let g := fun i => gradS (H i t) x
  let lap := fun i => lapS (H i t) x
  let D := fun i => deriv (fun r => H i r x) t
  let V := fun i => H i t x
  have hV (i : ι) : 0 ≤ V i :=
    ((S.component i).density_bounds hs.le ht.1 hx).1.trans ((S.component i).density_bounds hs.le ht.1 hx).2.1
  have hPos : 0 < S.raw t x := by
    have hh := (S.density_measurable_bounded hs hx).2.2.1 t ht
    rw [CommonPhysicalSources.density,ite_eq_left ht] at hh
    simpa only [CommonPhysicalSources.raw,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using hh
  have hG (i : ι) (hi : i ∈ S.indices) : ‖g i‖^2 ≤ 32*V i*(D i+(201/400)*V i/t) :=
    let O := S.component i
    common_component_grad_sq_le hn p h hs.le O.ε_pos O.b_nonneg O.M_nonneg O.u O.q O.source_bound
      O.obstacle_eq ht.1 (ht.2.trans (S.within_times i hi)) hx
  have hLap (i : ι) (hi : i ∈ S.indices) : |lap i| ≤ D i+(5/4)*V i/t :=
    let O := S.component i
    common_component_lap_le hn p h hs.le O.ε_pos O.b_nonneg O.M_nonneg O.u O.q O.source_bound
      O.obstacle_eq ht.1 (ht.2.trans (S.within_times i hi)) hx
  have hDiff (i : ι) (hi : i ∈ S.indices) :=
    let O := S.component i
    (common_component_moving_normal_score hn p h hs.le O.ε_pos O.b_nonneg O.M_nonneg O.u O.q
      O.source_bound O.obstacle_eq ht.1 (ht.2.trans (S.within_times i hi)) hx).1
  have hSmooth (i : ι) (hi : i ∈ S.indices) : ContDiff ℝ ∞ (H i t) := by
    let O := S.component i
    have hE : H i t = fun x => stressHeatApply (weighted ρ) (O.heatSource hs.le t) t x := by
      funext y
      apply integral_congr_ae
      filter_upwards [O.heatSource_ae hs.le t] with z hz
      change kernel n t y z * ((O.weight+auxiliaryQuartic (commonAuxiliaryCorrectionCoeff O.ε) t p (O.auxiliary t)) z) =
        kernel n t y z * O.heatSource hs.le t z
      rw [hz]
    rw [hE]
    have : IsProbabilityMeasure (weighted ρ) := h.2.2.1.1
    exact stressHeatApply_smooth hn h ht.1 ((Lp.memLp _).integrable (by norm_num))
  have hOps := round_gradient_laplacian_finsetSum S.indices (fun i => S.c i • H i t)
    (fun i hi => by change ContDiff ℝ ∞ (fun x => S.c i • H i t x); exact (hSmooth i hi).const_smul (S.c i))
  have hGrad : gradS (S.raw t) x = ∑ i ∈ S.indices, S.c i • g i := by
    rw [CommonPhysicalSources.raw]
    change gradS (∑ i ∈ S.indices, S.c i • H i t) x = _
    rw [hOps.1,Finset.sum_apply]
    exact Finset.sum_congr rfl fun i hi => congrFun (gradS_smul _ (hSmooth i hi)) x
  have hLs : lapS (S.raw t) x = ∑ i ∈ S.indices, S.c i*lap i := by
    rw [CommonPhysicalSources.raw]
    change lapS (∑ i ∈ S.indices, S.c i • H i t) x = _
    rw [hOps.2,Finset.sum_apply]
    exact Finset.sum_congr rfl fun i hi => congrFun (round_laplacian_smul (hSmooth i hi) _) x
  have hS : S.raw t x = ∑ i ∈ S.indices, S.c i*V i := by
    simp only [CommonPhysicalSources.raw,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,V,H]
  have hDeriv : deriv (fun r => S.raw r x) t = ∑ i ∈ S.indices, S.c i*D i := by
    have hh : HasDerivAt (fun r => ∑ i ∈ S.indices, S.c i*H i r x) (∑ i ∈ S.indices, S.c i*D i) t :=
      HasDerivAt.fun_sum (fun i hi => (hDiff i hi).1.hasDerivAt.const_mul _)
    simpa only [CommonPhysicalSources.raw,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using hh.deriv
  have hZ (i : ι) (hi : i ∈ S.indices) (h0 : V i = 0) : g i = 0 := by
    have hi' := hG i hi
    rw [h0,mul_zero,zero_mul] at hi'
    exact norm_eq_zero.mp ((sq_eq_zero_iff.mp (le_antisymm hi' (sq_nonneg _))))
  have hQ (i : ι) (hi : i ∈ S.indices) : ‖g i‖^2/V i ≤ 32*(D i+(201/400)*V i/t) := by
    by_cases hp : V i = 0
    · rw [hp,div_zero,mul_zero,zero_div,add_zero]
      have hh := (hDiff i hi).2
      change -(201/400)*V i/t ≤ D i at hh
      rw [hp,mul_zero,zero_div] at hh
      exact mul_nonneg (by norm_num) hh
    · rw [div_le_iff₀ (lt_of_le_of_ne (hV i) (fun h => hp h.symm))]
      convert hG i hi using 1 ; ring
  refine ⟨?_,?_⟩
  · have hF := common_fisher S.indices S.c V g (fun i hi => (S.positive i hi).le) (fun i _ => hV i) hZ
    rw [← hGrad,← hS] at hF
    have hF' := (div_le_iff₀ hPos).mp hF
    have hSum := Finset.sum_le_sum (fun i hi => mul_le_mul_of_nonneg_left (hQ i hi) (S.positive i hi).le)
    have hEq : (∑ i ∈ S.indices, S.c i*(32*(D i+(201/400)*V i/t))) =
        32*((∑ i ∈ S.indices, S.c i*D i)+(201/400)*(∑ i ∈ S.indices, S.c i*V i)/t) := by
      simp_rw [Finset.mul_sum,Finset.sum_div,← Finset.sum_add_distrib]
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [hEq,← hS,← hDeriv] at hSum
    exact hF'.trans ((mul_le_mul_of_nonneg_right hSum hPos.le).trans_eq (by ring))
  · rw [hLs,hDeriv,hS]
    calc
      _ ≤ ∑ i ∈ S.indices, |S.c i*lap i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ S.indices, S.c i*(D i+(5/4)*V i/t) := by
        apply Finset.sum_le_sum
        intro i hi
        rw [abs_mul,abs_of_pos (S.positive i hi)]
        exact mul_le_mul_of_nonneg_left (hLap i hi) (S.positive i hi).le
      _ = _ := by
        simp_rw [Finset.mul_sum,Finset.sum_div,← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring

end YauGap.Endpoint
