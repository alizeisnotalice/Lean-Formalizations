module
public import R551.ActualGaussianTests
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Topology.Algebra.InfiniteSum.Real
@[expose] public section
noncomputable section
namespace R551
open Filter Topology Set
open scoped RealInnerProductSpace ENNReal

def gaussianMixture {d : ℕ} {ι : Type*} (b : ι→ℝ) (c : ι→Space d) (x : Space d) : ℝ :=
  ∑' i, b i*Real.exp (-‖x-c i‖^2)

def gaussianLinear {d : ℕ} (x c : Space d) : Space d→L[ℝ]ℝ :=
  (-2:ℝ) • innerSL ℝ (x-c)

theorem gaussianLinear_norm {d : ℕ} (x c : Space d) :
    ‖gaussianLinear x c‖=2*‖x-c‖ := by
  unfold gaussianLinear
  rw [norm_smul, innerSL_apply_norm]
  norm_num

def gaussianCoefficient {d : ℕ} (x c : Space d) (b : ℝ) (n : ℕ) :
    ContinuousMultilinearMap ℝ (fun _ : Fin n => Space d) ℝ :=
  (b*Real.exp (-‖x-c‖^2)/(n.factorial:ℝ)) •
    (ContinuousMultilinearMap.mkPiAlgebraFin ℝ n ℝ).compContinuousLinearMap
      (fun _ => gaussianLinear x c)

def gaussianMajorant {d : ℕ} (x c : Space d) (b : ℝ) (n : ℕ) : ℝ :=
  |b| *Real.exp (-‖x-c‖^2)*(2*‖x-c‖)^n/(n.factorial:ℝ)

theorem gaussianCoefficient_norm {d : ℕ} (x c : Space d) (b : ℝ) (n : ℕ) :
    ‖gaussianCoefficient x c b n‖≤gaussianMajorant x c b n := by
  unfold gaussianCoefficient gaussianMajorant
  rw [norm_smul,Real.norm_eq_abs,abs_div,abs_mul,abs_of_nonneg (Real.exp_nonneg _),
    abs_of_nonneg (by positivity : (0:ℝ)≤n.factorial)]
  have h := ContinuousMultilinearMap.norm_compContinuousLinearMap_le
      (ContinuousMultilinearMap.mkPiAlgebraFin ℝ n ℝ) (fun _ => gaussianLinear x c)
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin,gaussianLinear_norm,
    ContinuousMultilinearMap.norm_mkPiAlgebraFin,one_mul] at h
  calc _ ≤ (|b| *Real.exp (-‖x-c‖^2)/(n.factorial:ℝ))*(2*‖x-c‖)^n := by gcongr
    _ = _ := by ring

theorem gaussianMajorant_nonneg {d : ℕ} (x c : Space d) (b : ℝ) (n : ℕ) :
    0≤gaussianMajorant x c b n := by unfold gaussianMajorant; positivity

theorem gaussianMajorant_sum {d : ℕ} (x c : Space d) (b : ℝ) :
    Summable (gaussianMajorant x c b) ∧
      (∑' n, gaussianMajorant x c b n)≤ |b| *Real.exp 1 := by
  have h := Real.summable_pow_div_factorial (2*‖x-c‖)
  have he : ∀ n, gaussianMajorant x c b n =
      (|b| *Real.exp (-‖x-c‖^2))*((2*‖x-c‖)^n/(n.factorial:ℝ)) := by
    intro n; unfold gaussianMajorant; ring
  rw [funext he]
  refine ⟨h.mul_left _,?_⟩
  have hexp (t : ℝ) : (∑' n:ℕ,t^n/(n.factorial:ℝ))=Real.exp t := by
    rw [Real.exp_eq_exp_ℝ]
    exact (congrFun (NormedSpace.exp_eq_tsum_div (𝔸:=ℝ)) t).symm
  rw [tsum_mul_left,hexp,mul_assoc,←Real.exp_add]
  gcongr
  nlinarith [sq_nonneg (‖x-c‖-1)]

theorem gaussianCoefficient_summable {d : ℕ} {ι : Type*} (b : ι→ℝ) (c : ι→Space d)
    (hb : Summable (fun i => |b i|)) (x : Space d) :
    Summable (fun p : ι×ℕ => ‖gaussianCoefficient x (c p.1) (b p.1) p.2‖) := by
  have hm : Summable (fun p : ι×ℕ => gaussianMajorant x (c p.1) (b p.1) p.2) := by
    apply (summable_prod_of_nonneg (fun p => gaussianMajorant_nonneg _ _ _ _)).mpr
    refine ⟨fun i => (gaussianMajorant_sum x (c i) (b i)).1,?_⟩
    apply Summable.of_nonneg_of_le (fun i => tsum_nonneg (gaussianMajorant_nonneg _ _ _))
      (fun i => (gaussianMajorant_sum x (c i) (b i)).2) (hb.mul_right (Real.exp 1))
  exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun _ => gaussianCoefficient_norm _ _ _ _) hm

theorem gaussianCoefficient_apply {d : ℕ} (x c y : Space d) (b : ℝ) (n : ℕ) :
    gaussianCoefficient x c b n (fun _=>y) =
      (b*Real.exp (-‖x-c‖^2)) * ((-2*⟪x-c,y⟫)^n/(n.factorial:ℝ)) := by
  unfold gaussianCoefficient gaussianLinear
  simp [ContinuousMultilinearMap.compContinuousLinearMap_apply,
    ContinuousMultilinearMap.mkPiAlgebraFin_apply,innerSL_apply_apply]
  rw [inner_sub_left]
  ring_nf

theorem gaussianMixture_analytic {d : ℕ} {ι : Type*} [Countable ι] (b : ι→ℝ) (c : ι→Space d)
    (hb : Summable (fun i => |b i|)) : AnalyticOnNhd ℝ (gaussianMixture b c) univ := by
  classical
  intro x hx
  let a (i : ι) (n : ℕ) := gaussianCoefficient x (c i) (b i) n
  have ha : Summable (fun p : ℕ×ι => ‖a p.2 p.1‖) :=
    (gaussianCoefficient_summable b c hb x).prod_symm
  let p : FormalMultilinearSeries ℝ (Space d) ℝ := fun n => ∑' i, a i n
  have hai (n : ℕ) : Summable (fun i => ‖a i n‖) := ha.prod_factor n
  have hp : Summable (fun n => ‖p n‖) := Summable.of_nonneg_of_le
    (fun _ => norm_nonneg _) (fun n => norm_tsum_le_tsum_norm (hai n)) ha.prod
  let f (z : Space d) := ∑' i, b i*Real.exp (-‖x-c i‖^2)*Real.exp (-2*⟪x-c i,z-x⟫)
  have hP : HasFPowerSeriesOnBall f p x 1 := by
    refine ⟨?_,by norm_num,?_⟩
    · exact_mod_cast p.le_radius_of_summable_norm (r:=1) (by simpa using hp)
    intro y hy
    have hny : ‖y‖≤1 := by
      have hy' : ‖y‖ₑ<1 := by simpa [Metric.mem_eball,edist_zero_right] using hy
      have hy'' := ENNReal.toReal_lt_toReal (by simp : ‖y‖ₑ≠⊤) (by simp : (1:ℝ≥0∞)≠⊤) |>.mpr hy'
      simpa using hy''.le
    have hbound (q : ℕ×ι) : ‖a q.2 q.1 (fun _=>y)‖ ≤ ‖a q.2 q.1‖ := by
      calc _ ≤ ‖a q.2 q.1‖ * ∏ j : Fin q.1, ‖y‖ := (a q.2 q.1).le_opNorm _
        _ ≤ _ := by
          rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
          exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hny)
    have hs : Summable (fun q : ℕ×ι => a q.2 q.1 (fun _=>y)) :=
      (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hbound ha).of_norm
    have hterm (n : ℕ) : p n (fun _=>y) = ∑' i, a i n (fun _=>y) :=
      tsum_apply (hai n).of_norm _
    simp_rw [hterm]
    convert hs.prod.hasSum using 1
    rw [←hs.tsum_comm]
    unfold f
    simp only [add_sub_cancel_left]
    apply tsum_congr
    intro i
    change b i * Real.exp (-‖x-c i‖^2) * Real.exp (-2*⟪x-c i,y⟫) =
      ∑' n, gaussianCoefficient x (c i) (b i) n (fun _=>y)
    simp_rw [gaussianCoefficient_apply]
    rw [tsum_mul_left]
    congr 1
    rw [Real.exp_eq_exp_ℝ]
    exact congrFun (NormedSpace.exp_eq_tsum_div (𝔸:=ℝ)) _
  have hF : AnalyticAt ℝ f x := hP.analyticAt
  have hG : AnalyticAt ℝ (fun z : Space d => Real.exp (-‖z-x‖^2)) x := by
    have hh : AnalyticAt ℝ (fun z : Space d => ‖z‖^2) (x-x) := by
      have heq : (fun z : Space d => ‖z‖^2) = fun z => ∑ i : Fin d, (z i)^2 := by
        funext z
        simp [PiLp.norm_sq_eq_of_L2,Real.norm_eq_abs]
      rw [heq]
      apply Finset.analyticAt_fun_sum
      intro i hi
      exact ((PiLp.proj (p:=2) (𝕜:=ℝ) (β:=fun _ : Fin d => ℝ) i).analyticAt _).pow 2
    have hsub : AnalyticAt ℝ (fun z : Space d => z-x) x := analyticAt_id.sub analyticAt_const
    have hcomp : AnalyticAt ℝ (fun z : Space d => ‖z-x‖^2) x :=
      AnalyticAt.comp (f:=fun z : Space d=>z-x) (g:=fun z : Space d=>‖z‖^2) hh hsub
    exact hcomp.neg.rexp'
  apply (hG.mul hF).congr
  filter_upwards with z
  unfold gaussianMixture f
  simp only [Pi.mul_apply]
  rw [←tsum_mul_left]
  apply tsum_congr
  intro i
  calc
    Real.exp (-‖z-x‖^2)*(b i*Real.exp (-‖x-c i‖^2)*Real.exp (-2*⟪x-c i,z-x⟫)) = b i*Real.exp ((-‖z-x‖^2-‖x-c i‖^2)+(-2*⟪x-c i,z-x⟫)) := by
      rw [Real.exp_add,show -‖z-x‖^2-‖x-c i‖^2 = (-‖z-x‖^2)+(-‖x-c i‖^2) by ring,Real.exp_add]; ring
    _ = _ := by
      congr 2
      have he : z-c i=z-x+(x-c i) := by abel
      rw [he,norm_add_sq_real,real_inner_comm (z-x)]
      ring
end R551
