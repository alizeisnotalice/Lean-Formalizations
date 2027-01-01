module
public import R587.ActualOrthogonalToeplitzPair
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
@[expose] public section
noncomputable section
namespace R587
open scoped ComplexInnerProductSpace ENNReal Topology
open Set Filter MeasureTheory
variable {H:Type*}[NormedAddCommGroup H][InnerProductSpace ℂ H][CompleteSpace H]
variable {ι:Type*}[Countable ι]
set_option maxHeartbeats 1000000

theorem orthogonal_scaled_finset_bound (X:ι→H)(hOrth:Pairwise fun i j=>⟪X i,X j⟫=0)
    (hX:HasSum (fun g=>‖X g‖^2) 1)(a:ι→ℂ)(ha:∀i,‖a i‖≤1)(S:Finset ι):
    ‖∑i∈S,a i•X i‖≤1:=by
  classical
  have he:‖∑i∈S,a i•X i‖^2=∑i∈S,‖a i‖^2*‖X i‖^2:=by
    rw [@norm_sq_eq_re_inner ℂ _ _ _]
    rw [sum_inner]
    change (∑ i∈S,⟪a i•X i,∑j∈S,a j•X j⟫).re=_
    rw [Complex.re_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [inner_sum,Finset.sum_eq_single_of_mem i hi]
    · rw [inner_smul_left,inner_smul_right,inner_self_eq_norm_sq_to_K]
      change ((starRingEnd ℂ) (a i)*(a i*(↑‖X i‖:ℂ)^2)).re=_
      rw [←mul_assoc,←Complex.ofReal_pow,←Complex.normSq_eq_conj_mul_self,Complex.normSq_eq_norm_sq,←Complex.ofReal_mul,Complex.ofReal_re]
    · intro j hj hij
      rw [inner_smul_left,inner_smul_right,hOrth hij.symm,mul_zero,mul_zero]
  have H:(∑i∈S,‖a i‖^2*‖X i‖^2)≤1:=by
    calc
      _≤∑i∈S,‖X i‖^2:=Finset.sum_le_sum (fun i _=>mul_le_of_le_one_left (sq_nonneg _) (by nlinarith [norm_nonneg (a i),ha i]))
      _≤1:=hX.summable.sum_le_tsum S (fun i _=>sq_nonneg _) |>.trans_eq hX.tsum_eq
  nlinarith [norm_nonneg (∑i∈S,a i•X i)]

theorem orthogonalToeplitzEntry_integral (X:ι→H)(hOrth:Pairwise fun i j=>⟪X i,X j⟫=0)
    (hX:HasSum (fun g=>‖X g‖^2) 1)(r:ι→ℤ)(Z:ℝ→H)
    (hZ:∀t:ℝ,HasSum (fun g=>toeplitzPhase ((r g:ℝ)*t)•X g) (Z t))
    (I:Set ℝ)(hI:volume I<⊤)(b:ℤ):
    HasSum (fun g=>toeplitzScalarCoeff I (b-r g)•X g)
      (∫ t in I,(toeplitzPhase (-(b:ℝ)*t)/(2*Real.pi:ℝ))•Z t):=by
  classical
  let μ:Measure ℝ:=volume.restrict I
  letI : IsFiniteMeasure μ:=⟨by rw [Measure.restrict_apply MeasurableSet.univ,univ_inter]; exact hI⟩
  let F:=fun (S:Finset ι) t=>∑g∈S,(toeplitzPhase (-((b-r g:ℤ):ℝ)*t)/(2*Real.pi:ℝ))•X g
  let G:=fun t=>(toeplitzPhase (-(b:ℝ)*t)/(2*Real.pi:ℝ))•Z t
  have hC:∀ S:Finset ι,Continuous (F S):=by
    intro S
    unfold F toeplitzPhase
    fun_prop
  have hI':∀ S:Finset ι,∀t,‖F S t‖≤1:=by
    intro S t
    apply orthogonal_scaled_finset_bound X hOrth hX
    intro g
    rw [norm_div,toeplitzPhase_norm,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    exact (div_le_iff₀ (by positivity)).mpr (by linarith [Real.pi_gt_three])
  have hLim:∀t, Tendsto (fun S:Finset ι=>F S t) atTop (𝓝 (G t)):=by
    intro t
    have H:HasSum (fun g=>(toeplitzPhase (-(b:ℝ)*t)/(2*Real.pi:ℝ))•(toeplitzPhase ((r g:ℝ)*t)•X g)) (G t):=
      (hZ t).const_smul _
    apply H.congr_fun
    intro g
    rw [smul_smul]
    have he:toeplitzPhase (-((b-r g:ℤ):ℝ)*t)=toeplitzPhase (-(b:ℝ)*t)*toeplitzPhase ((r g:ℝ)*t):=by
      rw [←toeplitzPhase_add]
      congr 1
      push_cast
      ring
    rw [he]
    congr 1
    ring
  have H:=tendsto_integral_filter_of_dominated_convergence (μ:=μ) (l:=(atTop:Filter (Finset ι))) (F:=F) (f:=G) (fun _=>1)
    (Eventually.of_forall fun S=>(hC S).aestronglyMeasurable)
    (Eventually.of_forall fun S=>Eventually.of_forall (hI' S))
    (integrable_const 1) (Eventually.of_forall hLim)
  apply H.congr
  intro S
  unfold F
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro g hg
    rw [integral_smul_const]
    unfold toeplitzScalarCoeff
    congr 1
    rw [integral_div]
  · intro g hg
    apply Integrable.of_bound (by unfold toeplitzPhase;fun_prop : AEStronglyMeasurable _ μ) (‖X g‖)
    apply Eventually.of_forall
    intro t
    rw [norm_smul,norm_div,toeplitzPhase_norm,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    exact mul_le_of_le_one_left (norm_nonneg _) ((div_le_iff₀ (by positivity)).mpr (by linarith [Real.pi_gt_three]))

end R587
