module
public import R572.ActualCubeSplit
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R572
open Set Finset Filter Topology
open scoped BigOperators Classical

def cubeL4Square {n:ℕ} (f:Cube n→ℝ) : ℝ :=
  Real.sqrt (cubeMean (fun x=>f x^4))
def weightedFourierEnergy {n:ℕ} (f:Cube n→ℝ) : ℝ :=
  ∑ S:Finset (Fin n),(3:ℝ)^S.card*coeff f S^2

theorem cube_mean_cauchy_schwarz {n:ℕ} (f g:Cube n→ℝ) :
    cubeMean (fun x=>f x*g x)≤
      Real.sqrt (cubeMean (fun x=>f x^2))*Real.sqrt (cubeMean (fun x=>g x^2)) := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Cube n)) f g
  have hp : 0<(2:ℝ)^n := by positivity
  have hsq : (cubeMean (fun x=>f x*g x))^2≤cubeMean (fun x=>f x^2)*cubeMean (fun x=>g x^2) := by
    unfold cubeMean
    rw [div_pow,div_mul_div_comm,←pow_two]
    exact div_le_div_of_nonneg_right h (by positivity)
  have hs : 0≤Real.sqrt (cubeMean (fun x=>f x^2))*Real.sqrt (cubeMean (fun x=>g x^2)) := by positivity
  have he := Real.sq_sqrt (mean_sq_nonnegative f)
  have he' := Real.sq_sqrt (mean_sq_nonnegative g)
  apply le_of_sq_le_sq _ hs
  rw [mul_pow,he,he']
  exact hsq

theorem cubeL4Square_nonnegative {n:ℕ} (f:Cube n→ℝ) : 0≤cubeL4Square f := Real.sqrt_nonneg _
theorem cubeL4Square_sq {n:ℕ} (f:Cube n→ℝ) : cubeL4Square f^2=cubeMean (fun x=>f x^4) :=
  Real.sq_sqrt (mean_nonnegative fun x=>by positivity)

theorem hypercontractive_head {n:ℕ} (f:Cube (n+1)→ℝ) :
    cubeL4Square f≤cubeL4Square (headEven f)+3*cubeL4Square (headOdd f) := by
  let A:=headEven f
  let B:=headOdd f
  have hM : cubeMean (fun x=>f x^4)=cubeMean (fun x=>((A x+B x)^4+(A x-B x)^4)/2) := by
    rw [cubeMean_cons]
    have h1 : (fun x:Cube n=>f (Fin.cons true x)^4)=(fun x=>(A x+B x)^4) := by
      funext x; rw [(headEvenOdd_reconstruct f x).1]
    have h2 : (fun x:Cube n=>f (Fin.cons false x)^4)=(fun x=>(A x-B x)^4) := by
      funext x; rw [(headEvenOdd_reconstruct f x).2]
    rw [h1,h2]
    have H : (fun x:Cube n=>((A x+B x)^4+(A x-B x)^4)/2)=
        (fun x=>(1/2:ℝ)*((A x+B x)^4+(A x-B x)^4)) := by funext x; ring
    rw [H,mean_smul,mean_add]
    ring
  have hP : cubeMean (fun x=>((A x+B x)^4+(A x-B x)^4)/2)≤
      cubeMean (fun x=>(A x^2+3*B x^2)^2) := mean_mono (fun x=>by nlinarith [pow_nonneg (sq_nonneg (B x)) 2])
  have hE : cubeMean (fun x=>(A x^2+3*B x^2)^2)=
      cubeMean (fun x=>A x^4)+6*cubeMean (fun x=>A x^2*B x^2)+9*cubeMean (fun x=>B x^4) := by
    have H : (fun x:Cube n=>(A x^2+3*B x^2)^2)=(fun x=>(A x^4+6*(A x^2*B x^2))+9*B x^4) := by
      funext x; ring
    rw [H,mean_add,mean_add,mean_smul,mean_smul]
  have hc := cube_mean_cauchy_schwarz (fun x:Cube n=>A x^2) (fun x=>B x^2)
  have hh : cubeMean (fun x:Cube n=>A x^2*B x^2)≤cubeL4Square A*cubeL4Square B := by
    unfold cubeL4Square
    have he (h:Cube n→ℝ) : (fun x=>(h x^2)^2)=(fun x=>h x^4) := by funext x; ring
    rw [he A,he B] at hc
    exact hc
  have hF := cubeL4Square_sq f
  have hA := cubeL4Square_sq A
  have hB := cubeL4Square_sq B
  rw [hM] at hF
  rw [hE] at hP
  change cubeL4Square f≤cubeL4Square A+3*cubeL4Square B
  apply le_of_sq_le_sq _ (by positivity [cubeL4Square_nonnegative A,cubeL4Square_nonnegative B])
  nlinarith

theorem weightedFourierEnergy_split {n:ℕ} (f:Cube (n+1)→ℝ) :
    weightedFourierEnergy f=weightedFourierEnergy (headEven f)+3*weightedFourierEnergy (headOdd f) := by
  unfold weightedFourierEnergy
  rw [sum_setSplit]
  simp_rw [addHead_card]
  simp only [Bool.false_eq_true,ite_false,ite_true,add_zero,pow_succ]
  have h0 : ∀ S:Finset (Fin n),coeff f (addHead false S)=coeff (headEven f) S := fun S=>(headEven_coeff f S).symm
  simp_rw [h0,←headOdd_coeff]
  rw [add_comm,Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro S hS
  ring

theorem hypercontractive_weighted (n:ℕ) (f:Cube n→ℝ) :
    cubeL4Square f≤weightedFourierEnergy f := by
  induction n with
  | zero =>
    let x:Cube 0:=fun i=>Fin.elim0 i
    have hS : (Finset.univ:Finset (Finset (Fin 0)))={∅} := by
      ext S
      simp only [Finset.mem_univ,Finset.mem_singleton,true_iff]
      exact Subsingleton.elim S ∅
    have hx : (Finset.univ:Finset (Cube 0))={x} := by
      ext y
      simp only [Finset.mem_univ,Finset.mem_singleton,true_iff]
      funext i; exact Fin.elim0 i
    unfold cubeL4Square weightedFourierEnergy cubeMean coeff
    rw [hS]
    simp [hx,cubeMean,walsh_empty]
    apply (Real.sqrt_le_left (sq_nonneg _)).mpr
    ring_nf
    exact le_rfl
  | succ n ih =>
    rw [weightedFourierEnergy_split]
    exact (hypercontractive_head f).trans (add_le_add (ih _) (mul_le_mul_of_nonneg_left (ih _) (by norm_num)))

theorem actual_bonami_beckner_fourth {n d:ℕ} {f:Cube n→ℝ} (hf:degreeLE d f) :
    cubeL4Square f≤(3:ℝ)^d*cubeMean (fun x=>f x^2) := by
  refine (hypercontractive_weighted n f).trans ?_
  unfold weightedFourierEnergy
  rw [parseval,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro S hS
  by_cases hs:S.card≤d
  · exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hs) (sq_nonneg _)
  · simp [(degreeLE_iff_coeff _).mp hf S (by omega)]

end R572
