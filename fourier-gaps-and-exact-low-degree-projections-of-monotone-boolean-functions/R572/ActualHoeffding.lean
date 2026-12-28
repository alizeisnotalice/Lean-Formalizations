module
public import R572.ActualIndicatorProjection
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R572
open Set Finset Filter Topology
open scoped BigOperators Classical

def centeredWeight {n:ℕ} (x:Cube n) : ℝ := (weight x:ℝ)-(n:ℝ)/2

theorem weight_eq_sum_bits {n:ℕ} (x:Cube n) : (weight x:ℝ)=∑ i:Fin n,boolVal (x i) := by
  unfold weight
  -- Use the cardinal formula for the actual indicator.
  unfold boolVal
  rw [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]

theorem centeredWeight_eq_sum {n:ℕ} (x:Cube n) : centeredWeight x=(1/2:ℝ)*(∑ i:Fin n,sigma i x) := by
  unfold centeredWeight sigma
  rw [weight_eq_sum_bits,Finset.sum_sub_distrib,←Finset.mul_sum,Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_fin]
  ring

theorem centeredWeight_cons {n:ℕ} (b:Bool) (x:Cube n) :
    centeredWeight (Fin.cons b x)=centeredWeight x+boolVal b-1/2 := by
  rw [centeredWeight_eq_sum,centeredWeight_eq_sum,Fin.sum_univ_succ]
  unfold sigma
  simp
  ring

theorem cubeMean_exp_centered (n:ℕ) (t:ℝ) :
    cubeMean (fun x:Cube n=>Real.exp (t*centeredWeight x))=(Real.cosh (t/2))^n := by
  induction n with
  | zero =>
    have h : ∀ x:Cube 0, centeredWeight x=0 := by intro x;unfold centeredWeight weight;simp
    simp_rw [h,mul_zero,Real.exp_zero,mean_const,pow_zero]
  | succ n ih =>
    rw [cubeMean_cons]
    simp_rw [centeredWeight_cons]
    have h1 : (fun x:Cube n=>Real.exp (t*(centeredWeight x+boolVal true-1/2)))=
        fun x=>Real.exp (t/2)*Real.exp (t*centeredWeight x) := by
      funext x
      rw [←Real.exp_add]
      simp [boolVal]
      congr 1;ring
    have h2 : (fun x:Cube n=>Real.exp (t*(centeredWeight x+boolVal false-1/2)))=
        fun x=>Real.exp (-t/2)*Real.exp (t*centeredWeight x) := by
      funext x
      rw [←Real.exp_add]
      simp [boolVal]
      congr 1;ring
    rw [h1,h2,mean_smul,mean_smul,ih,pow_succ,Real.cosh_eq]
    ring
theorem cubeMean_exp_centered_le (n:ℕ) (t:ℝ) :
    cubeMean (fun x:Cube n=>Real.exp (t*centeredWeight x)) ≤ Real.exp ((n:ℝ)*t^2/8) := by
  rw [cubeMean_exp_centered]
  calc _ ≤ (Real.exp ((t/2)^2/2))^n := pow_le_pow_left₀ ((Real.cosh_pos _).le) (Real.cosh_le_exp_half_sq _) _
    _=_ := by rw [←Real.exp_nat_mul];congr 1;ring

theorem centeredWeight_pos_tail {n:ℕ} (hn:0 < n) (a:ℝ) (ha:0 ≤ a) :
    cubeMean (fun x:Cube n=>if a < centeredWeight x then (1:ℝ) else 0) ≤ Real.exp (-2*a^2/n) := by
  let t:ℝ:=4*a/n
  have ht:0 ≤ t := by unfold t;positivity
  have hN:0 < (n:ℝ) := by positivity
  have h1 : cubeMean (fun x:Cube n=>if a < centeredWeight x then (1:ℝ) else 0) ≤ 
      cubeMean (fun x:Cube n=>Real.exp (-t*a)*Real.exp (t*centeredWeight x)) :=
    mean_mono fun x=>by
      rw [←Real.exp_add]
      split_ifs with H
      · rw [←Real.exp_zero]
        exact Real.exp_le_exp.mpr (by nlinarith [mul_nonneg ht (sub_nonneg.mpr H.le)])
      · positivity
  rw [mean_smul] at h1
  calc _ ≤ _ := h1
    _ ≤ Real.exp (-t*a)*Real.exp ((n:ℝ)*t^2/8) :=
      mul_le_mul_of_nonneg_left (cubeMean_exp_centered_le n t) (by positivity)
    _=_ := by rw [←Real.exp_add];congr 1;unfold t;field_simp <;> ring

theorem centeredWeight_neg_tail {n:ℕ} (hn:0 < n) (a:ℝ) (ha:0 ≤ a) :
    cubeMean (fun x:Cube n=>if centeredWeight x < -a then (1:ℝ) else 0) ≤ Real.exp (-2*a^2/n) := by
  let t:ℝ:=4*a/n
  have ht:0 ≤ t := by unfold t;positivity
  have hN:0 < (n:ℝ) := by positivity
  have h1 : cubeMean (fun x:Cube n=>if centeredWeight x < -a then (1:ℝ) else 0) ≤ 
      cubeMean (fun x:Cube n=>Real.exp (-t*a)*Real.exp ((-t)*centeredWeight x)) :=
    mean_mono fun x=>by
      rw [←Real.exp_add]
      split_ifs with H
      · rw [←Real.exp_zero]
        exact Real.exp_le_exp.mpr (by nlinarith [mul_nonneg ht (sub_nonneg.mpr H.le)])
      · positivity
  rw [mean_smul] at h1
  calc _ ≤ _ := h1
    _ ≤ Real.exp (-t*a)*Real.exp ((n:ℝ)*(-t)^2/8) :=
      mul_le_mul_of_nonneg_left (cubeMean_exp_centered_le n (-t)) (by positivity)
    _=_ := by rw [←Real.exp_add];congr 1;unfold t;field_simp <;> ring

theorem actual_Hoeffding {n:ℕ} (hn:0 < n) (a:ℝ) (ha:0 ≤ a) :
    cubeMean (fun x:Cube n=>if a < |centeredWeight x| then (1:ℝ) else 0) ≤ 2*Real.exp (-2*a^2/n) := by
  have he : (fun x:Cube n=>if a < |centeredWeight x| then (1:ℝ) else 0)=
      fun x=>(if a < centeredWeight x then 1 else 0)+(if centeredWeight x < -a then 1 else 0) := by
    funext x
    by_cases h:0 ≤ centeredWeight x
    · rw [abs_of_nonneg h];simp [show ¬centeredWeight x < -a by linarith]
    · rw [abs_of_nonpos (le_of_not_ge h)]
      have h' : a < -centeredWeight x ↔ centeredWeight x < -a := by constructor <;> intro h <;> linarith
      simp [show ¬a < centeredWeight x by linarith,h']
  rw [he,mean_add]
  linarith [centeredWeight_pos_tail hn a ha,centeredWeight_neg_tail hn a ha]

theorem centeredWeight_degree {n:ℕ} : degreeLE 1 (centeredWeight (n:=n)) := by
  have he : centeredWeight (n:=n)=fun x=>(1/2:ℝ)*(∑ i:Fin n,sigma i x) := funext centeredWeight_eq_sum
  rw [he]
  apply degree_smul
  exact degree_sum _ _ fun i _=>degree_sigma i

theorem centeredWeight_variance (n:ℕ) :
    cubeMean (fun x:Cube n=>centeredWeight x^2)=(n:ℝ)/4 := by
  have he : centeredWeight (n:=n)=layerSynthesis 1 (fun _=>1/2) := by
    funext x
    rw [centeredWeight_eq_sum]
    unfold layerSynthesis
    rw [Finset.mul_sum]
    symm
    rw [sum_singleton_layer]
    simp [walsh_singleton]
  rw [he,layerSynthesis_sq]
  unfold layerEnergy
  rw [Finset.sum_const,nsmul_eq_mul,layer_card,Nat.choose_one_right]
  ring

theorem centeredWeight_fourth_le (n:ℕ) :
    cubeL4Square (centeredWeight (n:=n)) ≤ 3*(n:ℝ)/4 := by
  have h:=actual_bonami_beckner_fourth (centeredWeight_degree (n:=n))
  rw [centeredWeight_variance] at h
  norm_num at h ⊢
  linarith
end R572
