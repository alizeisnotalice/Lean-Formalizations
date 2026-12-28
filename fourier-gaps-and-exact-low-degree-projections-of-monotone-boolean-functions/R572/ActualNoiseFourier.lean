module
public import R572.ActualFiniteProbability
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace R572
open Set Finset Filter Topology
open scoped BigOperators Classical

abbrev NoiseInput (n:ℕ):=Fin n→Bool×Bool
def noiseLeft {n:ℕ} (z:NoiseInput n) : Cube n := fun i=>(z i).1
def noiseRight {n:ℕ} (z:NoiseInput n) : Cube n := fun i=>(z i).2
def noiseBitWeight (z:Bool×Bool) : ℝ := if z.1=z.2 then 3/8 else 1/8
def noiseWeight (n:ℕ) : NoiseInput n→ℝ := productWeight (fun _=>noiseBitWeight)

theorem noiseBitWeight_probability : probabilityWeight noiseBitWeight := by
  constructor
  · intro z;unfold noiseBitWeight;split_ifs <;> norm_num
  · rw [Fintype.sum_prod_type,Fintype.sum_bool];simp [Fintype.sum_bool,noiseBitWeight];norm_num

theorem noiseWeight_probability (n:ℕ) : probabilityWeight (noiseWeight n) :=
  productWeight_probability _ fun _=>noiseBitWeight_probability

def noiseCharacterFactor (b c:Bool) (z:Bool×Bool) : ℝ :=
  (if b then 2*boolVal z.1-1 else 1)*(if c then 2*boolVal z.2-1 else 1)

theorem noiseCharacterFactor_mean (b c:Bool) :
    finiteExpectation noiseBitWeight (noiseCharacterFactor b c)=
      if b=c then (if b then 1/2 else 1) else 0 := by
  unfold finiteExpectation
  rw [Fintype.sum_prod_type,Fintype.sum_bool]
  cases b <;> cases c <;> norm_num [Fintype.sum_bool,noiseBitWeight,noiseCharacterFactor,boolVal]

theorem noiseWalsh_factor {n:ℕ} (S T:Finset (Fin n)) (z:NoiseInput n) :
    walsh S (noiseLeft z)*walsh T (noiseRight z)=
      ∏ i:Fin n,noiseCharacterFactor (decide (i∈S)) (decide (i∈T)) (z i) := by
  unfold noiseCharacterFactor
  simp_rw [decide_eq_true_eq,Finset.prod_mul_distrib]
  unfold walsh
  rw [←Finset.prod_filter,←Finset.prod_filter]
  have hS : Finset.univ.filter (fun i:Fin n=>i∈S)=S := by ext i;simp
  have hT : Finset.univ.filter (fun i:Fin n=>i∈T)=T := by ext i;simp
  rw [hS,hT];rfl

theorem noiseWalsh_mean {n:ℕ} (S T:Finset (Fin n)) :
    finiteExpectation (noiseWeight n) (fun z=>walsh S (noiseLeft z)*walsh T (noiseRight z))=
      if S=T then (1/2:ℝ)^S.card else 0 := by
  have he:(fun z:NoiseInput n=>walsh S (noiseLeft z)*walsh T (noiseRight z))=
      fun z=>∏ i:Fin n,noiseCharacterFactor (decide (i∈S)) (decide (i∈T)) (z i) := funext (noiseWalsh_factor S T)
  rw [he,noiseWeight,productExpectation_factor (fun _=>noiseBitWeight) (fun i=>noiseCharacterFactor (decide (i∈S)) (decide (i∈T)))]
  simp_rw [noiseCharacterFactor_mean]
  by_cases h:S=T
  · subst T
    simp only [if_true,decide_eq_true_eq]
    rw [←Finset.prod_filter]
    have hS:Finset.univ.filter (fun i:Fin n=>i∈S)=S := by ext i;simp
    rw [hS,Finset.prod_const]
  · rw [if_neg h]
    have h':∃ i:Fin n,¬(i∈S↔i∈T) := by
      by_contra! H;exact h (Finset.ext H)
    obtain ⟨i,hi⟩:=h'
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    have hd:decide (i∈S)≠decide (i∈T) := by intro hd;apply hi;simpa using hd
    rw [if_neg hd]

theorem noise_fourier_pairing {n:ℕ} (f g:Cube n→ℝ) :
    finiteExpectation (noiseWeight n) (fun z=>f (noiseLeft z)*g (noiseRight z))=
      ∑ S:Finset (Fin n),(1/2:ℝ)^S.card*coeff f S*coeff g S := by
  conv_lhs=>arg 2;ext z;rw [←fourier_inversion f (noiseLeft z),←fourier_inversion g (noiseRight z)]
  simp_rw [Finset.sum_mul,Finset.mul_sum]
  rw [finiteExpectation_finset_sum]
  apply Finset.sum_congr rfl
  intro S hS
  rw [finiteExpectation_finset_sum]
  have he (T:Finset (Fin n)) : (fun z:NoiseInput n=>coeff f S*walsh S (noiseLeft z)*(coeff g T*walsh T (noiseRight z)))=
      fun z=>(coeff f S*coeff g T)*(walsh S (noiseLeft z)*walsh T (noiseRight z)) := by funext z;ring
  simp_rw [he,finiteExpectation_smul,noiseWalsh_mean]
  simp_rw [mul_ite,mul_zero]
  rw [Finset.sum_ite_eq]
  simp;ring

def meanTable {Ω:Type*} [Fintype Ω] {n:ℕ} (w:Ω→ℝ) (V:Ω→Cube n→ℝ) (x:Cube n) : ℝ :=
  finiteExpectation w (fun ω=>V ω x)
def centerTable {Ω:Type*} [Fintype Ω] {n:ℕ} (w:Ω→ℝ) (V:Ω→Cube n→ℝ) (ω:Ω) (x:Cube n) : ℝ :=
  V ω x-meanTable w V x

theorem covariance_centered {Ω:Type*} [Fintype Ω] {w:Ω→ℝ} (hw:probabilityWeight w) (f g:Ω→ℝ) :
    covariance w f g=finiteExpectation w (fun ω=>(f ω-finiteExpectation w f)*(g ω-finiteExpectation w g)) := by
  unfold covariance
  have he:(fun ω=>(f ω-finiteExpectation w f)*(g ω-finiteExpectation w g))=
      fun ω=>f ω*g ω-finiteExpectation w g*f ω-finiteExpectation w f*g ω+finiteExpectation w f*finiteExpectation w g := by
    funext ω;ring
  rw [he,finiteExpectation_add,finiteExpectation_sub,finiteExpectation_sub,finiteExpectation_smul,finiteExpectation_smul,finiteExpectation_const hw]
  ring

theorem finiteExpectation_swap {Ω X:Type*} [Fintype Ω] [Fintype X]
    (w:Ω→ℝ) (v:X→ℝ) (f:Ω→X→ℝ) :
    finiteExpectation w (fun ω=>finiteExpectation v (f ω))=
      finiteExpectation v (fun x=>finiteExpectation w (fun ω=>f ω x)) := by
  unfold finiteExpectation
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x hx
  apply Finset.sum_congr rfl
  intro ω hω;ring

theorem noise_covariance_identity {Ω:Type*} [Fintype Ω] {n:ℕ} {w:Ω→ℝ} (hw:probabilityWeight w) (V:Ω→Cube n→ℝ) :
    finiteExpectation (noiseWeight n)
      (fun z=>covariance w (fun ω=>V ω (noiseLeft z)) (fun ω=>V ω (noiseRight z)))=
      ∑ S:Finset (Fin n),(1/2:ℝ)^S.card*finiteExpectation w (fun ω=>coeff (centerTable w V ω) S^2) := by
  simp_rw [covariance_centered hw]
  change finiteExpectation (noiseWeight n) (fun z=>finiteExpectation w (fun ω=>centerTable w V ω (noiseLeft z)*centerTable w V ω (noiseRight z)))=_
  rw [←finiteExpectation_swap w (noiseWeight n)]
  simp_rw [noise_fourier_pairing]
  rw [finiteExpectation_finset_sum]
  apply Finset.sum_congr rfl
  intro S hS
  have he : (fun ω=>(1/2:ℝ)^S.card*coeff (centerTable w V ω) S*coeff (centerTable w V ω) S)=
      fun ω=>(1/2:ℝ)^S.card*coeff (centerTable w V ω) S^2 := by funext ω;ring
  rw [he,finiteExpectation_smul]

theorem noise_covariance_projection_bound {Ω:Type*} [Fintype Ω] {n k:ℕ} {w:Ω→ℝ} (hw:probabilityWeight w) (V:Ω→Cube n→ℝ) :
    finiteExpectation w (fun ω=>cubeMean (fun x=>project k (centerTable w V ω) x^2)) ≤ 
      (2:ℝ)^k*finiteExpectation (noiseWeight n)
      (fun z=>covariance w (fun ω=>V ω (noiseLeft z)) (fun ω=>V ω (noiseRight z))) := by
  rw [noise_covariance_identity hw]
  simp_rw [parseval,coeff_project]
  rw [finiteExpectation_finset_sum,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro S hS
  by_cases H:S.card ≤ k
  · simp only [if_pos H]
    have h2 : (1:ℝ) ≤ (2:ℝ)^k*(1/2:ℝ)^S.card := by
      rw [div_pow,one_pow,mul_one_div]
      apply (le_div_iff₀ (by positivity : 0 < (2:ℝ)^S.card)).mpr
      rw [one_mul]
      exact pow_le_pow_right₀ (by norm_num) H
    have hV:0 ≤ finiteExpectation w (fun ω=>coeff (centerTable w V ω) S^2) :=
      finiteExpectation_nonnegative hw fun _=>sq_nonneg _
    calc _=1*finiteExpectation w (fun ω=>coeff (centerTable w V ω) S^2) := by ring
      _ ≤ _ := by rw [←mul_assoc];exact mul_le_mul_of_nonneg_right h2 hV
  · simp only [if_neg H,zero_pow (by decide : (2:ℕ)≠0)]
    rw [show finiteExpectation w (fun _=>0)=0 from finiteExpectation_const hw 0]
    exact mul_nonneg (by positivity) (mul_nonneg (by positivity) (finiteExpectation_nonnegative hw fun _=>sq_nonneg _))

end R572
