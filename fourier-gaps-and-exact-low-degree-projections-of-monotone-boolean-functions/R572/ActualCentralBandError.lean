module
public import R572.ActualSymmetricPointwise
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R572
open Set Finset Filter Topology
open scoped BigOperators Classical

def centralWidth (s:ℝ) : ℝ := 1/(16*s)
def centralBand (n:ℕ) (s:ℝ) : Set (Cube n) := {x| |centeredWeight x|  ≤  centralWidth s}
def centralT (n:ℕ) (s:ℝ) : ℝ := 1/((n:ℝ)*s^2)
def clippedAffine {n:ℕ} (b s:ℝ) (x:Cube n) : ℝ :=
  if centeredWeight x < -centralWidth s then 0
  else if centralWidth s < centeredWeight x then 1
  else affine b s x
def clippedError {n:ℕ} (b s:ℝ) (x:Cube n) : ℝ:=affine b s x-clippedAffine b s x

theorem centralWidth_pos {s:ℝ} (hs:0 < s) : 0 < centralWidth s := by unfold centralWidth;positivity
theorem centralT_pos {n:ℕ} (hn:0 < n) {s:ℝ} (hs:0 < s) : 0 < centralT n s := by unfold centralT;positivity

theorem affine_eq_centered {n:ℕ} (b s:ℝ) (x:Cube n) : affine b s x=b+s*centeredWeight x := rfl
theorem affine_degree {n:ℕ} (b s:ℝ) : degreeLE 1 (affine (n:=n) b s) :=
  degree_add (degree_const b) (degree_smul s centeredWeight_degree)

theorem clipped_eq_affine {n:ℕ} {s b:ℝ} {x:Cube n} (hx:x∈centralBand n s) :
    clippedAffine b s x=affine b s x := by
  change |centeredWeight x| ≤ centralWidth s at hx
  have h:=abs_le.mp hx
  unfold clippedAffine
  rw [if_neg (not_lt_of_ge h.1),if_neg (not_lt_of_ge h.2)]

theorem centralBand_tail {n:ℕ} (hn:0 < n) {s:ℝ} (hs:0 < s) :
    bandProbability (centralBand n s)ᶜ  ≤  2*Real.exp (-(centralT n s)/128) := by
  have h:=actual_Hoeffding hn (centralWidth s) (centralWidth_pos hs).le
  have he : -(2:ℝ)*(centralWidth s)^2/n=-(centralT n s)/128 := by
    unfold centralWidth centralT;field_simp <;> ring
  rw [he] at h
  change cubeMean (mask (centralBand n s)ᶜ (fun _=>1)) ≤ _
  have hh : mask (centralBand n s)ᶜ (fun _=>1)=fun x=>if centralWidth s < |centeredWeight x| then (1:ℝ) else 0 := by
    funext x;simp [mask,centralBand,Set.mem_compl_iff,not_le]
  rwa [hh]

theorem centralBand_sqrt_tail {n:ℕ} (hn:0 < n) {s:ℝ} (hs:0 < s) :
    Real.sqrt (bandProbability (centralBand n s)ᶜ)  ≤  2*Real.exp (-(centralT n s)/256) := by
  apply le_of_pow_le_pow_left₀ (n:=2) (by decide) (by positivity)
  rw [Real.sq_sqrt (bandProbability_nonnegative _),mul_pow,←Real.exp_natCast_mul]
  have h:=centralBand_tail hn hs
  have he:(2:ℝ)*(-(centralT n s)/256)=-(centralT n s)/128 := by ring
  rw [Nat.cast_ofNat,he]
  nlinarith [Real.exp_nonneg (-(centralT n s)/128)]

theorem centralBand_small {n d:ℕ} (hn:0 < n) (hd:1 ≤ d) {s:ℝ} (hs:0 < s)
    (hT:4096*(d:ℝ) ≤ centralT n s) :
    Real.sqrt (bandProbability (centralBand n s)ᶜ)*(3:ℝ)^d ≤ 1/2 := by
  have hD:1 ≤ (d:ℝ) := by exact_mod_cast hd
  have h3 : (3:ℝ)^d ≤ Real.exp (2*(d:ℝ)) := by
    rw [mul_comm (2:ℝ),Real.exp_natCast_mul]
    exact pow_le_pow_left₀ (by norm_num) (by
      have h:=Real.add_one_le_exp (2:ℝ);linarith) _
  have hExp : -(centralT n s)/256+2*(d:ℝ) ≤  -2 := by linarith
  calc
    _ ≤  (2*Real.exp (-(centralT n s)/256))*Real.exp (2*(d:ℝ)) :=
      mul_le_mul (centralBand_sqrt_tail hn hs) h3 (by positivity) (by positivity)
    _=2*Real.exp (-(centralT n s)/256+2*(d:ℝ)) := by rw [Real.exp_add];ring
    _ ≤ 2*Real.exp (-2) := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hExp) (by norm_num)
    _ ≤ _ := by
      rw [Real.exp_neg]
      have he:4 ≤ Real.exp (2:ℝ) := by
        have h:=Real.add_one_le_exp (1:ℝ)
        have h':(Real.exp 1)^2=Real.exp 2 := by rw [←Real.exp_natCast_mul];norm_num
        have hsq:=pow_le_pow_left₀ (by norm_num : 0 ≤ (2:ℝ)) (by linarith : (2:ℝ) ≤ Real.exp 1) 2
        linarith
      rw [←div_eq_mul_inv]
      exact (div_le_iff₀ (Real.exp_pos _)).mpr (by linarith)

theorem centralAffine_range {n:ℕ} {s b:ℝ} (hs:0 < s) (hb:b∈Icc (1/3:ℝ) (2/3))
    {x:Cube n} (hx:x∈centralBand n s) : affine b s x∈Icc (13/48:ℝ) (35/48) := by
  change |centeredWeight x| ≤ centralWidth s at hx
  have h:=abs_le.mp hx
  have h1:=mul_le_mul_of_nonneg_left h.1 hs.le
  have h2:=mul_le_mul_of_nonneg_left h.2 hs.le
  have he:s*centralWidth s=1/16 := by unfold centralWidth;field_simp
  rw [mul_neg,he] at h1
  rw [he] at h2
  change 13/48 ≤ b+s*centeredWeight x ∧ b+s*centeredWeight x ≤ 35/48
  constructor <;> linarith [hb.1,hb.2]

theorem clipped_range {n:ℕ} {s b:ℝ} (hs:0 < s) (hb:b∈Icc (1/3:ℝ) (2/3)) (x:Cube n) :
    clippedAffine b s x∈Icc (0:ℝ) 1 := by
  unfold clippedAffine
  split_ifs with h1 h2
  · norm_num
  · norm_num
  · have hx:x∈centralBand n s := abs_le.mpr ⟨le_of_not_gt h1,le_of_not_gt h2⟩
    have H:=centralAffine_range hs hb hx
    exact ⟨by linarith [H.1],by linarith [H.2]⟩

theorem fourth_add_bound (a b:ℝ) : (a+b)^4 ≤ 8*(a^4+b^4) := by
  have h1 : (a+b)^2 ≤ 2*(a^2+b^2) := by nlinarith [sq_nonneg (a-b)]
  have h2 : ((a+b)^2)^2 ≤ (2*(a^2+b^2))^2 := pow_le_pow_left₀ (sq_nonneg _) h1 2
  nlinarith [sq_nonneg (a^2-b^2)]

theorem clippedError_fourth_bound {n:ℕ} (hn:0 < n) {s b:ℝ} (hs:0 < s)
    (hb:b∈Icc (1/3:ℝ) (2/3)) (hT:1 ≤ centralT n s) :
    cubeMean (fun x=>clippedError (n:=n) b s x^4) ≤ 144 := by
  have hN:0 < (n:ℝ) := by positivity
  have hscale : (n:ℝ)*s^2 ≤ 1 := by
    have h:0 < (n:ℝ)*s^2 := by positivity
    unfold centralT at hT
    simpa using (le_div_iff₀ h).mp hT
  have hp : ∀ x:Cube n,clippedError b s x^4 ≤ 8*(16+s^4*centeredWeight x^4) := by
    intro x
    have hr:=clipped_range hs hb x
    have ha : |b| ≤ 1 := abs_le.mpr ⟨by linarith [hb.1],by linarith [hb.2]⟩
    have hg : |clippedAffine b s x| ≤ 1 := abs_le.mpr ⟨by linarith [hr.1],hr.2⟩
    have h : |clippedError b s x| ≤ 2+s*|centeredWeight x| := by
      unfold clippedError
      rw [affine_eq_centered]
      calc _ ≤ |b+s*centeredWeight x|+|clippedAffine b s x| := abs_sub _ _
        _ ≤ (|b|+|s*centeredWeight x|)+|clippedAffine b s x| := add_le_add (abs_add_le _ _) le_rfl
        _ ≤ _ := by rw [abs_mul,abs_of_pos hs];linarith
    have h4:=pow_le_pow_left₀ (abs_nonneg _) h 4
    have he : |clippedError b s x|^4=clippedError b s x^4 := by
      rw [show (4:ℕ)=2*2 by decide,pow_mul,pow_mul,sq_abs]
    rw [he] at h4
    exact h4.trans (by calc
      _ ≤ 8*((2:ℝ)^4+(s*|centeredWeight x|)^4) := fourth_add_bound _ _
      _=_ := by rw [mul_pow,show (4:ℕ)=2*2 by decide,pow_mul (abs _),sq_abs];norm_num <;> ring <;> simp)
  have hMean := mean_mono hp
  rw [mean_smul,mean_add,mean_const,mean_smul] at hMean
  have h4:=centeredWeight_fourth_le n
  have hSQ:=pow_le_pow_left₀ (cubeL4Square_nonnegative (centeredWeight (n:=n))) h4 2
  rw [cubeL4Square_sq] at hSQ
  have hS := pow_le_pow_left₀ (show 0 ≤ (n:ℝ)*s^2 by positivity) hscale 2
  have hScale2:s^4*(n:ℝ)^2 ≤ 1 := by convert hS using 1 <;> ring
  have hM:=mul_le_mul_of_nonneg_left hSQ (show 0 ≤ s^4 by positivity)
  nlinarith only [hMean,hM,hScale2]

theorem clippedError_norm {n:ℕ} (hn:0 < n) {s b:ℝ} (hs:0 < s)
    (hb:b∈Icc (1/3:ℝ) (2/3)) (hT:1 ≤ centralT n s) :
    cubeL2 (clippedError (n:=n) b s) ≤ 5*Real.exp (-(centralT n s)/512) := by
  let F:=clippedError (n:=n) b s
  let B:=centralBand n s
  have hF : ∀ x∈B,F x=0 := fun x hx=>by unfold F clippedError;rw [clipped_eq_affine hx,sub_self]
  have hp:(fun x=>mask Bᶜ (fun _=>1) x*F x^2)=fun x=>F x^2 := by
    funext x;by_cases hx:x∈B <;> simp [mask,hx,hF]
  have hp' : (fun x=>(mask Bᶜ (fun _=>1) x)^2)=mask Bᶜ (fun _=>1) := by
    funext x;by_cases hx:x∈B <;> simp [mask,hx]
  have hCS:=cube_mean_cauchy_schwarz (mask Bᶜ (fun _=>1)) (fun x=>F x^2)
  rw [hp,hp'] at hCS
  simp_rw [←pow_mul] at hCS
  have h4: Real.sqrt (cubeMean (fun x=>F x^4)) ≤ 12 := by
    calc _ ≤ Real.sqrt 144:=Real.sqrt_le_sqrt (clippedError_fourth_bound hn hs hb hT)
      _=_ := by norm_num
  have hTail:=centralBand_sqrt_tail hn hs
  have hA : cubeMean (fun x=>F x^2) ≤ 24*Real.exp (-(centralT n s)/256) := by
    calc _ ≤ _ := hCS
      _ ≤ (2*Real.exp (-(centralT n s)/256))*12 := mul_le_mul hTail h4 (by positivity) (by positivity)
      _=_ := by ring
  change Real.sqrt (cubeMean (fun x=>F x^2)) ≤ _
  apply le_of_pow_le_pow_left₀ (n:=2) (by decide) (by positivity)
  rw [Real.sq_sqrt (mean_sq_nonnegative _),mul_pow,←Real.exp_natCast_mul]
  have he:(2:ℝ)*(-(centralT n s)/512)=-(centralT n s)/256 := by ring
  rw [Nat.cast_ofNat,he]
  nlinarith [Real.exp_nonneg (-(centralT n s)/256)]
end R572
