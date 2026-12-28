module
public import R572.ActualRandomMoments
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R572
open Set Finset Filter Topology
open scoped BigOperators Classical

theorem choose_ratio_power {a b k:ℕ} (hab:a ≤ b) (hkb:k ≤ b) (hb:0 < b) :
    (a.choose k:ℝ) ≤ (b.choose k:ℝ)*((a:ℝ)/b)^k := by
  induction k with
  | zero=>simp
  | succ k ih=>
    by_cases hka:k+1 ≤ a
    · have hI:=ih (by omega)
      have hB:0 < (b:ℝ) := by positivity
      have h1 := Nat.choose_succ_right_eq a k
      have h2 := Nat.choose_succ_right_eq b k
      have haEq : (a.choose (k+1):ℝ)*((k:ℝ)+1)=(a.choose k:ℝ)*((a:ℝ)-k) := by
        have H : (a.choose (k+1):ℝ)*((k:ℝ)+1)=(a.choose k:ℝ)*((a-k:ℕ):ℝ) := by exact_mod_cast h1
        rwa [Nat.cast_sub (by omega : k ≤ a)] at H
      have hbEq : (b.choose (k+1):ℝ)*((k:ℝ)+1)=(b.choose k:ℝ)*((b:ℝ)-k) := by
        have H : (b.choose (k+1):ℝ)*((k:ℝ)+1)=(b.choose k:ℝ)*((b-k:ℕ):ℝ) := by exact_mod_cast h2
        rwa [Nat.cast_sub (by omega : k ≤ b)] at H
      have hAB:(a:ℝ)-k ≤ ((b:ℝ)-k)*((a:ℝ)/b) := by
        have h1:(a:ℝ) ≤ b := by exact_mod_cast hab
        have h2:0 ≤ (k:ℝ) := by positivity
        rw [←mul_div_assoc]
        apply (le_div_iff₀ hB).mpr
        nlinarith [mul_nonneg (sub_nonneg.mpr h1) h2]
      have hAk:0 ≤ (a:ℝ)-k := sub_nonneg.mpr (by exact_mod_cast (show k ≤ a by omega))
      have hKp:0 < (k:ℝ)+1 := by positivity
      apply le_of_mul_le_mul_right _ hKp
      rw [haEq,pow_succ]
      calc _ ≤ ((b.choose k:ℝ)*((a:ℝ)/b)^k)*((a:ℝ)-k) := mul_le_mul_of_nonneg_right hI hAk
        _ ≤ ((b.choose k:ℝ)*((a:ℝ)/b)^k)*(((b:ℝ)-k)*((a:ℝ)/b)) := by
          exact mul_le_mul_of_nonneg_left hAB (by positivity)
        _=((b.choose k:ℝ)*((b:ℝ)-k))*(((a:ℝ)/b)^k*((a:ℝ)/b)) := by ring
        _=_ := by rw [←hbEq];ring
    · rw [Nat.choose_eq_zero_of_lt (by omega),Nat.cast_zero]
      positivity

def overlapCount {n:ℕ} (z:NoiseInput n) : ℕ := (positiveSet (noiseLeft z)∩positiveSet (noiseRight z)).card

theorem overlapCount_sum {n:ℕ} (z:NoiseInput n) :
    (overlapCount z:ℝ)=∑ i:Fin n,if (z i).1=true ∧ (z i).2=true then (1:ℝ) else 0 := by
  rw [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
  have he : Finset.univ.filter (fun (i:Fin n)=>(z i).1=true ∧ (z i).2=true)=positiveSet (noiseLeft z)∩positiveSet (noiseRight z) := by
    ext i;simp [positiveSet,noiseLeft,noiseRight]
  rw [he];rfl

theorem overlap_mgf (n:ℕ) (t:ℝ) :
    finiteExpectation (noiseWeight n) (fun z=>Real.exp (t*(overlapCount z:ℝ)))=
      ((5/8:ℝ)+(3/8:ℝ)*Real.exp t)^n := by
  have he:(fun z:NoiseInput n=>Real.exp (t*(overlapCount z:ℝ)))=
      fun z=>∏ i:Fin n,Real.exp (t*(if (z i).1=true ∧ (z i).2=true then (1:ℝ) else 0)) := by
    funext z;rw [overlapCount_sum,Finset.mul_sum,Real.exp_sum]
  rw [he,noiseWeight,productExpectation_factor (fun _=>noiseBitWeight)
    (fun _ z=>Real.exp (t*(if z.1=true ∧ z.2=true then 1 else 0)))]
  have H : finiteExpectation noiseBitWeight (fun z=>Real.exp (t*(if z.1=true ∧ z.2=true then 1 else 0)))=
      (5/8:ℝ)+(3/8:ℝ)*Real.exp t := by
    unfold finiteExpectation
    rw [Fintype.sum_prod_type,Fintype.sum_bool]
    norm_num [Fintype.sum_bool,noiseBitWeight]
    ring
  simp_rw [H,Finset.prod_const,Finset.card_univ,Fintype.card_fin]

theorem overlap_rare (n:ℕ) :
    finiteExpectation (noiseWeight n) (fun z=>if (7/16:ℝ)*(n:ℝ ) < (overlapCount z:ℝ) then (1:ℝ) else 0) ≤ 
      Real.exp (-(5/2048:ℝ)*n) := by
  let t:ℝ:=1/16
  have hw:=noiseWeight_probability n
  have h1 : finiteExpectation (noiseWeight n) (fun z=>if (7/16:ℝ)*(n:ℝ ) < (overlapCount z:ℝ) then (1:ℝ) else 0) ≤ 
      finiteExpectation (noiseWeight n) (fun z=>Real.exp (-t*(7/16*n))*Real.exp (t*(overlapCount z:ℝ))) := by
    apply finiteExpectation_mono hw
    intro z
    split_ifs with h
    · rw [←Real.exp_add,←Real.exp_zero]
      exact Real.exp_le_exp.mpr (by unfold t;linarith)
    · positivity
  rw [finiteExpectation_smul,overlap_mgf] at h1
  have htExp : Real.exp t ≤ 1+t+t^2 := by
    have h:=Real.abs_exp_sub_one_sub_id_le (x:=t) (by unfold t;norm_num)
    linarith [le_abs_self (Real.exp t-1-t)]
  have hM : (5/8:ℝ)+(3/8:ℝ)*Real.exp t ≤ Real.exp (51/2048) := by
    have hh:=Real.add_one_le_exp (51/2048:ℝ)
    unfold t at htExp
    linarith
  have hMpow := pow_le_pow_left₀ (show 0 ≤ (5/8:ℝ)+3/8*Real.exp t by positivity) hM n
  calc
    _ ≤ _ := h1
    _ ≤ Real.exp (-t*(7/16*n))*(Real.exp (51/2048))^n := mul_le_mul_of_nonneg_left hMpow (by positivity)
    _=_ := by rw [←Real.exp_natCast_mul,←Real.exp_add];congr 1;unfold t;ring

theorem random_cov_noise_bound {n d K:ℕ} {s b:ℝ} {g:Cube n→ℝ} (hg:LegalBand d b s g)
    (hs:0 < s) (hs1:s ≤ 1) (hW:centralWidth s ≤ (n:ℝ)/100)
    (D:ThresholdData s K g) (mode:Bool) :
    finiteExpectation (noiseWeight n)
      (fun z=>covariance (labelWeight D.threshold) (fun ω=>randomOutput D mode ω (noiseLeft z))
        (fun ω=>randomOutput D mode ω (noiseRight z))) ≤ 
      28*(25/28:ℝ)^K+Real.exp (-(5/2048:ℝ)*n) := by
  have hw:=noiseWeight_probability n
  let Q:ℝ:=28*(25/28:ℝ)^K
  have hQ:0 ≤ Q := by positivity
  have H : ∀ z:NoiseInput n,
    covariance (labelWeight D.threshold) (fun ω=>randomOutput D mode ω (noiseLeft z))
        (fun ω=>randomOutput D mode ω (noiseRight z)) ≤ 
      Q+(if (7/16:ℝ)*(n:ℝ ) < (overlapCount z:ℝ) then 1 else 0) := by
    intro z
    have hC:=randomOutput_covariance hg hs hs1 D mode (noiseLeft z) (noiseRight z)
    by_cases hxy:noiseLeft z∈centralBand n s ∧ noiseRight z∈centralBand n s
    · rw [if_pos hxy] at hC
      by_cases hBad:(7/16:ℝ)*(n:ℝ ) < (overlapCount z:ℝ)
      · rw [if_pos hBad]
        exact ((le_abs_self _).trans (hC.trans (min_le_left _ _))).trans (by linarith)
      · rw [if_neg hBad,add_zero]
        let a:=overlapCount z
        let r:=weight (noiseRight z)
        have hra:K ≤ r := by
          have hM:=D.mass_pos _ ((weight_in_thresholdBand D _).mpr hxy.2)
          by_contra! H
          change 0 < (r.choose K:ℝ) at hM
          rw [Nat.choose_eq_zero_of_lt H,Nat.cast_zero] at hM
          exact (lt_irrefl 0) hM
        have hR:0 < r := by have H:=((weight_in_thresholdBand D _).mpr hxy.2).1;have :=D.l_pos;omega
        have har:a ≤ r := Finset.card_le_card Finset.inter_subset_right
        have hSmall:(a:ℝ) ≤ (7/16:ℝ)*n := le_of_not_gt hBad
        have hy:=hxy.2
        change |(r:ℝ)-(n:ℝ)/2| ≤ centralWidth s at hy
        have hRbig:(49/100:ℝ)*n ≤ r := by linarith [(abs_le.mp hy).1]
        have hRatio:(a:ℝ)/r ≤ 25/28 := by
          apply (div_le_iff₀ (by exact_mod_cast hR : 0 < (r:ℝ))).mpr
          linarith
        have hchoose:=choose_ratio_power har hra hR
        have hMr:0 < (r.choose K:ℝ) := by exact_mod_cast Nat.choose_pos hra
        have hCR : (a.choose K:ℝ)/(r.choose K:ℝ) ≤ (25/28:ℝ)^K := by
          have HH: (a.choose K:ℝ) ≤ (r.choose K:ℝ)*(25/28:ℝ)^K :=
            hchoose.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hRatio K) hMr.le)
          exact (div_le_iff₀ hMr).mpr (by simpa [mul_comm] using HH)
        have H := (le_abs_self _).trans (hC.trans (min_le_right _ _))
        change _ ≤ Q
        apply H.trans
        unfold Q labelMass
        change 28*(a.choose K:ℝ)/(r.choose K:ℝ) ≤ _
        rw [mul_div_assoc]
        exact mul_le_mul_of_nonneg_left hCR (by norm_num)
    · rw [if_neg hxy] at hC
      exact (le_abs_self _).trans (hC.trans (by split_ifs <;> linarith))
  have hM:=finiteExpectation_mono hw H
  rw [finiteExpectation_add,finiteExpectation_const hw] at hM
  exact hM.trans (add_le_add le_rfl (overlap_rare n))

end R572
