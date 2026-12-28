module
public import R572.ActualCountsInfluenceDegree
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R572
open Set Finset Filter Topology
open scoped BigOperators Classical

theorem indicator_projection_bound {n k:ℕ} (G:Cube n→ℝ) (hG:∀ x,G x=0∨G x=1) :
    cubeMean (fun x=>project k G x^2)  ≤  (3:ℝ)^k*cubeMean G*Real.sqrt (cubeMean G) := by
  let a:=cubeMean G
  let P:=project k G
  let c:=cubeMean (fun x=>P x^2)
  let b:=cubeMean (fun x=>G x*P x^2)
  let E:=cubeL4Square P
  have ha : 0  ≤  a := mean_nonnegative fun x=>by rcases hG x with h|h <;> simp [h]
  have hc : 0  ≤  c := mean_sq_nonnegative _
  have hb : 0  ≤  b := mean_nonnegative fun x=>by rcases hG x with h|h <;> simp [h] <;> positivity
  have hGsq : (fun x=>G x^2)=G := funext fun x=>by rcases hG x with h|h <;> simp [h]
  have hPair : c=cubeMean (fun x=>G x*P x) := by
    unfold c P
    simpa only [pow_two] using project_pairing G (project k G) (degree_project k G)
  have h1:=cube_mean_cauchy_schwarz G (fun x=>G x*P x)
  have h1' : c ≤ Real.sqrt a*Real.sqrt b := by
    have hE1 : (fun x=>G x*(G x*P x))=fun x=>G x*P x := by funext x;rcases hG x with h|h <;> simp [h]
    have hE2 : (fun x=>(G x*P x)^2)=fun x=>G x*P x^2 := by funext x;rcases hG x with h|h <;> simp [h]
    rw [hE1,hGsq,hE2,←hPair] at h1
    exact h1
  have h2:=cube_mean_cauchy_schwarz G (fun x=>P x^2)
  have h2' : b ≤ Real.sqrt a*E := by
    rw [hGsq] at h2
    simp_rw [←pow_mul] at h2
    exact h2
  have hBB : E ≤ (3:ℝ)^k*c := actual_bonami_beckner_fourth (degree_project k G)
  have hE : 0 ≤ E := cubeL4Square_nonnegative _
  have hS1:c^2 ≤ a*b := by
    have h:=pow_le_pow_left₀ hc h1' 2
    rwa [mul_pow,Real.sq_sqrt ha,Real.sq_sqrt hb] at h
  have hS2:b^2 ≤ a*E^2 := by
    have h:=pow_le_pow_left₀ hb h2' 2
    rwa [mul_pow,Real.sq_sqrt ha] at h
  have hS3:E^2 ≤ (3:ℝ)^(2*k)*c^2 := by
    have h:=pow_le_pow_left₀ hE hBB 2
    rw [mul_pow,←pow_mul,Nat.mul_comm] at h
    exact h
  by_cases hcz:c=0
  · change c ≤ (3:ℝ)^k*a*Real.sqrt a
    rw [hcz];positivity
  · have hcp:0 < c := lt_of_le_of_ne hc (Ne.symm hcz)
    have h4:c^4 ≤ a^3*((3:ℝ)^(2*k))*c^2 := by
      have h:=pow_le_pow_left₀ (sq_nonneg c) hS1 2
      calc c^4=(c^2)^2 := by ring
        _ ≤ (a*b)^2 := h
        _=a^2*b^2 := by ring
        _ ≤ a^2*(a*E^2) := mul_le_mul_of_nonneg_left hS2 (sq_nonneg _)
        _ ≤ a^2*(a*((3:ℝ)^(2*k)*c^2)) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hS3 ha) (sq_nonneg _)
        _=_ := by ring
    have h5:c^2 ≤ a^3*(3:ℝ)^(2*k) := by
      apply le_of_mul_le_mul_right _ (show 0 < c^2 by positivity)
      convert h4 using 1 <;> ring
    change c ≤ (3:ℝ)^k*a*Real.sqrt a
    apply le_of_pow_le_pow_left₀ (n:=2) (by decide) (by positivity)
    simp_rw [mul_pow,←pow_mul,Real.sq_sqrt ha]
    rw [Nat.mul_comm k 2]
    calc c^2 ≤ a^3*(3:ℝ)^(2*k) := h5
      _=_ := by ring

def derivativeIndicator {n:ℕ} (f:BoolFunction n) (i:Fin n) : Cube n→ℝ :=
  fun x=>if f x≠f (flipCoord i x) then 1 else 0

theorem derivativeIndicator_coeff_of_mem {n:ℕ} {f:BoolFunction n} (hf:Monotone f) {i:Fin n}
    {S:Finset (Fin n)} (hi:i∈S) :
    coeff (derivativeIndicator f i) (S.erase i)=coeff (signReal f) S := by
  have h : derivativeIndicator f i=fun x=>oddAlong (signReal f) i x*sigma i x :=
    funext fun x=>(pointwise_influence_sign hf i x).symm
  rw [h,coeff_mul_sigma,oddAlong_coeff,symmDiff_singleton_eq,if_neg (Finset.notMem_erase _ _),Finset.insert_erase hi,if_pos hi]

theorem derivative_low_mass_le {n t:ℕ} {f:BoolFunction n} (hf:Monotone f) (i:Fin n) :
    (∑ S∈Finset.univ.filter (fun S:Finset (Fin n)=>i∈S ∧ S.card ≤ t),coeff (signReal f) S^2)
        ≤ cubeMean (fun x=>project (t-1) (derivativeIndicator f i) x^2) := by
  let L : Finset (Finset (Fin n)) := Finset.univ.filter (fun S=>i∈S ∧ S.card ≤ t)
  let g := derivativeIndicator f i
  rw [parseval]
  simp_rw [coeff_project]
  have hR : (∑ S:Finset (Fin n),(if S.card ≤ t-1 then coeff g S else 0)^2)=
      ∑ S∈Finset.univ.filter (fun S:Finset (Fin n)=>S.card ≤ t-1),coeff g S^2 := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro S hS;split_ifs <;> simp
  rw [hR]
  let R:Finset (Finset (Fin n)):=Finset.univ.filter (fun S=>S.card ≤ t-1)
  change (∑ S∈L,coeff (signReal f) S^2) ≤ ∑ S∈R,coeff g S^2
  have hImg : L.image (fun S=>S.erase i)⊆R := by
    intro T hT
    obtain ⟨S,hS,rfl⟩:=Finset.mem_image.mp hT
    have H:i∈S ∧ S.card ≤ t := by simpa [L] using hS
    simp [R,Finset.card_erase_of_mem H.1,Nat.sub_le_sub_right H.2]
  have hInj : Set.InjOn (fun S:Finset (Fin n)=>S.erase i) ↑L := by
    intro S hS T hT hEq
    have hSi:i∈S := (show i∈S ∧ S.card ≤ t by simpa [L] using hS).1
    have hTi:i∈T := (show i∈T ∧ T.card ≤ t by simpa [L] using hT).1
    simpa [Finset.insert_erase hSi,Finset.insert_erase hTi] using congrArg (insert i) hEq
  calc
    _=∑ S∈L,coeff g (S.erase i)^2 := by
      apply Finset.sum_congr rfl;intro S hS
      have H:i∈S ∧ S.card ≤ t := by simpa [L] using hS
      rw [derivativeIndicator_coeff_of_mem hf H.1]
    _=∑ S∈L.image (fun S=>S.erase i),coeff g S^2 := (Finset.sum_image (f:=fun S=>coeff g S^2) (fun x hx y hy h=>hInj hx hy h)).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hImg (fun _ _ _=>sq_nonneg _)

theorem low_mass_le_derivative {n t:ℕ} {f:BoolFunction n} (hf:Monotone f) :
    (∑ S∈Finset.univ.filter (fun S:Finset (Fin n)=>1 ≤ S.card ∧ S.card ≤ t),coeff (signReal f) S^2)
       ≤ ∑ i:Fin n,cubeMean (fun x=>project (t-1) (derivativeIndicator f i) x^2) := by
  calc
    _ ≤ ∑ i:Fin n,∑ S∈Finset.univ.filter (fun S:Finset (Fin n)=>i∈S ∧ S.card ≤ t),coeff (signReal f) S^2 := by
      simp_rw [Finset.sum_filter]
      rw [Finset.sum_comm]
      apply Finset.sum_le_sum
      intro S hS
      by_cases h:S.card ≤ t
      · simp only [h,and_true]
        by_cases hp:1 ≤ S.card
        · rw [if_pos hp,←Finset.sum_filter]
          have he:Finset.univ.filter (fun i:Fin n=>i∈S)=S := by ext i;simp
          rw [he,Finset.sum_const,nsmul_eq_mul]
          calc coeff (signReal f) S^2=1*coeff (signReal f) S^2 := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hp) (sq_nonneg _)
        · rw [if_neg hp]
          exact Finset.sum_nonneg fun i _=>by split_ifs <;> positivity
      · simp [h]
    _ ≤ _ := Finset.sum_le_sum fun i _=>derivative_low_mass_le hf i

theorem actual_low_mass_bound {n t:ℕ} {f:BoolFunction n} (hf:Monotone f) :
    (∑ S∈Finset.univ.filter (fun S:Finset (Fin n)=>1 ≤ S.card ∧ S.card ≤ t),coeff (signReal f) S^2)
       ≤ ∑ i:Fin n,(3:ℝ)^(t-1)*influence f i*Real.sqrt (influence f i) := by
  apply (low_mass_le_derivative hf).trans
  apply Finset.sum_le_sum
  intro i hi
  exact indicator_projection_bound (derivativeIndicator f i) (fun x=>by unfold derivativeIndicator;split_ifs <;> simp)
end R572
