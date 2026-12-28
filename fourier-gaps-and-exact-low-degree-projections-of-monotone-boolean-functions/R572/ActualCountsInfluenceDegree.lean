module
public import R572.ActualUpperSharp
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R572
open Set Finset Filter Topology
open scoped BigOperators Classical

theorem mean_signReal_balanced {n:ℕ} {f:BoolFunction n} (hb:balanced f) :
    cubeMean (signReal f)=0 := by
  unfold signReal
  rw [mean_sub,mean_smul,mean_const,show cubeMean (boolReal f)=1/2 from hb];norm_num

theorem totalInfluence_equal {n:ℕ} (hn:0 < n) {f:BoolFunction n} {J:ℝ} (he:equalInfluence f J) :
    totalInfluence f=J := by
  unfold totalInfluence
  have he' : ∀ i:Fin n,influence f i=J/n:=he
  simp_rw [he']
  rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_fin]
  field_simp

theorem balanced_equal_first_mass {n:ℕ} (hn:0 < n) {f:BoolFunction n} {J:ℝ} (he:equalInfluence f J) :
    (∑ i:Fin n,influence f i^2)=J^2/n := by
  have he' : ∀ i:Fin n,influence f i=J/n:=he
  simp_rw [he']
  rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_fin]
  field_simp

theorem balanced_equal_influence_sq {n d:ℕ} (hn:2 ≤ n) (hd:1 ≤ d) {J:ℝ} (hJ:0 < J)
    {f:BoolFunction n} (hf:Monotone f) (hb:balanced f) (he:equalInfluence f J) (hg:gap f d) :
    J^2 ≤ 6*(n:ℝ)/d := by
  have hAll:dependsAll f := by
    rw [dependsAll_iff_pos]
    intro i;rw [he];positivity
  have hdn:=gap_lt_dim hn hf hAll hg
  have hN:0 < (n:ℝ) := by positivity
  have hD:0 < (d:ℝ) := by positivity
  by_cases hd1:d=1
  · have hV:=highMass_eq hf hd hg
    rw [mean_signReal_balanced hb,balanced_equal_first_mass (by omega) he] at hV
    have hVn:0 ≤ highMass f d := Finset.sum_nonneg fun _ _=>sq_nonneg _
    have h1:J^2/n ≤ 1 := by linarith
    have h2 := (div_le_iff₀ hN).mp h1
    rw [hd1];push_cast;linarith
  · let m:ℕ:=d/2
    have hm:0 < m := by unfold m;omega
    have hmN:m ≤ n := by unfold m;omega
    have hmD:d ≤ 3*m := by unfold m;omega
    have hN2:n ≤ 2*(n-m+1) := by unfold m;omega
    let a:Fin n→ℝ:=fun _=>J/n
    have hA:influence f=a := funext he
    have hp:=gap_projection hf hd hg
    rw [mean_signReal_balanced hb,hA] at hp
    have hProj:project (2*m) (signReal f)=fun x=>0+linearWalsh a x :=
      project_lower_of_eq (by unfold m;omega) hp (degree_mono (by omega) (degree_affineWalsh _ _))
    have hTail:=squareTail (signReal f) (fun x=>(signReal_abs f x).le) 0 a (fun _=>div_pos hJ hN)
      (fun _ _ _=>le_rfl) hm hmN hProj
    have hcard : (Finset.univ.filter (fun i:Fin n=>m ≤ i.val+1)).card=n-m+1 := by
      have h : Finset.univ.filter (fun i:Fin n=>m ≤ i.val+1)=Finset.univ \ (Finset.univ.filter (fun i:Fin n=>i.val < m-1)) := by
        ext i;simp <;> omega
      rw [h,Finset.card_sdiff_of_subset (Finset.subset_univ _),prefix_fin_card (by omega)]
      simp;omega
    simp only [a,Finset.sum_const,nsmul_eq_mul,hcard,abs_zero,sub_zero,one_pow] at hTail
    have hmR:0 < (m:ℝ) := by positivity
    have hT1 := (le_div_iff₀ hmR).mp hTail
    have hT2 : ((n:ℝ)^2)⁻¹*J^2*((m:ℝ)*((n-m+1:ℕ):ℝ)) ≤ 1 := by
      have hh : ((n-m+1:ℕ):ℝ)*(J/n)^2*m=
          ((n:ℝ)^2)⁻¹*J^2*((m:ℝ)*((n-m+1:ℕ):ℝ)) := by field_simp <;> ring
      rwa [←hh]
    have hT3 : J^2*((m:ℝ)*((n-m+1:ℕ):ℝ)) ≤ (n:ℝ)^2 := by
      have h := mul_le_mul_of_nonneg_right hT2 (sq_nonneg (n:ℝ))
      have hEQ : ((n:ℝ)^2)⁻¹*J^2*((m:ℝ)*((n-m+1:ℕ):ℝ))*(n:ℝ)^2 =
          J^2*((m:ℝ)*((n-m+1:ℕ):ℝ)) := by field_simp
      rwa [hEQ,one_mul] at h
    have hProd : ((d:ℝ)*(n:ℝ)) ≤ 6*((m:ℝ)*((n-m+1:ℕ):ℝ)) := by
      calc _ ≤ (3*(m:ℝ))*(2*((n-m+1:ℕ):ℝ)) := mul_le_mul (by exact_mod_cast hmD) (by exact_mod_cast hN2) hN.le (by positivity)
        _=_ := by ring
    have hMul:=mul_le_mul_of_nonneg_left hProd (sq_nonneg J)
    have hResult : ((J^2*(d:ℝ))*(n:ℝ)) ≤ (6*(n:ℝ))*(n:ℝ) := by nlinarith only [hMul,hT3]
    exact (le_div_iff₀ hD).mpr (le_of_mul_le_mul_right hResult hN)

theorem balanced_equal_influence_upper {n d:ℕ} (hn:2 ≤ n) (hd:1 ≤ d) {J:ℝ} (hJ:0 < J)
    {f:BoolFunction n} (hf:Monotone f) (hb:balanced f) (he:equalInfluence f J) (hg:gap f d) :
    J ≤ 3*Real.sqrt ((n:ℝ)/d) := by
  have h:=balanced_equal_influence_sq hn hd hJ hf hb he hg
  apply le_of_pow_le_pow_left₀ (n:=2) (by decide) (by positivity)
  rw [mul_pow,Real.sq_sqrt (by positivity : 0 ≤ (n:ℝ)/d)]
  calc J^2 ≤ 6*(n:ℝ)/d := h
    _ = 6*((n:ℝ)/d) := by ring
    _ ≤ _ := by nlinarith only [show 0 ≤ (n:ℝ)/d by positivity]

theorem balanced_equal_influence_degree_lower {n d:ℕ} (hn:2 ≤ n) (hd:1 ≤ d) {J:ℝ} (hJ:0 < J)
    {f:BoolFunction n} (hf:Monotone f) (hb:balanced f) (he:equalInfluence f J) (hg:gap f d) :
    (d:ℝ)/12 ≤ J := by
  have htotal:=totalInfluence_equal (by omega : 0 < n) he
  have hJ1:=totalInfluence_ge_one f hb
  rw [htotal] at hJ1
  by_cases hsmall:d ≤ 12
  · have hD:(d:ℝ) ≤ 12 := by exact_mod_cast hsmall
    linarith
  · have hs:=balanced_equal_influence_sq hn hd hJ hf hb he hg
    have hN:0 < (n:ℝ) := by positivity
    have hD:0 < (d:ℝ) := by positivity
    have hD12:12 < (d:ℝ) := by exact_mod_cast (show 12 < d by omega)
    have hs':J^2/n ≤ 6/(d:ℝ) := by
      apply (div_le_iff₀ hN).mpr
      convert hs using 1;ring
    have hhalf:6/(d:ℝ) ≤ 1/2 := (div_le_iff₀ hD).mpr (by linarith)
    have hV:=highMass_eq hf hd hg
    rw [mean_signReal_balanced hb,balanced_equal_first_mass (by omega) he] at hV
    have hVhalf:1/2 ≤ highMass f d := by linarith [hs'.trans hhalf]
    have hJ':((d+1:ℕ):ℝ)*highMass f d ≤ J := by simpa [htotal] using highMass_influence (d:=d) f
    have hh := mul_le_mul_of_nonneg_left hVhalf (show 0 ≤ ((d+1:ℕ):ℝ) by positivity)
    push_cast at hh hJ'
    linarith

end R572
