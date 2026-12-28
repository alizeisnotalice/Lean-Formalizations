module
public import R572.ActualRealizationFinal
public import R572.ActualCountsInfluenceLog
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R572
open Set Finset Filter Topology
open scoped BigOperators Classical

theorem affine_walsh {n:ℕ} (b s:ℝ) :
    affine (n:=n) b s=fun x=>b+linearWalsh (fun _=>s/2) x := by
  funext x
  unfold affine linearWalsh sigma
  rw [weight_eq_sum_bits]
  have he:(∑ i:Fin n,s/2*(2*boolVal (x i)-1))=∑ i:Fin n,(s*boolVal (x i)-s/2) := by
    apply Finset.sum_congr rfl;intro i _;ring
  rw [he,Finset.sum_sub_distrib,←Finset.mul_sum,Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_fin]
  ring

theorem signReal_coeff {n:ℕ} (f:BoolFunction n) (S:Finset (Fin n)) :
    coeff (signReal f) S=2*coeff (boolReal f) S-(if S=∅ then 1 else 0) := by
  unfold signReal
  have he:(fun x=>2*boolReal f x-1)=fun x=>2*boolReal f x+(-1) := by funext x;ring
  rw [he,coeff_linearity_add,coeff_linearity_smul,coeff_const]
  split_ifs <;> ring

theorem equal_affine_projection_iff {n d:ℕ} (hn:0<n) (hd:1≤d) {f:BoolFunction n} (hf:Monotone f) (J:ℝ) :
    project d (boolReal f)=affine (1/2:ℝ) (J/n)↔balanced f∧equalInfluence f J∧totalInfluence f=J∧gap f d := by
  constructor
  · intro hP
    have hCoeff (S:Finset (Fin n)) (hS:S.card≤d) :
        coeff (boolReal f) S=coeff (affine (1/2:ℝ) (J/n)) S := by
      have h:=congrArg (fun g=>coeff g S) hP
      rwa [coeff_project,if_pos hS] at h
    have hb:balanced f := by
      unfold balanced
      rw [←coeff_empty,hCoeff ∅ (by simp),affine_walsh,coeff_affineWalsh_empty]
    have he:equalInfluence f J := by
      intro i
      rw [influence_coeff hf,signReal_coeff,hCoeff {i} (by simpa using hd),affine_walsh,coeff_affineWalsh_singleton]
      simp;ring
    refine ⟨hb,he,totalInfluence_equal hn he,?_⟩
    intro S h2 hS
    rw [signReal_coeff,hCoeff S hS,affine_walsh,coeff_affineWalsh_high _ _ h2]
    have hne:S≠∅:=by intro h;rw [h] at h2;simp at h2
    simp [hne]
  · rintro ⟨hb,he,hTotal,hGap⟩
    apply coeff_unique
    intro S
    rw [coeff_project]
    have heq:coeff (boolReal f) S=(coeff (signReal f) S+(if S=∅ then 1 else 0))/2 := by
      rw [signReal_coeff];ring
    by_cases hS:S.card≤d
    · rw [if_pos hS,heq,affine_walsh]
      by_cases hEmpty:S=∅
      · subst S
        rw [coeff_affineWalsh_empty,coeff_empty,mean_signReal_balanced hb]
        simp
      · by_cases hOne:S.card=1
        · obtain ⟨i,rfl⟩:=Finset.card_eq_one.mp hOne
          rw [coeff_affineWalsh_singleton,←influence_coeff hf,he]
          simp
        · have hTwo:2≤S.card:=by have h:=Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hEmpty);omega
          rw [hGap S hTwo hS,coeff_affineWalsh_high _ _ hTwo]
          simp [hEmpty]
    · rw [if_neg hS,affine_walsh,coeff_affineWalsh_high _ _ (by omega)]

theorem equalGapCount_eq_realization {n d:ℕ} (hn:0<n) (hd:1≤d) (J:ℝ):
    equalGapCount n d J=realizationCount (n:=n) d (affine (1/2:ℝ) (J/n)) := by
  unfold equalGapCount realizationCount
  apply Nat.card_congr
  refine
    {toFun:=fun f=>⟨f.val,f.property.1,(equal_affine_projection_iff hn hd f.property.1 J).mpr f.property.2⟩
     invFun:=fun f=>⟨f.val,f.property.1,(equal_affine_projection_iff hn hd f.property.1 J).mp f.property.2⟩
     left_inv:=fun _=>rfl
     right_inv:=fun _=>rfl}

theorem actual_realization_affine_card_lower :
    ∃ c C:ℝ,0<c∧0<C∧∃N:ℕ,∀n≥N,∀d:ℕ,2≤d→∀J:ℝ,0<J→feasible C n d J →
    integerMoments d (affine (1/2:ℝ) (J/n):Cube n→ℝ) →
      Real.exp (c*(J/n)*(2:ℝ)^n)≤(equalGapCount n d J:ℝ) := by
  obtain ⟨c,C,hc,hC,N,h⟩:=actual_theorem_realize.1
  refine ⟨c,C,hc,hC,max N 1,?_⟩
  intro n hn d hd J hJ hF hint
  have hN:N≤n:=(le_max_left _ _).trans hn
  have hn1:0<n:=by have :=(le_max_right N 1).trans hn;omega
  have hD:degreeLE d (affine (1/2:ℝ) (J/n):Cube n→ℝ):=degree_mono (by omega) (affine_degree _ _)
  have hErr:cubeL2 (fun x:Cube n=>affine (1/2:ℝ) (J/n) x-affine (1/2:ℝ) (J/n) x)≤c*(J/n)^(3/2:ℝ)*(3:ℝ)^(-(d:ℝ)) := by
    simp [cubeL2,mean_zero]
    positivity
  rw [equalGapCount_eq_realization hn1 (by omega : 1≤d)]
  exact h n hN d hd (1/2) (by norm_num) J hJ hF _ hD hErr hint

end R572
