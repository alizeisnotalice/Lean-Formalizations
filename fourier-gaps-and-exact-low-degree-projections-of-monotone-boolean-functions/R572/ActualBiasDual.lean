module
public import R572.ActualGapFinite
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R572
open Set Finset Filter Topology
open scoped BigOperators Classical

theorem walsh_complement {n:ℕ} (S:Finset (Fin n)) (x:Cube n) :
    walsh S (complementCube n x)=(-1:ℝ)^S.card*walsh S x := by
  unfold walsh
  rw [←Finset.prod_const,←Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i hi;rw [sigma_complement];ring

theorem coeff_complement {n:ℕ} (f:Cube n→ℝ) (S:Finset (Fin n)) :
    coeff (fun x=>f (complementCube n x)) S=(-1:ℝ)^S.card*coeff f S := by
  have h:=mean_complement (fun x=>f (complementCube n x)*walsh S x)
  simp_rw [complementCube_involution,walsh_complement] at h
  unfold coeff
  rw [←h]
  have he : (fun x=>f x*((-1:ℝ)^S.card*walsh S x)) =
      (fun x=>(-1:ℝ)^S.card*(f x*walsh S x)) := by funext x;ring
  rw [he,mean_smul]

def dualBool {n:ℕ} (f:BoolFunction n) (x:Cube n) : Bool := !(f (complementCube n x))

theorem signReal_dual {n:ℕ} (f:BoolFunction n) (x:Cube n) :
    signReal (dualBool f) x= -signReal f (complementCube n x) := by
  cases h:f (complementCube n x) <;> norm_num [signReal,boolReal,boolVal,dualBool,h]
theorem dualBool_monotone {n:ℕ} {f:BoolFunction n} (hf:Monotone f) : Monotone (dualBool f) := by
  intro x y h
  have hxy:complementCube n y  ≤  complementCube n x := by
    intro i
    have hi:=h i
    change (!(y i)) ≤ (!(x i))
    cases hx:x i <;> cases hy:y i <;> simp_all
  have hm:=hf hxy
  unfold dualBool
  cases hx:f (complementCube n x) <;> cases hy:f (complementCube n y) <;> simp_all


theorem coeff_dual {n:ℕ} (f:BoolFunction n) (S:Finset (Fin n)) :
    coeff (signReal (dualBool f)) S= -((-1:ℝ)^S.card*coeff (signReal f) S) := by
  have h : signReal (dualBool f)=fun x=>(-1:ℝ)*signReal f (complementCube n x) := by funext x;rw [signReal_dual];ring
  rw [h,coeff_linearity_smul,coeff_complement];ring

theorem influence_dual {n:ℕ} {f:BoolFunction n} (hf:Monotone f) (i:Fin n) :
    influence (dualBool f) i=influence f i := by rw [influence_coeff (dualBool_monotone hf),influence_coeff hf,coeff_dual];simp
theorem gap_dual {n d:ℕ} {f:BoolFunction n} (hg:gap f d) : gap (dualBool f) d := by
  intro S h2 hd;rw [coeff_dual,hg S h2 hd];ring
theorem dependsAll_dual {n:ℕ} {f:BoolFunction n} (hf:Monotone f) (hAll:dependsAll f) :
    dependsAll (dualBool f) := by
  rw [dependsAll_iff_pos]
  intro i;rw [influence_dual hf];exact (dependsAll_iff_pos f).mp hAll i
theorem mean_dual {n:ℕ} (f:BoolFunction n) : cubeMean (signReal (dualBool f))= -cubeMean (signReal f) := by
  rw [←coeff_empty,coeff_dual,coeff_empty];simp
theorem exists_sorted_nonnegative_bias {n d:ℕ} (hg:gapWitness n d) :
    ∃ f:BoolFunction n, Monotone f ∧ dependsAll f ∧ gap f d ∧ Antitone (influence f) ∧ 0 ≤ cubeMean (signReal f) := by
  obtain ⟨f,hf,hAll,hg⟩:=hg
  obtain ⟨e,he⟩:=exists_antitone_relabel (influence f)
  let g:BoolFunction n:=fun x=>f (relabelCube e x)
  have hgM:Monotone g := hf.comp (relabel_monotone e)
  have hgA:dependsAll g := dependsAll_relabel e hf hAll
  have hgG:gap g d := gap_relabel e hg
  have hgS:Antitone (influence g) := by
    intro i j hij
    change influence (fun x=>f (relabelCube e x)) j ≤ influence (fun x=>f (relabelCube e x)) i
    simp_rw [influence_relabel e hf];exact he hij
  by_cases hB:0 ≤ cubeMean (signReal g)
  · exact ⟨g,hgM,hgA,hgG,hgS,hB⟩
  · refine ⟨dualBool g,dualBool_monotone hgM,dependsAll_dual hgM hgA,gap_dual hgG,?_,?_⟩
    · intro i j hij;simp_rw [influence_dual hgM];exact hgS hij
    · rw [mean_dual];linarith
end R572
