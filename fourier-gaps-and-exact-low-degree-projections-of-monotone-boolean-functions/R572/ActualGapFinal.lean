module
public import R572.ActualBalancedGapLower
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R572
open Set Finset Filter Topology
open scoped BigOperators Classical

theorem actual_theorem_gap :
    (∀ n:ℕ,2≤n→IsGreatest {d:ℕ|gapWitness n d} (gapLength n)) ∧
    (∃ c C:ℝ,0<c ∧ 0<C ∧ ∃ N:ℕ,∀ n≥N,
      c*(n:ℝ)^(1/3:ℝ)≤(gapLength n:ℝ) ∧ (gapLength n:ℝ)≤C*(n:ℝ)^(1/3:ℝ)) ∧
    (∀ ε:ℝ,0<ε → ∃ N:ℕ,∀ n≥N,
      (gapLength n:ℝ)*(n:ℝ)^(-(1/3:ℝ))≤(2:ℝ)^(-(1/3:ℝ))+ε) ∧
    (∃ c:ℝ,0<c∧∃N:ℕ,∀n≥N,∃d:ℕ,∃J:ℝ,∃f:BoolFunction n,
      c*(n:ℝ)^(1/3:ℝ)≤(d:ℝ)∧0<J∧Monotone f∧balanced f∧equalInfluence f J∧dependsAll f∧gap f d) := by
  refine ⟨fun n hn=>actual_gapLength_greatest hn,?_,actual_gapLength_sharp,actual_balanced_gap_lower⟩
  obtain ⟨c,hc,N,hLow⟩:=actual_balanced_gap_lower
  refine ⟨c,4,hc,by norm_num,max 2 N,?_⟩
  intro n hn
  have hn2:2≤n:=(le_max_left _ _).trans hn
  obtain ⟨d,J,f,hD,hJ,hM,hB,hE,hAll,hGap⟩:=hLow n ((le_max_right _ _).trans hn)
  have hW:gapWitness n d:=⟨f,hM,hAll,hGap⟩
  have hG:d≤gapLength n:=(actual_gapLength_greatest hn2).2 hW
  exact ⟨hD.trans (by exact_mod_cast hG),actual_gapLength_coarse n hn2⟩

end R572
