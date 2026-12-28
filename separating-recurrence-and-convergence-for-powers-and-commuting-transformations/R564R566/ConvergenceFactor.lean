module
public import R564R566.ConvergenceIntervalWeight
@[expose] public section
noncomputable section
open Finset MeasureTheory
open scoped BigOperators ENNReal
namespace PTZ.R564R566

def directionWeight {k:ℕ} (T:ConvergenceTable k) (e:convRows T) : ℝ := (rowPi T.w T.r e).toReal

def multiplierWeight {k:ℕ} (T:ConvergenceTable k) (u:ℝ) (t:Fin T.r→Fin (convH T 1)) : ℝ :=
  ∏ j:Fin T.r,initialWeight (convH T u) (t j)

theorem directionWeight_sum {k:ℕ} (T:ConvergenceTable k) : ∑e,directionWeight T e=1 :=
  Cslib.Probability.PMF.sum_toReal _

theorem multiplierWeight_sum {k:ℕ} (T:ConvergenceTable k) (u:ℝ) : ∑t,multiplierWeight T u t=1 :=
  pi_weight_mass _ (fun _=>initialWeight_sum (convH_pos T u) (convH_le_max T u))

theorem masterEmbed_in_range {k:ℕ} (T:ConvergenceTable k) (u:ℝ) (a:MasterSample T) :
    (∃ b,masterEmbed T u b=a) ↔ ∀j,(a.1 j).val < convH T u := by
  constructor
  · rintro ⟨b,rfl⟩ j
    exact (b.1 j).isLt
  · intro h
    let b: (Fin T.r→Fin (convH T u))×convRows T := (fun j=>⟨(a.1 j).val,h j⟩,a.2)
    exact ⟨b,Prod.ext (by funext j; apply Fin.ext;rfl) rfl⟩

theorem masterWeight_factor {k:ℕ} (T:ConvergenceTable k) (u:ℝ) (a:MasterSample T) :
    masterWeight T u a=multiplierWeight T u a.1*directionWeight T a.2 := by
  classical
  unfold masterWeight masterPMF
  rw [Cslib.Probability.PMF.map_apply_toReal]
  by_cases h:∀j,(a.1 j).val < convH T u
  · let b: (Fin T.r→Fin (convH T u))×convRows T := (fun j=>⟨(a.1 j).val,h j⟩,a.2)
    have he : masterEmbed T u b=a := Prod.ext (by funext j; apply Fin.ext;rfl) rfl
    rw [sum_eq_single b]
    · rw [if_pos he.symm]
      unfold convJointPMF
      rw [show b=(b.1,b.2) by rfl,jointMultiplier_weight]
      have hT : (multiplierTuplePMF (fun _=>convH T u) (fun _=>convH_pos T u) b.1).toReal=
          multiplierWeight T u a.1 := by
        unfold multiplierTuplePMF multiplierWeight
        rw [Cslib.Probability.PMF.pi_apply,ENNReal.toReal_prod]
        apply prod_congr rfl
        intro j hj
        rw [uniformMultiplierPMF_weight,initialWeight,if_pos (h j)]
      rw [hT]
      rfl
    · intro c hc hn
      rw [if_neg]
      intro hac
      apply hn
      exact (masterEmbed T u).injective (hac.symm.trans he.symm)
    · simp
  · push_neg at h
    obtain ⟨j,hj⟩:=h
    have hnot : ¬∃b,masterEmbed T u b=a := by
      intro hh
      exact (not_lt_of_ge hj) ((masterEmbed_in_range T u a).mp hh j)
    have hprod : multiplierWeight T u a.1=0 := by
      unfold multiplierWeight
      apply prod_eq_zero (i:=j) (mem_univ _)
      simp [initialWeight,not_lt_of_ge hj]
    rw [hprod,zero_mul]
    apply sum_eq_zero
    intro b hb
    rw [if_neg (fun he=>hnot ⟨b,he.symm⟩)]

theorem masterEffective_multiplier_literal {k:ℕ} (T:ConvergenceTable k) (a:MasterSample T) (j:Fin T.r) :
    masterEffective T a j=((a.1 j).val+1:ℕ) • convDirection T (a.2 j) := by
  change tupleMultiplier (fun _=>convH T 1) a.1 j • convDirection T (a.2 j)=_
  rw [tupleMultiplier,multiplier]
  norm_cast

end PTZ.R564R566
