module
public import R564R566.ConvergenceMaster
@[expose] public section
noncomputable section
open Finset MeasureTheory
open scoped BigOperators ENNReal
namespace PTZ.R564R566

def masterPMFAt {k:ℕ} (T:ConvergenceTable k) (H:ℕ) (hH:0 < H) (hMax:H ≤ convH T 1) : PMF (MasterSample T) :=
  (jointMultiplierPMF (fun _ : Fin T.r=>H) (fun _=>hH) T.w).map
    (fun a=>((fun j=>Fin.castLE hMax (a.1 j)),a.2))

def masterWeightAt {k:ℕ} (T:ConvergenceTable k) (a:MasterSample T) (H:ℕ) : ℝ :=
  if h : 0 < H ∧ H ≤ convH T 1 then (masterPMFAt T H h.1 h.2 a).toReal else 0

theorem masterWeightAt_eq {k:ℕ} (T:ConvergenceTable k) (a:MasterSample T) (u:ℝ) :
    masterWeightAt T a (convH T u)=masterWeight T u a := by
  unfold masterWeightAt
  rw [dif_pos ⟨convH_pos T u,convH_le_max T u⟩]
  rfl

theorem masterWeight_measurable {k:ℕ} (T:ConvergenceTable k) (a:MasterSample T) :
    Measurable (fun u:ℝ=>masterWeight T u a) := by
  have h : (fun u:ℝ=>masterWeight T u a)=masterWeightAt T a∘convH T := by
    funext u
    exact (masterWeightAt_eq T a u).symm
  rw [h]
  exact (measurable_of_countable _).comp (stageH_measurable T.D)

theorem masterMass_measurable {k:ℕ} (T:ConvergenceTable k) (b:ZMod T.p) :
    Measurable (fun u:ℝ=>labelRestricted (masterPMF T u) (masterLabel T) b (fun _=>1)) := by
  unfold labelRestricted pmfExpectR
  exact Finset.measurable_sum _ (fun a ha=>(masterWeight_measurable T a).mul_const _)

theorem masterConditionWeight_measurable {k:ℕ} (T:ConvergenceTable k) (b:ZMod T.p) (a:MasterSample T) :
    Measurable (fun u:ℝ=>masterConditionWeight T u b a) := by
  by_cases h:masterLabel T a=b
  · simp only [masterConditionWeight,if_pos h]
    exact (masterWeight_measurable T a).div (masterMass_measurable T b)
  · simp [masterConditionWeight,h]

theorem masterConditionWeight_le_one {k:ℕ} (T:ConvergenceTable k) (u:ℝ) (b:ZMod T.p) (a:MasterSample T) :
    masterConditionWeight T u b a ≤ 1 :=
  (single_le_sum (fun x hx=>masterConditionWeight_nonneg T u b x) (mem_univ a)).trans_eq
    (masterConditionWeight_sum T u b)

theorem masterWeight_le_one {k:ℕ} (T:ConvergenceTable k) (u:ℝ) (a:MasterSample T) :
    masterWeight T u a ≤ 1 :=
  (single_le_sum (fun x hx=>masterWeight_nonneg T u x) (mem_univ a)).trans_eq (masterWeight_sum T u)

end PTZ.R564R566
