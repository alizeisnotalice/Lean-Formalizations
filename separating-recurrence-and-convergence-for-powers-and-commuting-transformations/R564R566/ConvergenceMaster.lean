module
public import R564R566.ConvergencePhase
@[expose] public section
noncomputable section
open scoped BigOperators ENNReal
open Finset MeasureTheory
namespace PTZ.R564R566

abbrev MasterSample {k:ℕ} (T:ConvergenceTable k) :=
  (Fin T.r→Fin (convH T 1))×convRows T

theorem convH_le_max {k:ℕ} (T:ConvergenceTable k) (u:ℝ) : convH T u ≤ convH T 1 := by
  unfold convH stageH
  rw [parameterClip_eq (u:=1) (by norm_num) (by norm_num)]
  apply Nat.floor_mono
  apply Real.exp_le_exp.mpr
  exact mul_le_mul_of_nonneg_right (by linarith [(parameterClip_bounds u).2]) (by positivity)

def masterEmbed {k:ℕ} (T:ConvergenceTable k) (u:ℝ) :
    ((Fin T.r→Fin (convH T u))×convRows T) ↪ MasterSample T where
  toFun a := (fun j=>Fin.castLE (convH_le_max T u) (a.1 j),a.2)
  inj' a b h := by
    have h1 := congrArg (fun x:MasterSample T=>x.1) h
    have h2 := congrArg (fun x:MasterSample T=>x.2) h
    refine Prod.ext ?_ h2
    funext j
    apply Fin.ext
    exact congrArg (fun f:Fin T.r→Fin (convH T 1)=>(f j).val) h1

def masterPMF {k:ℕ} (T:ConvergenceTable k) (u:ℝ) : PMF (MasterSample T) :=
  (convJointPMF T u).map (masterEmbed T u)

def masterWeight {k:ℕ} (T:ConvergenceTable k) (u:ℝ) (a:MasterSample T) : ℝ :=
  (masterPMF T u a).toReal

def masterEffective {k:ℕ} (T:ConvergenceTable k) (a:MasterSample T) : Fin T.r→Lattice (2*T.p-2) :=
  jointEffective (convDirection T) (fun _=>convH T 1) a

def masterLabel {k:ℕ} (T:ConvergenceTable k) (a:MasterSample T) : ZMod T.p :=
  jointLabel (labelQ T.p∘convDirection T) (fun _=>convH T 1) a

theorem masterEffective_embed {k:ℕ} (T:ConvergenceTable k) (u:ℝ)
    (a:(Fin T.r→Fin (convH T u))×convRows T) :
    masterEffective T (masterEmbed T u a)=convJointEffective T u a := by
  ext j i
  rfl

theorem masterLabel_embed {k:ℕ} (T:ConvergenceTable k) (u:ℝ)
    (a:(Fin T.r→Fin (convH T u))×convRows T) :
    masterLabel T (masterEmbed T u a)=convJointLabel T u a := by
  rfl

theorem masterWeight_nonneg {k:ℕ} (T:ConvergenceTable k) (u:ℝ) (a:MasterSample T) :
    0 ≤ masterWeight T u a := ENNReal.toReal_nonneg

theorem masterWeight_sum {k:ℕ} (T:ConvergenceTable k) (u:ℝ) :
    ∑a,masterWeight T u a=1 := Cslib.Probability.PMF.sum_toReal _

theorem pmfExpectC_map_actual {X Y:Type*} [Fintype X] [Fintype Y] (p:PMF X) (g:X→Y) (F:Y→ℂ) :
    pmfExpectC (p.map g) F=pmfExpectC p (F∘g) := by
  classical
  unfold pmfExpectC
  simp only [Cslib.Probability.PMF.map_apply_toReal,Complex.ofReal_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  simp [apply_ite (fun t:ℝ=>(t:ℂ)),ite_mul]

theorem masterExpectC_actual {k:ℕ} (T:ConvergenceTable k) (u:ℝ) (F:MasterSample T→ℂ) :
    ∑a,(masterWeight T u a:ℂ)*F a=pmfExpectC (convJointPMF T u) (F∘masterEmbed T u) :=
  pmfExpectC_map_actual _ _ _

theorem masterLabel_mass {k:ℕ} (T:ConvergenceTable k) (u:ℝ) (b:ZMod T.p) :
    1/(2*(T.p:ℝ)) ≤ labelRestricted (masterPMF T u) (masterLabel T) b (fun _=>1) := by
  unfold labelRestricted
  rw [show masterPMF T u=(convJointPMF T u).map (masterEmbed T u) by rfl,pmfExpectR_map]
  have h := convTable_label_mass T u b
  unfold labelRestricted at h
  simpa [Function.comp_def,masterLabel_embed] using h

def masterConditionWeight {k:ℕ} (T:ConvergenceTable k) (u:ℝ) (b:ZMod T.p) (a:MasterSample T) : ℝ :=
  (if masterLabel T a=b then masterWeight T u a else 0)/
    labelRestricted (masterPMF T u) (masterLabel T) b (fun _=>1)

theorem masterConditionWeight_nonneg {k:ℕ} (T:ConvergenceTable k) (u:ℝ) (b:ZMod T.p) (a:MasterSample T) :
    0 ≤ masterConditionWeight T u b a := by
  have hp : 0 < (T.p:ℝ) := by exact_mod_cast T.prime.pos
  have h : 0 < labelRestricted (masterPMF T u) (masterLabel T) b (fun _=>1) :=
    (by positivity : 0 < 1/(2*(T.p:ℝ))).trans_le (masterLabel_mass T u b)
  unfold masterConditionWeight
  apply div_nonneg _ h.le
  split <;> simp [masterWeight_nonneg]

theorem masterConditionWeight_sum {k:ℕ} (T:ConvergenceTable k) (u:ℝ) (b:ZMod T.p) :
    ∑a,masterConditionWeight T u b a=1 := by
  have hp : 0 < (T.p:ℝ) := by exact_mod_cast T.prime.pos
  have h : 0 < labelRestricted (masterPMF T u) (masterLabel T) b (fun _=>1) :=
    (by positivity : 0 < 1/(2*(T.p:ℝ))).trans_le (masterLabel_mass T u b)
  unfold masterConditionWeight
  rw [←sum_div]
  have he : (∑a,if masterLabel T a=b then masterWeight T u a else 0)=
      labelRestricted (masterPMF T u) (masterLabel T) b (fun _=>1) := by
    simp [labelRestricted,pmfExpectR,masterWeight,mul_ite]
  rw [he,div_self h.ne']

theorem masterConditionWeight_label {k:ℕ} (T:ConvergenceTable k) (u:ℝ) (b:ZMod T.p) (a:MasterSample T)
    (h:masterConditionWeight T u b a≠0) : masterLabel T a=b := by
  by_contra hn
  simp [masterConditionWeight,hn] at h

theorem masterCondition_expect {k:ℕ} (T:ConvergenceTable k) (u:ℝ) (b:ZMod T.p) (F:MasterSample T→ℂ) :
    ∑a,(masterConditionWeight T u b a:ℂ)*F a=
      conditionedExpectC (convJointPMF T u) (convJointLabel T u) b (F∘masterEmbed T u) := by
  unfold masterConditionWeight conditionedExpectC
  have h : labelRestricted (masterPMF T u) (masterLabel T) b (fun _=>1)=
      labelRestricted (convJointPMF T u) (convJointLabel T u) b (fun _=>1) := by
    unfold labelRestricted
    rw [show masterPMF T u=(convJointPMF T u).map (masterEmbed T u) by rfl,pmfExpectR_map]
    simp [Function.comp_def,masterLabel_embed]
  rw [h]
  simp_rw [Complex.ofReal_div,apply_ite (fun x:ℝ=>(x:ℂ)),Complex.ofReal_zero,ite_div,zero_div,ite_mul,zero_mul]
  have he (a:MasterSample T) :
      (if masterLabel T a=b then (masterWeight T u a:ℂ)/(labelRestricted (convJointPMF T u) (convJointLabel T u) b (fun _=>1):ℂ)*F a else 0)=
      ((masterWeight T u a:ℂ)*(if masterLabel T a=b then F a else 0))/(labelRestricted (convJointPMF T u) (convJointLabel T u) b (fun _=>1):ℂ) := by
    split <;> (try simp_all) <;> ring
  simp_rw [he]
  rw [←sum_div,masterExpectC_actual]
  simp [labelRestrictedC,Function.comp_def,masterLabel_embed]

end PTZ.R564R566
