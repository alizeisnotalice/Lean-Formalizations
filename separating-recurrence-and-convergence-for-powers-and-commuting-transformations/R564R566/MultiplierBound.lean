module
public import R564R566.MultiplierJoint
@[expose] public section
noncomputable section
open scoped BigOperators ENNReal
open Finset MeasureTheory Set
namespace PTZ.R564R566

variable {p:ℕ} [Fact p.Prime] {E X α Ω:Type*} [Fintype E] [AddCommGroup X]
    [Fintype α] [DecidableEq α] [Nonempty α] [MeasurableSpace Ω] {μ:Measure Ω} [IsProbabilityMeasure μ]

def jointLabel {r:ℕ} (lab:E→ZMod p) (H:Fin r→ℕ) (x:(∀j,Fin (H j))×(Fin r→E)) : ZMod p :=
  multiLabel lab (tupleMultiplier H x.1) x.2

def jointEffective {r:ℕ} (step:E→X) (H:Fin r→ℕ) (x:(∀j,Fin (H j))×(Fin r→E)) : Fin r→X :=
  multiScale (tupleMultiplier H x.1) (tableStepVec step x.2)

theorem jointLabel_effective {r:ℕ} (q:X→ZMod p) (step:E→X) (hHom:∀e (t:ℤ),q (t • step e)=(t:ZMod p)*q (step e))
    (H:Fin r→ℕ) (x:(∀j,Fin (H j))×(Fin r→E)) :
    jointLabel (q∘step) H x=∑j,q (jointEffective step H x j) := by
  unfold jointLabel multiLabel jointEffective
  apply sum_congr rfl; intro j hj
  exact (hHom _ _).symm

def jointTime {r:ℕ} (step:E→X) (H:Fin r→ℕ) (φ:(Fin r→X)→+ℤ) (c:ℤ) (x:(∀j,Fin (H j))×(Fin r→E)) : ℤ :=
  c+φ (jointEffective step H x)

def fixedTableTensorDecay (a:α→ℤ) (base step:E→X) (w:PMF E) (lab:E→ZMod p) (ρ:ℝ) : Prop :=
  ∀ (r:ℕ) (c:Fin r→ZMod p) (F:∀i:α,(Fin r→finiteColumnAlphabet a base step i)→ℂ),
    (∀i v,‖F i v‖≤1) → ‖tableTensor w (finiteTableRow a base step) lab c F‖≤ρ^(univ.filter fun j=>c j≠0).card

theorem multiplied_mass_bias {r:ℕ} (a:α→ℤ) (base step:E→X) (w:PMF E) (lab:E→ZMod p)
    (t:Fin r→ℤ) (lam:ZMod p) :
    labelBiasC (rowPi w r) (multiLabel lab t) (fun _=>1) lam =
      tableTensor w (finiteTableRow a base step) lab (fun j=>lam*(t j:ZMod p)) (fun _ _=>1) := by
  unfold labelBiasC pmfExpectC rowPi multiLabel tableTensor
  simp_rw [Cslib.Probability.PMF.pi_apply,ENNReal.toReal_prod,Finset.mul_sum,stdChar_finset_sum,mul_assoc]
  simp

theorem multiplied_fixed_bias_bound {r:ℕ} (V:ProbabilityAction ℤ Ω μ) (a:α→ℤ) (f:α→Ω→ℂ)
    (hf:∀i,Measurable (f i)) (hb:∀i x,‖f i x‖≤1) (base step:E→X) (w:PMF E) (lab:E→ZMod p)
    (t:Fin r→ℤ) (φ:(Fin r→X)→+ℤ) (c:ℤ) (lam:ZMod p) (ρ:ℝ)
    (hT:fixedTableTensorDecay a base step w lab ρ) :
    ‖labelBiasC (rowPi w r) (multiLabel lab t) (fun e=>powerCorrelation V a f (c+φ (multiScale t (tableStepVec step e)))) lam‖≤
      ρ^((univ : Finset (Fin r)).filter fun j=>lam*(t j:ZMod p)≠0).card := by
  rw [multiplied_table_correlation V a f hf hb base step w lab t φ c lam]
  have hB : ∀x:Ω,‖tableTensor w (finiteTableRow a base step) lab (fun j=>lam*(t j:ZMod p))
        (fun i v=>f i (V.shift (a i*c+φ (multiScale t (fun j=>(v j).val))) x))‖≤ρ^((univ : Finset (Fin r)).filter fun j=>lam*(t j:ZMod p)≠0).card := by
    intro x; exact hT r _ _ (fun i v=>hb i _)
  simpa only [Measure.real,measure_univ,ENNReal.toReal_one,mul_one] using
    (norm_integral_le_of_norm_le_const (μ:=μ) (ae_of_all μ hB))

theorem multiplied_joint_mass_bound {r:ℕ} (a:α→ℤ) (base step:E→X) (w:PMF E) (lab:E→ZMod p)
    (H:Fin r→ℕ) (hH:∀j,0<H j) (ρ:ℝ) (hρ:0≤ρ) (hρ1:ρ≤1)
    (hT:fixedTableTensorDecay a base step w lab ρ) (lam:ZMod p) (hlam:lam≠0) :
    ‖labelBias (jointMultiplierPMF H hH w) (jointLabel lab H) (fun _=>1) lam‖≤((1+ρ)/2)^r := by
  rw [←labelBiasC_real]
  simp only [Complex.ofReal_one,labelBiasC,jointLabel,jointMultiplier_expect]
  refine (pmfExpectC_norm_le _ _ (fun t=>ρ^((univ : Finset (Fin r)).filter fun j=>lam*(tupleMultiplier H t j:ZMod p)≠0).card) ?_).trans
    (multiplier_tuple_decay H hH ρ hρ hρ1 lam hlam)
  intro t
  change ‖labelBiasC (rowPi w r) (multiLabel lab (tupleMultiplier H t)) (fun _=>1) lam‖≤_
  rw [multiplied_mass_bias a base step]
  exact hT _ _ _ (by simp)

theorem multiplied_joint_scalar_bound {r:ℕ} (V:ProbabilityAction ℤ Ω μ) (a:α→ℤ) (f:α→Ω→ℂ)
    (hf:∀i,Measurable (f i)) (hb:∀i x,‖f i x‖≤1) (base step:E→X) (w:PMF E) (lab:E→ZMod p)
    (H:Fin r→ℕ) (hH:∀j,0<H j) (φ:(Fin r→X)→+ℤ) (c:ℤ) (ρ:ℝ) (hρ:0≤ρ) (hρ1:ρ≤1)
    (hT:fixedTableTensorDecay a base step w lab ρ) (lam:ZMod p) (hlam:lam≠0) :
    ‖labelBiasC (jointMultiplierPMF H hH w) (jointLabel lab H) (fun x=>powerCorrelation V a f (jointTime step H φ c x)) lam‖≤((1+ρ)/2)^r := by
  simp only [labelBiasC,jointLabel,jointMultiplier_expect]
  refine (pmfExpectC_norm_le _ _ (fun t=>ρ^((univ : Finset (Fin r)).filter fun j=>lam*(tupleMultiplier H t j:ZMod p)≠0).card) ?_).trans
    (multiplier_tuple_decay H hH ρ hρ hρ1 lam hlam)
  intro t
  exact multiplied_fixed_bias_bound V a f hf hb base step w lab (tupleMultiplier H t) φ c lam ρ hT

theorem multiplied_label_probability {r:ℕ} (a:α→ℤ) (base step:E→X) (w:PMF E) (lab:E→ZMod p)
    (H:Fin r→ℕ) (hH:∀j,0<H j) (ρ:ℝ) (hρ:0≤ρ) (hρ1:ρ≤1) (hT:fixedTableTensorDecay a base step w lab ρ) (b:ZMod p) :
    |labelRestricted (jointMultiplierPMF H hH w) (jointLabel lab H) b (fun _=>1)-1/(p:ℝ)|≤((1+ρ)/2)^r := by
  have h := label_condition_error (jointMultiplierPMF H hH w) (jointLabel lab H) b (fun _=>1) (((1+ρ)/2)^r) (by positivity)
    (multiplied_joint_mass_bound a base step w lab H hH ρ hρ hρ1 hT)
  simpa only [pmfExpectR_one] using h

theorem multiplied_conditioned_scalar_bound {r:ℕ} (V:ProbabilityAction ℤ Ω μ) (a:α→ℤ) (f:α→Ω→ℂ)
    (hf:∀i,Measurable (f i)) (hb:∀i x,‖f i x‖≤1) (base step:E→X) (w:PMF E) (lab:E→ZMod p)
    (H:Fin r→ℕ) (hH:∀j,0<H j) (φ:(Fin r→X)→+ℤ) (c:ℤ) (ρ:ℝ) (hρ:0≤ρ) (hρ1:ρ≤1)
    (hT:fixedTableTensorDecay a base step w lab ρ) (hpτ:(p:ℝ)*((1+ρ)/2)^r≤1/2) (b:ZMod p) :
    ‖conditionedExpectC (jointMultiplierPMF H hH w) (jointLabel lab H) b (fun x=>powerCorrelation V a f (jointTime step H φ c x))-
      pmfExpectC (jointMultiplierPMF H hH w) (fun x=>powerCorrelation V a f (jointTime step H φ c x))‖≤4*(p:ℝ)*((1+ρ)/2)^r := by
  exact conditioned_scalar_bound _ _ _ _ _ (by positivity) hpτ (fun x=>powerCorrelation_norm V a f hb _)
    (multiplied_joint_scalar_bound V a f hf hb base step w lab H hH φ c ρ hρ hρ1 hT)
    (multiplied_joint_mass_bound a base step w lab H hH ρ hρ hρ1 hT)

end PTZ.R564R566
