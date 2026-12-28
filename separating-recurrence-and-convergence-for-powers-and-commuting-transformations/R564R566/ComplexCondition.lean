module
public import R564R566.LabelFourier
@[expose] public section
noncomputable section
open scoped BigOperators ENNReal
open Finset
namespace PTZ.R564R566

variable {A : Type*} [Fintype A] {p:ℕ} [Fact p.Prime]

def labelRestrictedC (w:PMF A) (ℓ:A→ZMod p) (b:ZMod p) (F:A→ℂ) : ℂ :=
  pmfExpectC w (fun x=>if ℓ x=b then F x else 0)

def labelBiasC (w:PMF A) (ℓ:A→ZMod p) (F:A→ℂ) (c:ZMod p) : ℂ :=
  pmfExpectC w (fun x=>ZMod.stdAddChar (c*ℓ x)*F x)

theorem labelBiasC_real (w:PMF A) (ℓ:A→ZMod p) (F:A→ℝ) (c:ZMod p) :
    labelBiasC w ℓ (fun x=>(F x:ℂ)) c=labelBias w ℓ F c := rfl

theorem labelRestrictionC_real (w:PMF A) (ℓ:A→ZMod p) (F:A→ℝ) (b:ZMod p) :
    labelRestrictedC w ℓ b (fun x=>(F x:ℂ))=(labelRestricted w ℓ b F:ℂ) := by
  classical
  unfold labelRestrictedC labelRestricted pmfExpectC pmfExpectR
  simp only [Complex.ofReal_sum,Complex.ofReal_mul]
  apply sum_congr rfl; intro x hx; split_ifs <;> simp_all

theorem label_inversion_complex (w:PMF A) (ℓ:A→ZMod p) (b:ZMod p) (F:A→ℂ) :
    (p:ℂ)*labelRestrictedC w ℓ b F=∑c,ZMod.stdAddChar (-(c*b))*labelBiasC w ℓ F c := by
  classical
  unfold labelBiasC labelRestrictedC pmfExpectC
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl; intro a ha
  have h : (∑ c:ZMod p,ZMod.stdAddChar (c*(ℓ a-b))) = if ℓ a=b then (p:ℂ) else 0 := by
    rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar p)]
    simp [sub_eq_zero]
  calc
    _ = (∑ c:ZMod p,ZMod.stdAddChar (c*(ℓ a-b)))*((w a).toReal:ℂ)*F a := by rw [h]; split_ifs <;> ring
    _ = _ := by
      simp_rw [sum_mul]
      apply sum_congr rfl; intro c hc
      rw [mul_sub,sub_eq_add_neg,AddChar.map_add_eq_mul]; ring

theorem labelBiasC_zero (w:PMF A) (ℓ:A→ZMod p) (F:A→ℂ) : labelBiasC w ℓ F 0=pmfExpectC w F := by
  simp [labelBiasC]

theorem complex_condition_error (w:PMF A) (ℓ:A→ZMod p) (b:ZMod p) (F:A→ℂ)
    (ε:ℝ) (hε:0≤ε) (h:∀c:ZMod p,c≠0→‖labelBiasC w ℓ F c‖≤ε) :
    ‖labelRestrictedC w ℓ b F-pmfExpectC w F/(p:ℂ)‖≤ε := by
  classical
  have hp : 0<(p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hI:=label_inversion_complex w ℓ b F
  have hSum := Finset.sum_erase_add (s:=univ) (fun c=>ZMod.stdAddChar (-(c*b))*labelBiasC w ℓ F c) (mem_univ (0:ZMod p))
  rw [←hSum,zero_mul,neg_zero,AddChar.map_zero_eq_one,one_mul,labelBiasC_zero] at hI
  have hDiff : (p:ℂ)*(labelRestrictedC w ℓ b F-pmfExpectC w F/(p:ℂ))=
      ∑c∈(univ : Finset (ZMod p)).erase 0,ZMod.stdAddChar (-(c*b))*labelBiasC w ℓ F c := by
    have hp' : (p:ℂ)≠0 := by exact_mod_cast hp.ne'
    rw [mul_sub,←mul_div_assoc,mul_div_cancel_left₀ _ hp']
    exact sub_eq_iff_eq_add.mpr hI
  have hn := congrArg norm hDiff
  rw [norm_mul,←Complex.ofReal_natCast,Complex.norm_real,Real.norm_of_nonneg hp.le] at hn
  have hnorm : ‖∑c∈(univ : Finset (ZMod p)).erase 0,ZMod.stdAddChar (-(c*b))*labelBiasC w ℓ F c‖≤(p:ℝ)*ε := by
    refine (norm_sum_le _ _).trans ?_
    simp only [norm_mul,stdChar_norm,one_mul]
    calc
      _ ≤ ∑c∈(univ : Finset (ZMod p)).erase 0,ε := sum_le_sum (fun c hc=>h c (mem_erase.mp hc).1)
      _ ≤ _ := by rw [sum_const,nsmul_eq_mul]; apply mul_le_mul_of_nonneg_right _ hε; exact_mod_cast ((card_erase_le (s:=(univ : Finset (ZMod p))) (a:=0)).trans (by simp))
  exact le_of_mul_le_mul_left (hn.trans_le hnorm) hp

theorem pmfExpectC_norm_le_one (w:PMF A) (F:A→ℂ) (hF:∀x,‖F x‖≤1) : ‖pmfExpectC w F‖≤1 := by
  unfold pmfExpectC
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_mul,Complex.norm_real,Real.norm_of_nonneg ENNReal.toReal_nonneg]
  exact (sum_le_sum fun x hx=>mul_le_mul_of_nonneg_left (hF x) ENNReal.toReal_nonneg).trans_eq (by simp [Cslib.Probability.PMF.sum_toReal])

def conditionedExpectC (w:PMF A) (ℓ:A→ZMod p) (b:ZMod p) (F:A→ℂ) : ℂ :=
  labelRestrictedC w ℓ b F / (labelRestricted w ℓ b (fun _=>1):ℂ)

theorem conditioned_scalar_bound (w:PMF A) (ℓ:A→ZMod p) (b:ZMod p) (F:A→ℂ)
    (ε:ℝ) (hε:0≤ε) (hpε:(p:ℝ)*ε≤1/2) (hF:∀x,‖F x‖≤1)
    (hB:∀c:ZMod p,c≠0→‖labelBiasC w ℓ F c‖≤ε)
    (hM:∀c:ZMod p,c≠0→‖labelBias w ℓ (fun _=>1) c‖≤ε) :
    ‖conditionedExpectC w ℓ b F-pmfExpectC w F‖≤4*(p:ℝ)*ε := by
  have hp : 0<(p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  let m := labelRestricted w ℓ b (fun _=>1)
  have hMass:=label_condition_error w ℓ b (fun _=>1) ε hε hM
  rw [pmfExpectR_one] at hMass
  have hm : 1/(2*(p:ℝ))≤ m := by
    have h1 : ε≤1/(2*(p:ℝ)) := by apply (le_div_iff₀ (by positivity)).mpr; linarith
    change |m-1/(p:ℝ)|≤ε at hMass
    have h2 :=(abs_le.mp hMass).1
    have hEq : 1/(p:ℝ)=2*(1/(2*(p:ℝ))) := by ring
    linarith
  have hm0 : 0 < m := (by positivity : 0<1/(2*(p:ℝ))).trans_le hm
  have hmc : (m:ℂ)≠0 := by exact_mod_cast hm0.ne'
  let EF := pmfExpectC w F
  let SF := labelRestrictedC w ℓ b F
  have hDiff : conditionedExpectC w ℓ b F-pmfExpectC w F =
      ((SF-EF/(p:ℂ))+(1/(p:ℂ)-(m:ℂ))*EF)/(m:ℂ) := by
    change SF/(m:ℂ)-EF=_
    field_simp [hmc,(show (p:ℂ)≠0 by exact_mod_cast hp.ne')]
    <;> ring
  rw [hDiff,norm_div,Complex.norm_real,Real.norm_of_nonneg hm0.le]
  apply (div_le_iff₀ hm0).mpr
  have hA := complex_condition_error w ℓ b F ε hε hB
  have hEF := pmfExpectC_norm_le_one w F hF
  have hpm : ‖(1/(p:ℂ)-(m:ℂ))‖≤ε := by
    rw [←Complex.ofReal_natCast,←Complex.ofReal_one,←Complex.ofReal_div,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_sub_comm]
    exact hMass
  have hBound : ‖(SF-EF/(p:ℂ))+(1/(p:ℂ)-(m:ℂ))*EF‖≤2*ε := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul]
    have h1 := mul_le_mul hpm hEF (norm_nonneg _) hε
    change ‖SF-EF/(p:ℂ)‖≤ε at hA
    linarith
  refine hBound.trans ?_
  have hmul := mul_le_mul_of_nonneg_left hm (show 0≤4*(p:ℝ)*ε by positivity)
  have he : 4*(p:ℝ)*ε*(1/(2*(p:ℝ)))=2*ε := by field_simp [hp.ne'] <;> ring
  linarith

end PTZ.R564R566
