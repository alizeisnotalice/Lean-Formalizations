module
public import R564R566.LabelFourier
public import R564R566.DHJRandomGroups
public import R564R566.TableCorrelation
@[expose] public section
noncomputable section
open scoped BigOperators ENNReal
open Finset
namespace PTZ.R564R566

variable {A : Type*} [Fintype A] {p:ℕ} [Fact p.Prime]

def pmfEvent (w:PMF A) (P:A→Prop) : ℝ := by
  classical
  exact pmfExpectR w (fun a=>if P a then 1 else 0)

theorem pmfExpectR_add (w:PMF A) (f g:A→ℝ) :
    pmfExpectR w (fun a=>f a+g a)=pmfExpectR w f+pmfExpectR w g := by
  unfold pmfExpectR; simp_rw [mul_add,sum_add_distrib]

theorem pmfExpectR_mul (w:PMF A) (c:ℝ) (f:A→ℝ) :
    pmfExpectR w (fun a=>c*f a)=c*pmfExpectR w f := by
  unfold pmfExpectR; rw [mul_sum]; apply sum_congr rfl; intro a ha; ring

theorem pmfExpectR_le_support (w:PMF A) (f g:A→ℝ) (h:∀a∈w.support,f a≤g a) :
    pmfExpectR w f≤pmfExpectR w g := by
  unfold pmfExpectR
  apply sum_le_sum; intro a ha
  by_cases hs:a∈w.support
  · exact mul_le_mul_of_nonneg_left (h a hs) ENNReal.toReal_nonneg
  · rw [PMF.mem_support_iff,not_not] at hs; simp [hs]

theorem finite_selection (w:PMF A) (ℓ:A→ZMod p) (b:ZMod p) (C:A→ℝ) (bad:A→Prop)
    (η:ℝ) (hη:0<η) (hη1:η≤1) (hC:∀a,0≤C a ∧ C a≤1) (hAvg:η≤pmfExpectR w C)
    (hBias:∀c:ZMod p,c≠0→‖labelBias w ℓ C c‖≤η/(8*(p:ℝ)))
    (hMass:∀c:ZMod p,c≠0→‖labelBias w ℓ (fun _=>1) c‖≤η/(8*(p:ℝ)))
    (hBad:pmfEvent w bad≤η/(8*(p:ℝ))) :
    ∃ a∈w.support,¬bad a ∧ ℓ a=b ∧ η/4≤C a := by
  classical
  have hp:0<(p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hε:0≤η/(8*(p:ℝ)):=by positivity
  have he:=label_condition_error w ℓ b C _ hε hBias
  have hmass:=label_condition_error w ℓ b (fun _=>1) _ hε hMass
  rw [pmfExpectR_one] at hmass
  have hlo : η/(p:ℝ)-η/(8*(p:ℝ))≤labelRestricted w ℓ b C := by
    have hh:=div_le_div_of_nonneg_right hAvg hp.le
    linarith [(abs_le.mp he).1]
  have hhi : labelRestricted w ℓ b (fun _=>1)≤2/(p:ℝ) := by
    have hh:=div_le_div_of_nonneg_right hη1 (show (0:ℝ)≤8*(p:ℝ) by positivity)
    have hh' : 1/(8*(p:ℝ))≤1/(p:ℝ) := by apply div_le_div_of_nonneg_left (by norm_num) hp; linarith
    rw [show 2/(p:ℝ)=1/(p:ℝ)+1/(p:ℝ) by ring]
    linarith [(abs_le.mp hmass).2]
  by_contra! hn
  have hb : labelRestricted w ℓ b C ≤ η/4*labelRestricted w ℓ b (fun _=>1)+pmfEvent w bad := by
    unfold labelRestricted pmfEvent
    rw [←pmfExpectR_mul,←pmfExpectR_add]
    apply pmfExpectR_le_support
    intro a ha
    by_cases hlabel:ℓ a=b <;> by_cases hbad:bad a
    · simp [hlabel,hbad]; linarith [(hC a).2]
    · simp [hlabel,hbad]; exact (hn a ha hbad hlabel).le
    · simp [hlabel,hbad]
    · simp [hlabel,hbad]
  have hmul := mul_le_mul_of_nonneg_left hhi (show 0≤η/4 by positivity)
  have heq : η/4*(2/(p:ℝ))=η/(2*(p:ℝ)) := by ring
  rw [heq] at hmul
  have hpos : 0<η/(p:ℝ) := div_pos hη hp
  have h8 : η/(8*(p:ℝ))=η/(p:ℝ)/8 := by ring
  have h2 : η/(2*(p:ℝ))=η/(p:ℝ)/2 := by ring
  rw [h8] at hlo hBad
  rw [h2] at hmul
  linarith

theorem pmfEvent_all_pi (w:PMF A) (P:A→Prop) (r:ℕ) :
    pmfEvent (rowPi w r) (fun e=>∀ j,P (e j))=(pmfEvent w P)^r := by
  classical
  unfold pmfEvent pmfExpectR rowPi
  simp_rw [Cslib.Probability.PMF.pi_apply,ENNReal.toReal_prod]
  have h : ∀e:Fin r→A, (if ∀j,P (e j) then (1:ℝ) else 0)=∏j:Fin r,if P (e j) then 1 else 0 := by
    intro e
    by_cases he:∀j,P (e j)
    · simp [he]
    · rw [if_neg he]; push_neg at he
      obtain ⟨j,hj⟩:=he
      symm; exact prod_eq_zero (mem_univ j) (by simp [hj])
  calc
    _ = ∑e:Fin r→A,∏j:Fin r,(w (e j)).toReal*(if P (e j) then 1 else 0) := by
      apply sum_congr rfl; intro e he
      by_cases hh:∀j,P (e j)
      · rw [if_pos hh,mul_one]
        exact prod_congr rfl (fun j hj=>by simp [hh j])
      · rw [if_neg hh,mul_zero]
        push_neg at hh
        obtain ⟨j,hj⟩:=hh
        symm; exact prod_eq_zero (mem_univ j) (by simp [hj])
    _ = _ := by
      have he := (Fintype.prod_sum (fun (_:Fin r) (a:A)=>(w a).toReal*(if P a then 1 else 0))).symm
      rw [prod_const,card_univ,Fintype.card_fin] at he
      exact he

end PTZ.R564R566
