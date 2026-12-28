module
public import R564R566.MultiplierCorrelation
@[expose] public section
noncomputable section
open scoped BigOperators ENNReal
open Finset
namespace PTZ.R564R566

variable {p:ℕ} [Fact p.Prime] {E:Type*} [Fintype E]

def uniformMultiplierPMF (H:ℕ) (hH:0<H) : PMF (Fin H) := by
  letI : Nonempty (Fin H) := ⟨⟨0,hH⟩⟩
  exact Cslib.Probability.PMF.uniformOfFintype (Fin H)

theorem uniformMultiplierPMF_weight (H:ℕ) (hH:0<H) (x:Fin H) :
    (uniformMultiplierPMF H hH x).toReal=(H:ℝ)⁻¹ := by
  simp [uniformMultiplierPMF,Cslib.Probability.PMF.uniformOfFintype_apply,ENNReal.toReal_inv]

def multiplierTuplePMF {r:ℕ} (H:Fin r→ℕ) (hH:∀j,0<H j) : PMF (∀j,Fin (H j)) :=
  Cslib.Probability.PMF.pi fun j=>uniformMultiplierPMF (H j) (hH j)

def jointMultiplierPMF {r:ℕ} (H:Fin r→ℕ) (hH:∀j,0<H j) (w:PMF E) : PMF ((∀j,Fin (H j))×(Fin r→E)) :=
  (multiplierTuplePMF H hH).bind (fun t=>(rowPi w r).map (Prod.mk t))

def tupleMultiplier {r:ℕ} (H:Fin r→ℕ) (t:∀j,Fin (H j)) : Fin r→ℤ := fun j=>multiplier (H j) (t j)

theorem tupleMultiplier_cast {r:ℕ} (H:Fin r→ℕ) (t:∀j,Fin (H j)) (j:Fin r) :
    (tupleMultiplier H t j:ZMod p)=multiplierResidue (H j) (t j) := by
  simp [tupleMultiplier,multiplier,multiplierResidue]

theorem jointMultiplier_weight {r:ℕ} (H:Fin r→ℕ) (hH:∀j,0<H j) (w:PMF E) (t:∀j,Fin (H j)) (e:Fin r→E) :
    (jointMultiplierPMF H hH w (t,e)).toReal=(multiplierTuplePMF H hH t).toReal*(rowPi w r e).toReal := by
  rw [jointMultiplierPMF,Cslib.Probability.PMF.bind_map_prodMk_apply,ENNReal.toReal_mul]

theorem jointMultiplier_expect {r:ℕ} (H:Fin r→ℕ) (hH:∀j,0<H j) (w:PMF E) (F:((∀j,Fin (H j))×(Fin r→E))→ℂ) :
    pmfExpectC (jointMultiplierPMF H hH w) F =
      pmfExpectC (multiplierTuplePMF H hH) (fun t=>pmfExpectC (rowPi w r) (fun e=>F (t,e))) := by
  unfold pmfExpectC
  rw [Fintype.sum_prod_type]
  simp_rw [jointMultiplier_weight,Complex.ofReal_mul,mul_sum,mul_assoc]

theorem pmfExpectC_norm_le {A:Type*} [Fintype A] (w:PMF A) (F:A→ℂ) (g:A→ℝ) (h:∀a,‖F a‖≤g a) :
    ‖pmfExpectC w F‖≤pmfExpectR w g := by
  unfold pmfExpectC pmfExpectR
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_mul,Complex.norm_real,Real.norm_of_nonneg ENNReal.toReal_nonneg]
  exact sum_le_sum (fun a ha=>mul_le_mul_of_nonneg_left (h a) ENNReal.toReal_nonneg)

theorem multiplier_power_product {r:ℕ} (H:Fin r→ℕ) (t:∀j,Fin (H j)) (ρ:ℝ) (lam:ZMod p) (hlam:lam≠0) :
    ρ^((univ : Finset (Fin r)).filter fun j=>lam*(tupleMultiplier H t j:ZMod p)≠0).card =
      ∏j,if multiplierResidue (p:=p) (H j) (t j)=0 then 1 else ρ := by
  classical
  have he : ((univ : Finset (Fin r)).filter fun j=>lam*(tupleMultiplier H t j:ZMod p)≠0) =
      univ.filter (fun j=>multiplierResidue (p:=p) (H j) (t j)≠0) := by
    ext j; simp [tupleMultiplier_cast,mul_ne_zero_iff,hlam]
  rw [he]
  rw [←prod_const]
  rw [prod_filter]
  apply prod_congr rfl; intro j hj
  split_ifs <;> simp_all

theorem multiplier_tuple_decay {r:ℕ} (H:Fin r→ℕ) (hH:∀j,0<H j) (ρ:ℝ) (hρ:0≤ρ) (hρ1:ρ≤1)
    (lam:ZMod p) (hlam:lam≠0) :
    pmfExpectR (multiplierTuplePMF H hH) (fun t=>ρ^((univ : Finset (Fin r)).filter fun j=>lam*(tupleMultiplier H t j:ZMod p)≠0).card) ≤ ((1+ρ)/2)^r := by
  classical
  unfold pmfExpectR multiplierTuplePMF
  simp_rw [Cslib.Probability.PMF.pi_apply,ENNReal.toReal_prod,uniformMultiplierPMF_weight,multiplier_power_product _ _ _ _ hlam]
  simp_rw [←prod_mul_distrib]
  have he := (Fintype.prod_sum (fun j (v:Fin (H j))=>(H j:ℝ)⁻¹*(if multiplierResidue (p:=p) (H j) v=0 then 1 else ρ))).symm
  rw [he]
  rw [show ((1+ρ)/2)^r=∏j:Fin r,((1+ρ)/2) by simp only [prod_const,card_univ,Fintype.card_fin]]
  apply prod_le_prod₀
  · intro j hj
    apply sum_nonneg; intro v hv
    positivity
  · intro j hj
    rw [←mul_sum,←div_eq_inv_mul]
    exact uniform_multiplier_factor _ (hH j) ρ hρ hρ1

end PTZ.R564R566
