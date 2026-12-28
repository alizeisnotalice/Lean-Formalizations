module
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section
namespace R529
open Finset Real
open scoped BigOperators
noncomputable section

variable {α:Type*}[Fintype α]

lemma weighted_log_ratio_bound (p w:α→ℝ)(hp:∀i,0≤p i)(hw:∀i,0<w i)
    (hP:∑ i,p i=1)(hW:∑ i,w i≤1):
    (∑ i,p i*(log (w i)-log (p i)))≤0:=by
  calc
    _≤∑i,(w i-p i):=by
      apply sum_le_sum
      intro i hi
      by_cases hz:p i=0
      · simp [hz,(hw i).le]
      have hpos:0<p i:=lt_of_le_of_ne (hp i) (Ne.symm hz)
      have h:=mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos (hw i) hpos)) (hp i)
      rw [log_div (hw i).ne' hz] at h
      calc
        _≤p i*(w i/p i-1):=h
        _=_:=by field_simp [hz]
    _≤0:=by rw [sum_sub_distrib,hP];linarith

/-- Finite probability mass against actual finite positive prior.
The coefficient upper bound B⁻¹, and the expected negative log-prior,
give the rank lower constraint. -/
theorem finite_entropy_prior (p w:α→ℝ)(hp:∀i,0≤p i)(hw:∀i,0<w i)
    (hP:∑ i,p i=1)(hW:∑ i,w i≤1)
    {B:ℝ}(hB:0<B)(hmax:∀i,p i≤B⁻¹):
    log B ≤ ∑i,p i*(-log (w i)):=by
  have h1:=weighted_log_ratio_bound p w hp hw hP hW
  have h2:∑i,p i*log B≤∑i,p i*(-log (p i)):=by
    apply sum_le_sum
    intro i hi
    by_cases h:p i=0
    · simp [h]
    have hpos:0<p i:=lt_of_le_of_ne (hp i) (Ne.symm h)
    apply mul_le_mul_of_nonneg_left _ (hp i)
    have h:=log_le_log hpos (hmax i)
    rw [log_inv] at h
    linarith
  rw [←sum_mul,hP,one_mul] at h2
  simp_rw [mul_sub] at h1
  rw [sum_sub_distrib] at h1
  simp only [mul_neg,sum_neg_distrib] at h2 ⊢
  linarith

theorem finite_product_prior {ι β:Type*}[Fintype ι][Fintype β][DecidableEq ι][DecidableEq β]
    (w:ι→β→ℝ)(hw:∀i j,0<w i j)(hW:∀i,∑j,w i j≤1):
    (∀a:ι→β,0<∏i,w i (a i)) ∧ (∑a:ι→β,∏i,w i (a i))≤1:=by
  refine ⟨fun a=>prod_pos (fun i _=>hw i (a i)),?_⟩
  rw [← Fintype.prod_sum]
  exact prod_le_one₀ (fun i _=>sum_nonneg (fun j _=>(hw i j).le)) (fun i _=>hW i)

theorem finite_tensor_entropy {ι β:Type*}[Fintype ι][Fintype β][DecidableEq ι][DecidableEq β]
    (p:(ι→β)→ℝ)(w:ι→β→ℝ)(hp:∀a,0≤p a)(hP:∑a,p a=1)
    (hw:∀i j,0<w i j)(hW:∀i,∑j,w i j≤1)
    {B:ℝ}(hB:0<B)(hmax:∀a,p a≤B⁻¹):
    log B≤∑i:ι,∑a:ι→β,p a*(-log (w i (a i))):=by
  have hprod:=finite_product_prior w hw hW
  have h:=finite_entropy_prior p (fun a=>∏i,w i (a i)) hp hprod.1 hP hprod.2 hB hmax
  simp_rw [log_prod (fun i _=>(hw i _).ne'),← sum_neg_distrib,Finset.mul_sum] at h
  rw [Finset.sum_comm] at h
  exact h

end
end R529
