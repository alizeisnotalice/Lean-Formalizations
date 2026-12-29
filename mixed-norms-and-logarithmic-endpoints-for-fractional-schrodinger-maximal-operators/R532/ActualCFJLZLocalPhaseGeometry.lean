module
public import R532.ActualCFJLZPathSupport

@[expose] public section
namespace R532.Decoupling
open MeasureTheory Set Finset FourierTransform
open scoped Classical BigOperators ENNReal NNReal FourierTransform SchwartzMap
noncomputable section
set_option maxHeartbeats 2500000

def phaseU (a A:ℝ)(ξ:Plane):ℝ:=A*(ξ 0-a)
def phaseV (φ:ℝ→ℝ)(a A:ℝ)(ξ:Plane):ℝ:=A^2*(ξ 1-φ a-deriv φ a*(ξ 0-a))

theorem phaseBox_to_curve {φ:ℝ→ℝ}{ν S X Y M:ℝ}(hf:ContDiffOn ℝ 3 φ phaseDomain)
    (hM:0 ≤ M)(hX:0 ≤ X)(hS:0 < S)(h₂:∀x∈phaseDomain,|iteratedDeriv 2 φ x| ≤ M)
    (hν:ν∈phaseDomain){ζ:Plane}(hz:ζ 0∈phaseDomain)(hζ:ζ∈phaseBox φ ν S X Y):
    |ζ 1-φ (ζ 0)| ≤ (Y+M*X^2)/S^2:=by
  have ht:=phase_taylor_second hM hf h₂ hν hz
  have hsq:=pow_le_pow_left₀ (abs_nonneg (ζ 0-ν)) hζ.1 2
  rw [show ζ 1-φ (ζ 0)=(ζ 1-φ ν-deriv φ ν*(ζ 0-ν))-(φ (ζ 0)-φ ν-deriv φ ν*(ζ 0-ν)) by ring]
  calc
    _ ≤ Y/S^2+M*(X/S)^2:=(abs_sub _ _).trans
      (add_le_add hζ.2 (ht.trans (mul_le_mul_of_nonneg_left hsq hM)))
    _ = _:=by ring

theorem child_phaseU_bound {φ:ℝ→ℝ}{a ν A L X Y:ℝ}(hA:0 < A)(hL:1 ≤ L)(hX:0 ≤ X)
    (hν:|ν-a| ≤ 2/A){ζ:Plane}(hζ:ζ∈phaseBox φ ν (A*L) X Y):
    |phaseU a A ζ| ≤ 2+X ∧ |phaseU a A ζ-A*(ν-a)| ≤ X/L:=by
  have hLp:0 < L:=zero_lt_one.trans_le hL
  have h₀:|phaseU a A ζ-A*(ν-a)| ≤ X/L:=by
    unfold phaseU
    rw [show A*(ζ 0-a)-A*(ν-a)=A*(ζ 0-ν) by ring,abs_mul,abs_of_pos hA]
    calc
      _ ≤ A*(X/(A*L)):=mul_le_mul_of_nonneg_left hζ.1 hA.le
      _ = _:=by field_simp [hA.ne',hLp.ne']
  have h₁:|A*(ν-a)| ≤ 2:=by
    rw [abs_mul,abs_of_pos hA]
    calc
      _ ≤ A*(2/A):=mul_le_mul_of_nonneg_left hν hA.le
      _ = _:=by field_simp
  have h₂:X/L ≤ X:=(div_le_iff₀ hLp).2 (by nlinarith [mul_le_mul_of_nonneg_left hL hX])
  refine ⟨?_,h₀⟩
  rw [show phaseU a A ζ=(phaseU a A ζ-A*(ν-a))+A*(ν-a) by ring]
  exact (abs_add_le _ _).trans (by linarith)

theorem child_phaseV_parabola {φ:ℝ→ℝ}{a ν A L X Y M₂ M₃:ℝ}
    (hf:ContDiffOn ℝ 3 φ phaseDomain)(ha:a∈phaseDomain)(hνdom:ν∈phaseDomain)
    (hA:0 < A)(hL:1 ≤ L)(hAL:L^2 ≤ A)(hX:0 ≤ X)(hY:0 ≤ Y)(hM₂:0 ≤ M₂)(hM₃:0 ≤ M₃)
    (h₂:∀x∈phaseDomain,|iteratedDeriv 2 φ x| ≤ M₂)(h₃:∀x∈phaseDomain,|iteratedDeriv 3 φ x| ≤ M₃)
    (hν:|ν-a| ≤ 2/A){ζ:Plane}(hz:ζ 0∈phaseDomain)(hζ:ζ∈phaseBox φ ν (A*L) X Y):
    |phaseV φ a A ζ-iteratedDeriv 2 φ a*(phaseU a A ζ)^2/2| ≤
      (Y+M₂*X^2+M₃*(2+X)^3)/L^2:=by
  have hLp:0 < L:=zero_lt_one.trans_le hL
  have hc:=phaseBox_to_curve hf hM₂ hX (mul_pos hA hLp) h₂ hνdom hz hζ
  have hu:|ζ 0-a| ≤ (2+X)/A:=by
    have hh:|phaseU a A ζ| ≤ 2+X:=(child_phaseU_bound hA hL hX hν hζ).1
    rw [phaseU,abs_mul,abs_of_pos hA] at hh
    exact (le_div_iff₀ hA).2 (by nlinarith)
  have ht:=phase_taylor_third hM₃ hf h₃ ha hz
  have hpow:=pow_le_pow_left₀ (abs_nonneg (ζ 0-a)) hu 3
  have hh:|ζ 1-φ a-deriv φ a*(ζ 0-a)-iteratedDeriv 2 φ a*(ζ 0-a)^2/2| ≤
      (Y+M₂*X^2)/(A*L)^2+M₃*((2+X)/A)^3:=by
    rw [show ζ 1-φ a-deriv φ a*(ζ 0-a)-iteratedDeriv 2 φ a*(ζ 0-a)^2/2=
      (ζ 1-φ (ζ 0))+(φ (ζ 0)-φ a-deriv φ a*(ζ 0-a)-iteratedDeriv 2 φ a*(ζ 0-a)^2/2) by ring]
    exact (abs_add_le _ _).trans (add_le_add hc (ht.trans (mul_le_mul_of_nonneg_left hpow hM₃)))
  rw [phaseV,phaseU,show A^2*(ζ 1-φ a-deriv φ a*(ζ 0-a))-iteratedDeriv 2 φ a*(A*(ζ 0-a))^2/2=
      A^2*(ζ 1-φ a-deriv φ a*(ζ 0-a)-iteratedDeriv 2 φ a*(ζ 0-a)^2/2) by ring,
    abs_mul,abs_of_nonneg (sq_nonneg A)]
  calc
    _ ≤ A^2*((Y+M₂*X^2)/(A*L)^2+M₃*((2+X)/A)^3):=mul_le_mul_of_nonneg_left hh (sq_nonneg A)
    _ = (Y+M₂*X^2)/L^2+M₃*(2+X)^3/A:=by field_simp [hA.ne',hLp.ne']
    _ ≤ _:=by
      rw [show (Y+M₂*X^2+M₃*(2+X)^3)/L^2=(Y+M₂*X^2)/L^2+M₃*(2+X)^3/L^2 by ring]
      exact add_le_add_right (div_le_div_of_nonneg_left (show 0 ≤ M₃*(2+X)^3 by positivity) (sq_pos_of_pos hLp) hAL) _

def localParabolaBudget (X Y M₂ M₃:ℝ):ℝ:=
  Y+M₂*X^2+M₃*(2+X)^3+1+M₂*(5+2*X)

theorem physical_localized_cap_geometry {φ:ℝ→ℝ}{a ν A L X Y M₂ M₃:ℝ}
    (hf:ContDiffOn ℝ 3 φ phaseDomain)(ha:a∈phaseDomain)(hνdom:ν∈phaseDomain)
    (hA:0 < A)(hL:1 ≤ L)(hAL:L^2 ≤ A)(hX:0 ≤ X)(hY:0 ≤ Y)(hM₂:0 ≤ M₂)(hM₃:0 ≤ M₃)
    (h₂:∀x∈phaseDomain,|iteratedDeriv 2 φ x| ≤ M₂)(h₃:∀x∈phaseDomain,|iteratedDeriv 3 φ x| ≤ M₃)
    (hν:|ν-a| ≤ 2/A){ζ τ:Plane}(hz:ζ 0∈phaseDomain)(hζ:ζ∈phaseBox φ ν (A*L) X Y)
    (ht:τ∈shearCap (deriv φ a) (A*L^2) (A^2*L^2) 1):
    |phaseU a A (ζ+τ)| ≤ 3+X ∧
    |phaseU a A (ζ+τ)-A*(ν-a)| ≤ (X+1)/L ∧
    |phaseV φ a A (ζ+τ)-iteratedDeriv 2 φ a*(phaseU a A (ζ+τ))^2/2| ≤
      localParabolaBudget X Y M₂ M₃/L^2:=by
  have hLp:0 < L:=zero_lt_one.trans_le hL
  have hLL:1 ≤ L^2:=one_le_pow₀ hL
  have h1:1/L^2 ≤ 1:=(div_le_iff₀ (sq_pos_of_pos hLp)).2 (by linarith)
  have h1':1/L^2 ≤ 1/L:=one_div_le_one_div_of_le hLp (by nlinarith [mul_le_mul_of_nonneg_left hL hLp.le])
  have hu:=child_phaseU_bound hA hL hX hν hζ
  have hv:=child_phaseV_parabola hf ha hνdom hA hL hAL hX hY hM₂ hM₃ h₂ h₃ hν hz hζ
  let U:=phaseU a A ζ
  let V:=phaseV φ a A ζ
  let dU:=A*τ 0
  let dV:=A^2*(τ 1-deriv φ a*τ 0)
  have eu:phaseU a A (ζ+τ)=U+dU:=by simp [U,dU,phaseU,PiLp.add_apply]; ring
  have ev:phaseV φ a A (ζ+τ)=V+dV:=by simp [V,dV,phaseV,PiLp.add_apply]; ring
  have hdU:|dU| ≤ 1/L^2:=by
    unfold dU
    rw [abs_mul,abs_of_pos hA]
    calc
      _ ≤ A*(1/(A*L^2)):=mul_le_mul_of_nonneg_left ht.1 hA.le
      _ = _:=by field_simp
  have hdV:|dV| ≤ 1/L^2:=by
    unfold dV
    rw [abs_mul,abs_of_nonneg (sq_nonneg A)]
    calc
      _ ≤ A^2*(1/(A^2*L^2)):=mul_le_mul_of_nonneg_left ht.2 (sq_nonneg A)
      _ = _:=by field_simp
  have dU1:|dU| ≤ 1:=hdU.trans h1
  have h2U:|U+dU| ≤ 3+X:=(abs_add_le _ _).trans (by linarith [hu.1])
  have hcen:|U+dU-A*(ν-a)| ≤ (X+1)/L:=by
    rw [show U+dU-A*(ν-a)=U-A*(ν-a)+dU by ring,add_div]
    exact (abs_add_le _ _).trans (add_le_add hu.2 (hdU.trans h1'))
  refine ⟨by rw [eu]; exact h2U,by rw [eu]; exact hcen,?_⟩
  rw [eu,ev]
  have hdifference:|(U+dU)^2-U^2| ≤ (5+2*X)/L^2:=by
    rw [show (U+dU)^2-U^2=dU*(2*U+dU) by ring,abs_mul]
    have hb:|2*U+dU| ≤ 5+2*X:=by
      have h:=abs_add_le (2*U) dU
      rw [abs_mul,abs_of_nonneg (by norm_num:0 ≤ (2:ℝ))] at h
      linarith [hu.1]
    calc
      _ ≤ (1/L^2)*(5+2*X):=mul_le_mul hdU hb (abs_nonneg _) (one_div_nonneg.mpr (sq_nonneg L))
      _ = _:=by ring
  have hp:|iteratedDeriv 2 φ a*((U+dU)^2-U^2)/2| ≤ M₂*(5+2*X)/L^2:=by
    rw [abs_div,abs_mul,abs_of_nonneg (by norm_num:0 ≤ (2:ℝ))]
    have hh:=mul_le_mul (h₂ a ha) hdifference (abs_nonneg _) hM₂
    have hn:0 ≤ M₂*((5+2*X)/L^2):=by positivity
    nlinarith only [hh,hn,show M₂*((5+2*X)/L^2)=M₂*(5+2*X)/L^2 by ring]
  rw [show V+dV-iteratedDeriv 2 φ a*(U+dU)^2/2=
    (V-iteratedDeriv 2 φ a*U^2/2)+(dV-iteratedDeriv 2 φ a*((U+dU)^2-U^2)/2) by ring]
  calc
    _ ≤ (Y+M₂*X^2+M₃*(2+X)^3)/L^2+(1/L^2+M₂*(5+2*X)/L^2):=
      (abs_add_le _ _).trans (add_le_add hv ((abs_sub _ _).trans (add_le_add hdV hp)))
    _ = _:=by unfold localParabolaBudget; ring

end
end R532.Decoupling
