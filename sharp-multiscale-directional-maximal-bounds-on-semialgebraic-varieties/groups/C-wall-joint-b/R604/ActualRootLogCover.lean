module
public import R604.ActualPolynomialLogOscillation

@[expose] public section
namespace R604
open Set Polynomial
noncomputable section

def rootLogCenter {m:ℕ} (p:Fin m→Polynomial ℝ) (t:ℝ) (i j:Fin m):ℝ:=
  (Real.log (abs ((p j).eval t))-Real.log (abs ((p i).eval t)))/((i.val:ℝ)-(j.val:ℝ))

/-- The literal coefficient-polynomial equation gives a finite family
of logarithmic bands with centers fixed at the original parameter t.
The same bands contain each actual root value at every nearby s. -/
theorem root_log_band {m M:ℕ} (p:Fin m→Polynomial ℝ)
    (hDeg:∀i,(p i).natDegree≤M) {t s d g:ℝ} (hd:0<d)
    (hz:∀i,∀z∈((p i).map Complex.ofRealHom).roots,d≤|t-z.re|)
    (hs:|s-t|≤d/(10*((M:ℝ)+1))) (hg:g≠0)
    (hne:∃i,p i≠0) (hEq:∑i, (p i).eval s*g^i.val=0):
    ∃i j:Fin m,i≠j∧
      abs (Real.log (abs g)-rootLogCenter p t i j)≤Real.log m+2/5:=by
  let A:=fun i:Fin m=>(p i).eval s*g^i.val
  obtain ⟨i0,hi0⟩:=hne
  have hA0: A i0≠0:=mul_ne_zero (polynomial_log_oscillation hi0 (hDeg i0) hd (hz i0) hs).2.1 (pow_ne_zero _ hg)
  obtain ⟨i,j,hij,hi,hj,hji,hijM⟩:=actual_competing_terms A hEq ⟨i0,hA0⟩
  have hpI:p i≠0:=by
    intro h
    have H: A i=0:=by simp [A,h]
    simp [H] at hi
  have hpJ:p j≠0:=by
    intro h
    have H:A j=0:=by simp [A,h]
    simp [H] at hj
  obtain ⟨hiT,hiS,hiLog⟩:=polynomial_log_oscillation hpI (hDeg i) hd (hz i) hs
  obtain ⟨hjT,hjS,hjLog⟩:=polynomial_log_oscillation hpJ (hDeg j) hd (hz j) hs
  have hmN:0<m:=Nat.zero_lt_of_lt i.isLt
  have hm:0<(m:ℝ):=by exact_mod_cast hmN
  have hSize:0≤Real.log m:=Real.log_nonneg (by exact_mod_cast Nat.succ_le_of_lt hmN)
  have hL:0≤Real.log (abs (A i))-Real.log (abs (A j)):=sub_nonneg.mpr (Real.log_le_log hj hji)
  have hU:Real.log (abs (A i))-Real.log (abs (A j))≤Real.log m:=by
    have H:=Real.log_le_log hi hijM
    rw [Real.log_mul hm.ne' hj.ne'] at H
    linarith
  have hLog(m':Fin m)(hp':(p m').eval s≠0):
      Real.log (abs (A m'))=Real.log (abs ((p m').eval s))+(m'.val:ℝ)*Real.log (abs g):=by
    unfold A
    rw [abs_mul,abs_pow,Real.log_mul (abs_ne_zero.mpr hp') (pow_ne_zero _ (abs_ne_zero.mpr hg)),Real.log_pow]
  rw [hLog i hiS,hLog j hjS] at hL hU
  let z:ℝ:=(i.val:ℝ)-(j.val:ℝ)
  have hz1:1≤|z|:=by
    rcases lt_or_gt_of_ne hij with h|h
    · have H:i.val + 1 ≤ j.val:=Nat.succ_le_of_lt h
      have H':(i.val:ℝ) + 1 ≤ j.val:=by exact_mod_cast H
      dsimp [z]
      rw [abs_of_nonpos (by linarith)]
      linarith
    · have H:j.val + 1 ≤ i.val:=Nat.succ_le_of_lt h
      have H':(j.val:ℝ) + 1 ≤ i.val:=by exact_mod_cast H
      dsimp [z]
      rw [abs_of_nonneg (by linarith)]
      linarith
  have hz0:z≠0:=by intro h;rw [h,abs_zero] at hz1;linarith
  have hA:abs (z*Real.log (abs g)-
      (Real.log (abs ((p j).eval t))-Real.log (abs ((p i).eval t))))≤Real.log m+2/5:=by
    apply abs_le.mpr
    have hI:=abs_le.mp hiLog
    have hJ:=abs_le.mp hjLog
    dsimp [z]
    constructor <;> linarith [hI.1,hI.2,hJ.1,hJ.2]
  refine ⟨i,j,hij,?_⟩
  unfold rootLogCenter
  change abs (Real.log (abs g)-(Real.log (abs ((p j).eval t))-Real.log (abs ((p i).eval t)))/z)≤_
  rw [show Real.log (abs g)-(Real.log (abs ((p j).eval t))-Real.log (abs ((p i).eval t)))/z=
    (z*Real.log (abs g)-(Real.log (abs ((p j).eval t))-Real.log (abs ((p i).eval t))))/z by field_simp <;> ring,abs_div]
  apply (div_le_iff₀ (abs_pos.mpr hz0)).mpr
  exact hA.trans (by nlinarith [mul_le_mul_of_nonneg_left hz1 (show 0≤Real.log m+2/5 by linarith)])

end
end R604
