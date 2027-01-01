module
public import R604.ActualFiniteBandOscillation
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

@[expose] public section
namespace R604
open Set Polynomial
noncomputable section

/-- Actual local polynomial-root logarithmic derivative bound on a
monotone relative-derivative piece.  This proves the analytic estimate
from Lemma 5.1 after the (separately needed) algebraic preparation. -/
theorem actual_root_log_derivative {m M:ℕ} (p:Fin m→Polynomial ℝ)
    (hDeg:∀i,(p i).natDegree≤M) {t d:ℝ} (hd:0<d)
    (hz:∀i,∀z∈((p i).map Complex.ofRealHom).roots,d≤|t-z.re|)
    (hne:∃i,p i≠0) (g g':ℝ→ℝ)
    (hDer:∀u∈Icc (t-d/(10*((M:ℝ)+1))) (t+d/(10*((M:ℝ)+1))),HasDerivAt g (g' u) u)
    (hg0:∀u∈Icc (t-d/(10*((M:ℝ)+1))) (t+d/(10*((M:ℝ)+1))),g u≠0)
    (hEq:∀u∈Icc (t-d/(10*((M:ℝ)+1))) (t+d/(10*((M:ℝ)+1))),∑i,(p i).eval u*g u^i.val=0)
    (hMon:MonotoneOn (fun u=>|g' u/g u|) (Icc (t-d/(10*((M:ℝ)+1))) (t+d/(10*((M:ℝ)+1))))∨
          AntitoneOn (fun u=>|g' u/g u|) (Icc (t-d/(10*((M:ℝ)+1))) (t+d/(10*((M:ℝ)+1))))):
    |g' t/g t|≤20*((M:ℝ)+1)*(m:ℝ)^3/d:=by
  let r:=d/(10*((M:ℝ)+1))
  let I:=Icc (t-r) (t+r)
  let F:=fun u=>Real.log (g u)
  have hr:0<r:=by unfold r;positivity
  have ht:t∈I:=⟨by linarith,by linarith⟩
  have hFd:∀u∈I,HasDerivAt F (g' u/g u) u:=fun u hu=>(hDer u hu).log (hg0 u hu)
  have hFc:ContinuousOn F I:=fun u hu=>(hFd u hu).continuousAt.continuousWithinAt
  have hSub:∀u∈I,|u-t|≤r:=by
    intro u hu
    exact abs_le.mpr ⟨by dsimp [I] at hu;linarith [hu.1],by dsimp [I] at hu;linarith [hu.2]⟩
  have hOsc:∀a b:ℝ,a≤b→Icc a b⊆I→
      |F b-F a|≤2*(Real.log m+2/5)*(m:ℝ)^2:=by
    intro a b hab hI
    have H:=actual_root_log_oscillation p hDeg hd hz hne g hab
      (fun u hu=>hSub u (hI hu))
      (fun u hu=>(hDer u (hI hu)).continuousAt.continuousWithinAt)
      (fun u hu=>hg0 u (hI hu)) (fun u hu=>hEq u (hI hu))
    simpa only [F,Real.log_abs] using H
  have hBound:|g' t/g t|≤(2*(Real.log m+2/5)*(m:ℝ)^2)/r:=by
    rcases hMon with hMono|hAnti
    · have hI:Icc t (t+r)⊆I:=by intro u hu;exact ⟨by linarith [hu.1],hu.2⟩
      obtain ⟨x,hx,hxD⟩:=exists_deriv_eq_slope F (show t<t+r by linarith) (hFc.mono hI)
        (fun u hu=>(hFd u (hI ⟨hu.1.le,hu.2.le⟩)).differentiableAt.differentiableWithinAt)
      have hxI:=hI (show x∈Icc t (t+r) from ⟨hx.1.le,hx.2.le⟩)
      have H:=hMono ht hxI hx.1.le
      change |g' t/g t|≤|g' x/g x| at H
      rw [←(hFd x hxI).deriv,hxD,show (t+r)-t=r by ring] at H
      simp only [abs_div,abs_of_pos hr] at H
      rw [abs_div]
      exact H.trans (div_le_div_of_nonneg_right (hOsc t (t+r) (by linarith) hI) hr.le)
    · have hI:Icc (t-r) t⊆I:=by intro u hu;exact ⟨hu.1,by linarith [hu.2]⟩
      obtain ⟨x,hx,hxD⟩:=exists_deriv_eq_slope F (show t-r<t by linarith) (hFc.mono hI)
        (fun u hu=>(hFd u (hI ⟨hu.1.le,hu.2.le⟩)).differentiableAt.differentiableWithinAt)
      have hxI:=hI (show x∈Icc (t-r) t from ⟨hx.1.le,hx.2.le⟩)
      have H:=hAnti hxI ht hx.2.le
      change |g' t/g t|≤|g' x/g x| at H
      rw [←(hFd x hxI).deriv,hxD,show t-(t-r)=r by ring] at H
      simp only [abs_div,abs_of_pos hr] at H
      rw [abs_div]
      exact H.trans (div_le_div_of_nonneg_right (hOsc (t-r) t (by linarith) hI) hr.le)
  have hm:0<(m:ℝ):=by obtain ⟨i,hi⟩:=hne;exact_mod_cast Nat.zero_lt_of_lt i.isLt
  have hlog:=Real.log_le_sub_one_of_pos hm
  have hM:0<(M:ℝ)+1:=by positivity
  calc
    _≤(2*(Real.log m+2/5)*(m:ℝ)^2)/r:=hBound
    _≤(2*(m:ℝ)*(m:ℝ)^2)/r:=div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)) hr.le
    _=20*((M:ℝ)+1)*(m:ℝ)^3/d:=by unfold r;field_simp <;> ring

end
end R604
