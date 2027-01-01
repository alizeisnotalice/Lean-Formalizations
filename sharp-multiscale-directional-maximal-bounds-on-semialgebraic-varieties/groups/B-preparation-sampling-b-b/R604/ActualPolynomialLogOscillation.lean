module
public import R604.ActualCompetingTerms
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section
namespace R604
open Set Polynomial
noncomputable section

theorem log_distance_difference_le {z:ℂ} {t s d:ℝ} (hd:0<d)
    (hz:d≤‖(t:ℂ)-z‖) (hs:|s-t|≤d/2):
    0<‖(s:ℂ)-z‖ ∧
    |Real.log ‖(s:ℂ)-z‖-Real.log ‖(t:ℂ)-z‖|≤2*|s-t|/d:=by
  let A:=‖(s:ℂ)-z‖
  let B:=‖(t:ℂ)-z‖
  have hAB:|A-B|≤|s-t|:=by
    have H:=abs_norm_sub_norm_le ((s:ℂ)-z) ((t:ℂ)-z)
    rw [show (s:ℂ)-z-((t:ℂ)-z)=((s-t:ℝ):ℂ) by push_cast;ring,Complex.norm_real,Real.norm_eq_abs] at H
    exact H
  have hA:d/2≤A:=by have H: -( |s-t|) ≤ A-B:=(abs_le.mp hAB).1;change d≤B at hz;linarith
  have hB:0<B:=hd.trans_le hz
  have hA0:0<A:=by linarith
  refine ⟨hA0,?_⟩
  change |Real.log A-Real.log B|≤2*|s-t|/d
  have hU:Real.log A-Real.log B≤2*|s-t|/d:=by
    rw [←Real.log_div hA0.ne' hB.ne']
    calc
      Real.log (A/B)≤A/B-1:=Real.log_le_sub_one_of_pos (div_pos hA0 hB)
      _=(A-B)/B:=by field_simp
      _≤|s-t|/B:=div_le_div_of_nonneg_right (abs_le.mp hAB).2 hB.le
      _≤|s-t|/d:=div_le_div_of_nonneg_left (abs_nonneg _) hd hz
      _≤2*|s-t|/d:=div_le_div_of_nonneg_right (by have := abs_nonneg (s-t); linarith) hd.le
  have hL:Real.log B-Real.log A≤2*|s-t|/d:=by
    rw [←Real.log_div hB.ne' hA0.ne']
    calc
      Real.log (B/A)≤B/A-1:=Real.log_le_sub_one_of_pos (div_pos hB hA0)
      _=(B-A)/A:=by field_simp
      _≤|s-t|/A:=div_le_div_of_nonneg_right (by have H: -( |s-t|) ≤ A-B:=(abs_le.mp hAB).1;linarith) hA0.le
      _≤|s-t|/(d/2):=div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) hA
      _=2*|s-t|/d:=by ring
  exact abs_le.mpr ⟨by linarith,hU⟩

/-- Actual complex polynomial factorization controls the logarithmic
oscillation of every nonzero real coefficient polynomial, on a ball
separated from the real parts of all complex roots. -/
theorem polynomial_log_oscillation {p:Polynomial ℝ} (hp:p≠0) {M:ℕ} (hDeg:p.natDegree≤M)
    {t s d:ℝ} (hd:0<d)
    (hz:∀z∈(p.map Complex.ofRealHom).roots,d≤|t-z.re|)
    (hs:|s-t|≤d/(10*((M:ℝ)+1))):
    p.eval t≠0∧p.eval s≠0∧
    abs (Real.log (abs (p.eval s))-Real.log (abs (p.eval t))) ≤ 1/5:=by
  let q:=p.map Complex.ofRealHom
  have hq:q≠0:=Polynomial.map_ne_zero hp
  have hqDeg:q.natDegree=p.natDegree:=natDegree_map_eq_of_injective (f:=Complex.ofRealHom) Complex.ofReal_injective p
  have hM0:0≤(M:ℝ):=by positivity
  have hM1:0<(M:ℝ)+1:=by positivity
  have hsmall:|s-t|≤d/2:=hs.trans (div_le_div_of_nonneg_left hd.le (by norm_num) (by linarith))
  have hDist:∀z∈q.roots,d≤‖(t:ℂ)-z‖:=by
    intro z h
    have H:=Complex.abs_re_le_norm ((t:ℂ)-z)
    simpa using (hz z h).trans (by simpa using H)
  have hFac:∀z∈q.roots,
      0<‖(s:ℂ)-z‖∧ |Real.log ‖(s:ℂ)-z‖-Real.log ‖(t:ℂ)-z‖|≤2*|s-t|/d:=
    fun z hz=>log_distance_difference_le hd (hDist z hz) hsmall
  have hFact:=IsAlgClosed.splits q
  have hVal (u:ℝ)(hu:∀z∈q.roots,0<‖(u:ℂ)-z‖):
      p.eval u≠0∧ Real.log (abs (p.eval u)) =
        Real.log ‖q.leadingCoeff‖+(q.roots.map (fun z=>Real.log ‖(u:ℂ)-z‖)).sum:=by
    have hE:q.eval (u:ℂ)=((p.eval u:ℝ):ℂ):=by exact Polynomial.eval_map_apply Complex.ofRealHom u
    have hN: |p.eval u| = ‖q.leadingCoeff‖*(q.roots.map (fun z=>‖(u:ℂ)-z‖)).prod:=by
      rw [←Real.norm_eq_abs,←Complex.norm_real,←hE,hFact.eval_eq_prod_roots,norm_mul,Multiset.norm_prod_map]
    have hLC:0<‖q.leadingCoeff‖:=norm_pos_iff.mpr (leadingCoeff_ne_zero.mpr hq)
    have hProd:0<(q.roots.map (fun z=>‖(u:ℂ)-z‖)).prod:=by
      apply Multiset.prod_pos
      intro y hy
      obtain ⟨z,hz,rfl⟩:=Multiset.mem_map.mp hy
      exact hu z hz
    refine ⟨abs_pos.mp (hN ▸ mul_pos hLC hProd),?_⟩
    rw [hN,Real.log_mul hLC.ne' hProd.ne',Real.log_multiset_prod (fun y hy=>?_)]
    · simp [Multiset.map_map,Function.comp_def]
    · obtain ⟨z,hz,rfl⟩:=Multiset.mem_map.mp hy
      exact (hu z hz).ne'
  obtain ⟨ht,hLt⟩:=hVal t (fun z hz=>hd.trans_le (hDist z hz))
  obtain ⟨hs0,hLs⟩:=hVal s (fun z hz=>(hFac z hz).1)
  refine ⟨ht,hs0,?_⟩
  rw [hLt,hLs]
  rw [show Real.log ‖q.leadingCoeff‖+(q.roots.map (fun z=>Real.log ‖(s:ℂ)-z‖)).sum-
      (Real.log ‖q.leadingCoeff‖+(q.roots.map (fun z=>Real.log ‖(t:ℂ)-z‖)).sum)=
      (q.roots.map (fun z=>Real.log ‖(s:ℂ)-z‖-Real.log ‖(t:ℂ)-z‖)).sum by
       rw [Multiset.sum_map_sub];ring]
  have Hsum:∀r:Multiset ℂ,r⊆q.roots→
      |(r.map (fun z=>Real.log ‖(s:ℂ)-z‖-Real.log ‖(t:ℂ)-z‖)).sum|≤(r.card:ℝ)*(2*|s-t|/d):=by
    intro r
    induction r using Multiset.induction_on with
    | empty=>simp
    | cons z r ih=>
      intro hsub
      have H:|Real.log ‖(s:ℂ)-z‖-Real.log ‖(t:ℂ)-z‖|≤2*|s-t|/d:=(hFac z (hsub (Multiset.mem_cons_self _ _))).2
      have H':=ih (fun w hw=>hsub (Multiset.mem_cons_of_mem hw))
      rw [Multiset.map_cons,Multiset.sum_cons,Multiset.card_cons,Nat.cast_add,Nat.cast_one]
      linarith [abs_add_le (Real.log ‖(s:ℂ)-z‖-Real.log ‖(t:ℂ)-z‖) ((r.map (fun z=>Real.log ‖(s:ℂ)-z‖-Real.log ‖(t:ℂ)-z‖)).sum)]
  apply (Hsum q.roots (by intro z hz;exact hz)).trans
  have hc:q.roots.card≤M:=by rw [←hFact.natDegree_eq_card_roots,hqDeg];exact hDeg
  have Hc:(q.roots.card:ℝ)≤M:=by exact_mod_cast hc
  have Hratio:2*|s-t|/d≤1/(5*((M:ℝ)+1)):=by
    apply (div_le_iff₀ hd).2
    calc 2*|s-t|≤2*(d/(10*((M:ℝ)+1))):=mul_le_mul_of_nonneg_left hs (by norm_num)
         _=(1/(5*((M:ℝ)+1)))*d:=by field_simp <;> ring
  calc
    _≤(M:ℝ)*(1/(5*((M:ℝ)+1))):=mul_le_mul Hc Hratio (by positivity) (by positivity)
    _≤1/5:=by apply (le_div_iff₀ (by norm_num : 0<(5:ℝ))).mpr;field_simp;linarith

end
end R604
