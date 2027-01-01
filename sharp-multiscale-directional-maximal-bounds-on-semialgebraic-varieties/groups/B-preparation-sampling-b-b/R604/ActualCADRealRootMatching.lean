module
public import R604.ActualCADJointRootMatching

@[expose] public section
namespace R604
open Polynomial Set Filter
open scoped Classical Topology ComplexConjugate
noncomputable section

theorem complex_real_poly_conj_root (p:ℝ[X])(z:ℂ)
    (hz:(p.map (algebraMap ℝ ℂ)).IsRoot z):
    (p.map (algebraMap ℝ ℂ)).IsRoot (conj z):=by
  let P:=p.map (algebraMap ℝ ℂ)
  have hMap:P.map (starRingEnd ℂ)=P:=by
    ext k
    simp [P,Polynomial.coeff_map,Complex.conj_ofReal]
  have H:=Polynomial.eval_map_apply (starRingEnd ℂ) z (p:=P)
  rw [hMap] at H
  rw [Polynomial.IsRoot.def] at hz ⊢
  change P.eval z=0 at hz
  rw [hz,map_zero] at H
  exact H

theorem complex_abs_im_sub_le_dist (z w:ℂ):abs (z.im-w.im)≤dist z w:=by
  simpa only [Complex.sub_im,dist_eq_norm] using Complex.abs_im_le_norm (z-w)

theorem complex_abs_re_sub_le_dist (z w:ℂ):abs (z.re-w.re)≤dist z w:=by
  simpa only [Complex.sub_re,dist_eq_norm] using Complex.abs_re_le_norm (z-w)

theorem matched_roster_realness {d:ℕ}(q:ℝ[X])(hq:q≠0)
    (u v:Fin d→ℂ)(Z:Finset ℂ)(ε:ℝ)(hε:0<ε)
    (hv:ComplexRootRoster (q.map (algebraMap ℝ ℂ)) v)
    (hu:∀i,u i∈Z)(hClose:∀i,dist (u i) (v i)<ε)
    (hSep:∀z∈Z,∀w∈Z,z≠w→2*ε<dist z w)
    (hIm:∀z∈Z,z.im≠0→2*ε<abs z.im)
    (hEq:∀i j,u i=u j↔v i=v j):
    ∀i,(u i).im=0↔(v i).im=0:=by
  intro i
  constructor
  · intro hReal
    have hRi:(q.map (algebraMap ℝ ℂ)).IsRoot (v i):=complexRootRoster_isRoot hv i
    have hRj:=complex_real_poly_conj_root q _ hRi
    have hq0:(q.map (algebraMap ℝ ℂ))≠0:=(Polynomial.map_ne_zero_iff (algebraMap ℝ ℂ).injective).mpr hq
    have hm:conj (v i)∈(q.map (algebraMap ℝ ℂ)).roots:=
      (Polynomial.mem_roots hq0).mpr hRj
    rw [complexRootRoster_roots hv hq0] at hm
    obtain ⟨j,hj⟩:=(rosterMultiset_mem v _).mp hm
    have hUconj:conj (u i)=u i:=Complex.conj_eq_iff_im.mpr hReal
    have hClose':dist (u i) (v j)<ε:=by
      rw [hj,←hUconj,Complex.dist_conj_conj]
      exact hClose i
    have hSame:u i=u j:=by
      by_contra H
      have hs:=hSep _ (hu i) _ (hu j) H
      have ht:=dist_triangle (u i) (v j) (u j)
      rw [dist_comm (v j) (u j)] at ht
      linarith [hClose j]
    have hV: v i=v j:=(hEq i j).mp hSame
    rw [hj] at hV
    exact Complex.conj_eq_iff_im.mp hV.symm
  · intro hReal
    by_contra H
    have hs:=hIm _ (hu i) H
    have Hn:=complex_abs_im_sub_le_dist (u i) (v i)
    rw [hReal,sub_zero] at Hn
    linarith [hClose i]

theorem separated_real_roster_order {I J:Type*}(u v:I→ℂ)(a b:J→ℂ)
    (Z:Finset ℂ)(ε:ℝ)
    (hU:∀i,u i∈Z)(hA:∀j,a j∈Z)
    (hSep:∀z∈Z,∀w∈Z,z≠w→2*ε<dist z w)
    (hv:∀i,dist (u i) (v i)<ε)(hb:∀j,dist (a j) (b j)<ε)
    (he:∀i j,u i=a j↔v i=b j)
    (i:I)(j:J)(hi:(u i).im=0)(hj:(a j).im=0):
    (u i).re < (a j).re ↔ (v i).re < (b j).re:=by
  have HA:abs ((u i).re-(v i).re)<ε:=(complex_abs_re_sub_le_dist _ _).trans_lt (hv i)
  have HB:abs ((a j).re-(b j).re)<ε:=(complex_abs_re_sub_le_dist _ _).trans_lt (hb j)
  rw [abs_lt] at HA HB
  have Hreal:(u i).im=(a j).im:=hi.trans hj.symm
  have Hdiff: (u i)≠(a j)→2*ε<abs ((u i).re-(a j).re):=by
    intro H
    have hs:=hSep _ (hU i) _ (hA j) H
    rw [Complex.dist_of_im_eq Hreal,Real.dist_eq] at hs
    exact hs
  constructor
  · intro H
    have hne:u i≠a j:=fun h=>by rw [h] at H;exact (lt_irrefl _ H)
    have hL:=Hdiff hne
    rw [abs_of_neg (sub_neg.mpr H)] at hL
    linarith [HA.1,HA.2,HB.1,HB.2]
  · intro H
    rcases lt_trichotomy (u i).re (a j).re with H'|H'|H'
    · exact H'
    · have Hz:u i=a j:=Complex.ext H' Hreal
      have Hv: v i=b j:=(he i j).mp Hz
      rw [Hv] at H
      exact False.elim (lt_irrefl _ H)
    · have hne:u i≠a j:=fun h=>by rw [h] at H';exact (lt_irrefl _ H')
      have hL:=Hdiff hne
      rw [abs_of_pos (sub_pos.mpr H')] at hL
      linarith [HA.1,HA.2,HB.1,HB.2]

end
end R604
