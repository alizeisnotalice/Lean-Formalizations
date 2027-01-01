module
public import R604.ActualFlatGridDegreeSharp
public import Mathlib.Analysis.Calculus.LocalExtr.Rolle
public import Mathlib.Data.Finset.Sort

@[expose] public section
namespace R604
open Set Filter MeasureTheory
noncomputable section

def chainZeroSet (a c:ℝ) (h:ℝ→ℝ):Set ℝ:={t∈Ioo a c|h t=0}

/-- Rolle's theorem with the exact count of distinct zeros on an
open fiber. Every adjacent pair produces a distinct zero at the next
order; these are not counted with multiplicity. -/
theorem chainRolle_step {a c:ℝ} {f g w:ℝ→ℝ} (N:ℕ)
    (hw:∀t∈Ioo a c,0<w t)
    (hder:∀t∈Ioo a c,HasDerivAt f (w t*g t) t)
    (hN:(chainZeroSet a c g).encard≤N):
    (chainZeroSet a c f).encard≤N+1:=by
  classical
  by_contra! H
  have H':((N+2:ℕ):ℕ∞)≤(chainZeroSet a c f).encard:=by
    have H0:((N+1:ℕ):ℕ∞)<(chainZeroSet a c f).encard:=by simpa using H
    rw [show ((N+2:ℕ):ℕ∞)=((N+1:ℕ):ℕ∞)+1 by norm_cast]
    exact Order.add_one_le_of_lt H0
  obtain ⟨T,hT,hTC⟩:=exists_subset_encard_eq H'
  have hTF:=finite_of_encard_eq_coe hTC
  let S:=hTF.toFinset
  have hSC:S.card=N+2:=by
    have H0:=hTF.encard_eq_coe_toFinset_card
    rw [hTC] at H0
    exact_mod_cast H0.symm
  let e:=S.orderEmbOfFin hSC
  have he:∀j:Fin (N+2), e j∈chainZeroSet a c f:=fun j=>hT (hTF.mem_toFinset.mp (S.orderEmbOfFin_mem hSC j))
  have hPair:∀i:Fin (N+1),∃t∈Ioo (e i.castSucc) (e i.succ),t∈chainZeroSet a c g:=by
    intro i
    have h1:=he i.castSucc
    have h2:=he i.succ
    have hlt:e i.castSucc<e i.succ:=e.strictMono (Fin.castSucc_lt_succ)
    have hSub:Icc (e i.castSucc) (e i.succ)⊆Ioo a c:=by
      intro t ht
      exact ⟨h1.1.1.trans_le ht.1,ht.2.trans_lt h2.1.2⟩
    have hCont:ContinuousOn f (Icc (e i.castSucc) (e i.succ)):=fun t ht=>
      (hder t (hSub ht)).continuousAt.continuousWithinAt
    obtain ⟨t,ht,h0⟩:=exists_hasDerivAt_eq_zero hlt hCont (h1.2.trans h2.2.symm)
      (fun t ht=>hder t (hSub ⟨ht.1.le,ht.2.le⟩))
    have htJ:=hSub ⟨ht.1.le,ht.2.le⟩
    exact ⟨t,ht,htJ,(mul_eq_zero.mp h0).resolve_left (hw t htJ).ne'⟩
  choose r hr hMem using hPair
  have hMono:StrictMono r:=by
    intro i j hij
    have hLe:i.succ≤j.castSucc:=by
      change i.val+1≤j.val
      exact Nat.succ_le_of_lt hij
    exact (hr i).2.trans_le ((e.monotone hLe).trans (hr j).1.le)
  have Hlower:((N+1:ℕ):ℕ∞)≤(chainZeroSet a c g).encard:=
    (le_encard_iff_exists_fin_injective _ _).mpr ⟨r,hMem,hMono.injective⟩
  have Hbad:((N+1:ℕ):ℕ∞)≤N:=Hlower.trans hN
  exact (Nat.not_succ_le_self N) (by exact_mod_cast Hbad)

/-- Full finite triangular derivative chain: the last column has
no zero and each preceding column has at most the actual remaining
number of derivative levels. -/
theorem actual_chain_zero_count (b:ℕ) {a c:ℝ} (h w:ℕ→ℝ→ℝ)
    (hLast:∀t∈Ioo a c,h b t≠0)
    (hw:∀j<b,∀t∈Ioo a c,0<w j t)
    (hder:∀j<b,∀t∈Ioo a c,HasDerivAt (h j) (w j t*h (j+1) t) t):
    ∀j≤b,(chainZeroSet a c (h j)).encard≤(b-j:ℕ):=by
  induction b generalizing h w with
  | zero=>
    intro j hj
    have hj0:j=0:=Nat.eq_zero_of_le_zero hj
    subst j
    have hE:chainZeroSet a c (h 0)=∅:=by
      apply eq_empty_iff_forall_notMem.mpr
      exact fun t ht=>hLast t ht.1 ht.2
    simp [hE]
  | succ b ih=>
    let H:ℕ→ℝ→ℝ:=fun j=>h (j+1)
    let W:ℕ→ℝ→ℝ:=fun j=>w (j+1)
    have hTail:=ih H W (by exact hLast) (fun j hj t ht=>hw _ (by omega) _ ht)
        (fun j hj t ht=>hder _ (by omega) _ ht)
    intro j hj
    cases j with
    | zero=>
      have hT:(chainZeroSet a c (h 1)).encard≤b:=by simpa [H] using hTail 0 zero_le
      simpa only [Nat.sub_zero,Nat.cast_succ] using chainRolle_step b (hw 0 (by omega)) (hder 0 (by omega)) hT
    | succ j=>
      simpa only [Nat.succ_sub_succ_eq_sub,H] using hTail j (by omega)

end
end R604
