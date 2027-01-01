module
public import R604.ActualScalarInversePolynomials

@[expose] public section
namespace R604
open Set Filter
open scoped Topology
noncomputable section

def extendedCut (T:Finset ℝ)(S:Set ℝ):Finset ℝ:=insert 0 (insert (sInf S) (insert (sSup S) T))

theorem extendedCut_card (T:Finset ℝ)(S:Set ℝ):(extendedCut T S).card≤T.card+3:=by
  unfold extendedCut
  exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right
    ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right (Finset.card_insert_le _ _) _)) _)

/-- Nearest finite cut or finite endpoint of a connected real set,
with an actual cut-free interval of precisely this radius. It
also covers unbounded intervals and the whole real line. -/
theorem actual_cut_neighborhood (T:Finset ℝ)(S:Set ℝ)(hOrd:OrdConnected S){z:ℝ}(hz:z∈S):
    ∃c∈extendedCut T S,z=c∨
      (0 < |z-c|∧Ioo (z-|z-c|) (z+|z-c|)⊆S∧
       ∀x∈Ioo (z-|z-c|) (z+|z-c|),x∉T):=by
  classical
  let E:=extendedCut T S
  have hE:E.Nonempty:=⟨0,Finset.mem_insert_self _ _⟩
  obtain ⟨c,hc,hMin⟩:=Finset.exists_min_image E (fun c=>|z-c|) hE
  refine ⟨c,hc,?_⟩
  by_cases hEq:z=c
  · exact Or.inl hEq
  · right
    let d:=|z-c|
    have hd:0<d:=abs_pos.mpr (sub_ne_zero.mpr hEq)
    refine ⟨hd,?_,?_⟩
    · intro u hu
      have hBelow: BddBelow S→sInf S<u:=by
        intro hB
        have H:=csInf_le hB hz
        have hd':d≤|z-sInf S|:=hMin _ (by simp [E,extendedCut])
        rw [abs_of_nonneg (sub_nonneg.mpr H)] at hd'
        linarith [hu.1]
      have hAbove:BddAbove S→u<sSup S:=by
        intro hB
        have H:=le_csSup hB hz
        have hd':d≤|z-sSup S|:=hMin _ (by simp [E,extendedCut])
        rw [abs_of_nonpos (sub_nonpos.mpr H)] at hd'
        linarith [hu.2]
      have hL:∃x∈S,x<u:=by
        by_cases hB:BddBelow S
        · exact exists_lt_of_csInf_lt ⟨z,hz⟩ (hBelow hB)
        · exact not_bddBelow_iff.mp hB u
      have hR:∃x∈S,u<x:=by
        by_cases hB:BddAbove S
        · exact exists_lt_of_lt_csSup ⟨z,hz⟩ (hAbove hB)
        · exact not_bddAbove_iff.mp hB u
      obtain ⟨x,hx,hxu⟩:=hL
      obtain ⟨y,hy,huy⟩:=hR
      exact hOrd.out hx hy ⟨hxu.le,huy.le⟩
    · intro u hu huT
      have H:=hMin u (by simp [E,extendedCut,huT])
      have H':|z-u|<d:=abs_lt.mpr ⟨by linarith [hu.2],by linarith [hu.1]⟩
      exact H'.not_ge H

/-- From a finite cut on a bounded domain choose neighboring
cut endpoints, with the original domain endpoints included. -/
theorem actual_cut_interval {a c:ℝ}(T:Finset ℝ){t:ℝ}(ht:t∈Ioo a c)(hNo:t∉T):
    ∃l∈insert a (insert c T),∃r∈insert a (insert c T),
      t∈Ioo l r∧Ioo l r⊆Ioo a c∧∀u∈Ioo l r,u∉T:=by
  classical
  let E:=insert a (insert c T)
  let L:=E.filter (fun u=>u<t)
  let R:=E.filter (fun u=>t<u)
  have hL:L.Nonempty:=⟨a,Finset.mem_filter.mpr ⟨Finset.mem_insert_self _ _,ht.1⟩⟩
  have hR:R.Nonempty:=⟨c,Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_insert_self _ _),ht.2⟩⟩
  let l:=L.max' hL
  let r:=R.min' hR
  have hl:=Finset.mem_filter.mp (Finset.max'_mem L hL)
  have hr:=Finset.mem_filter.mp (Finset.min'_mem R hR)
  have hlA:a≤l:=Finset.le_max' L a (Finset.mem_filter.mpr ⟨Finset.mem_insert_self _ _,ht.1⟩)
  have hrC:r≤c:=Finset.min'_le R c (Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_insert_self _ _),ht.2⟩)
  refine ⟨l,hl.1,r,hr.1,⟨hl.2,hr.2⟩,fun u hu=>⟨hlA.trans_lt hu.1,hu.2.trans_le hrC⟩,?_⟩
  intro u hu huT
  have huE:u∈E:=by simp [E,huT]
  rcases lt_trichotomy u t with H|H|H
  · exact hu.1.not_ge (Finset.le_max' L u (Finset.mem_filter.mpr ⟨huE,H⟩))
  · exact hNo (H ▸ huT)
  · exact hu.2.not_ge (Finset.min'_le R u (Finset.mem_filter.mpr ⟨huE,H⟩))

end
end R604
