module
public import R604.ActualOrderedMarker
public import Mathlib.Data.Set.Card.Arithmetic

@[expose] public section
namespace R604
open Set MeasureTheory Filter FourierTransform
open scoped ENNReal InnerProductSpace FourierTransform
noncomputable section

theorem actualFiberMarkers_uniform_count_ae {n s:ℕ} {a c:ℝ}(D:Fin s→FiberChainData n a c)(hac:a<c):
    ∀ᵐξ:Ambient n∂volume,(actualFiberMarkers D ξ).encard≤((s*(n+1)^2:ℕ):ℕ∞):=by
  have hRoots:∀ᵐξ:Ambient n∂volume,∀i:Fin s,∀j≤(D i).b,
    (chainZeroSet a c (fun t=>⟪ξ,chainExtended (D i) j t⟫_ℝ)).encard≤((D i).b-j:ℕ):=by
    apply ae_all_iff.mpr
    intro i
    obtain ⟨V,hV⟩:=chainExtended_last (D i)
    have hVne:V≠0:=by
      intro h0
      have hp:=chainExtended_pivot (D i) hac (D i).b le_rfl (t:=a) ⟨le_rfl,hac.le⟩
      rw [hV a,h0] at hp
      have H:|(D i).sign (D i).b|=1:=(D i).sign_unit (D i).b le_rfl
      have hS:(D i).sign (D i).b=0:=hp.symm
      simp [hS] at H
    exact fiber_vector_zero_count (D i).b (chainExtended (D i)) (D i).w hVne (fun t _=>hV t)
      (D i).weight_pos (fun j hj t ht=>chainExtended_derivative (D i) hac j hj ht)
  filter_upwards [hRoots] with ξ hξ
  let S:=fun p:Fin s×Fin (n+1)=>if p.2.val≤(D p.1).b then
      chainZeroSet a c (fun t=>⟪ξ,chainExtended (D p.1) p.2.val t⟫_ℝ) else ∅
  have hS:∀p:Fin s×Fin (n+1),(S p).encard≤((n+1:ℕ):ℕ∞):=by
    intro p
    unfold S
    split
    · rename_i h
      exact (hξ p.1 p.2.val h).trans (by exact_mod_cast (show (D p.1).b-p.2.val≤n+1 by have H:=(D p.1).length_lt_dim hac;omega))
    · simp
  have H:actualFiberMarkers D ξ⊆⋃p:Fin s×Fin (n+1),S p:=by
    intro t ht
    obtain ⟨hT,i,j,hj,hz⟩:=ht
    have H1:j≤(D i).b:=hj.trans (min_le_left _ _)
    have hJ:j<n+1:=by have H:=(D i).length_lt_dim hac;omega
    apply mem_iUnion.mpr
    refine ⟨(i,⟨j,hJ⟩),?_⟩
    simpa [S,H1,chainZeroSet,hz] using hT
  apply (encard_mono H).trans
  apply (Set.encard_iUnion_le_of_fintype S).trans
  calc
    _≤∑p:Fin s×Fin (n+1),((n+1:ℕ):ℕ∞):=Finset.sum_le_sum (fun p _=>hS p)
    _=_:=by simp [nsmul_eq_mul,pow_two,Nat.cast_mul,mul_assoc];ring

theorem orderedMarkerHeight_all {n s:ℕ}{a c:ℝ}(D:Fin s→FiberChainData n a c)(ξ:Ambient n)
    (hac:a<c)(B:ℕ)(hFin:(actualFiberMarkers D ξ).Finite)
    (hCard:hFin.toFinset.card≤B):
    actualFiberMarkers D ξ={u|∃i:Fin B,orderedMarkerHeight D ξ (i.val+1)<c∧
      orderedMarkerHeight D ξ (i.val+1)=u}:=by
  ext u
  constructor
  · intro hu
    by_contra H
    have hn:∀j:ℕ,j<B→ orderedMarkerHeight D ξ (j+1)≠u:=by
      intro j hj he
      exact H ⟨⟨j,hj⟩,by rw [he];exact hu.1.2,he⟩
    have hL:∀j≤B,orderedMarkerHeight D ξ j<u:=by
      intro j
      induction j with
      | zero=>intro _;exact hu.1.1
      | succ j ih=>
        intro hj
        have hPrev:=ih (by omega)
        have H0:nextMarkerHeight D ξ (orderedMarkerHeight D ξ j)≤u:=
          (nextMarkerHeight_finite D ξ hFin (orderedMarkerHeight_le_sentinel D ξ hac j)).2 u
            (mem_insert_of_mem _ ⟨hu,hPrev⟩)
        exact lt_of_le_of_ne H0 (hn j (by omega))
    let v:=fun i:Fin B=>orderedMarkerHeight D ξ (i.val+1)
    have hV:∀i:Fin B,v i∈actualFiberMarkers D ξ:=fun i=>
      (orderedMarkerHeight_actual D ξ hac hFin i.val ((hL (i.val+1) (by have H:=i.isLt;omega)).trans hu.1.2)).1
    have hInj:Function.Injective v:=by
      intro i j h
      apply Fin.ext
      rcases lt_trichotomy i.val j.val with hlt|he|hlt
      · have h1:orderedMarkerHeight D ξ (i.val+1)≤orderedMarkerHeight D ξ j.val:=orderedMarkerHeight_mono D ξ hac (by omega)
        have h2:orderedMarkerHeight D ξ j.val<orderedMarkerHeight D ξ (j.val+1):=
          (orderedMarkerHeight_actual D ξ hac hFin j.val ((hL (j.val+1) (by have H:=j.isLt;omega)).trans hu.1.2)).2
        exact ((h1.trans_lt h2).ne h).elim
      · exact he
      · have h1:orderedMarkerHeight D ξ (j.val+1)≤orderedMarkerHeight D ξ i.val:=orderedMarkerHeight_mono D ξ hac (by omega)
        have h2:orderedMarkerHeight D ξ i.val<orderedMarkerHeight D ξ (i.val+1):=
          (orderedMarkerHeight_actual D ξ hac hFin i.val ((hL (i.val+1) (by have H:=i.isLt;omega)).trans hu.1.2)).2
        exact ((h1.trans_lt h2).ne h.symm).elim
    let E:=Finset.univ.image v
    have hE:E.card=B:=by simp [E,Finset.card_image_of_injective _ hInj]
    have hSub:E⊆hFin.toFinset:=by
      intro y hy
      obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp hy
      exact hFin.mem_toFinset.mpr (hV i)
    have huE:u∉E:=by
      intro h
      obtain ⟨i,_,hi⟩:=Finset.mem_image.mp h
      exact hn i.val i.isLt hi
    have hAll:insert u E⊆hFin.toFinset:=Finset.insert_subset_iff.mpr ⟨hFin.mem_toFinset.mpr hu,hSub⟩
    have hC:=Finset.card_le_card hAll
    rw [Finset.card_insert_of_notMem huE,hE] at hC
    omega
  · rintro ⟨i,hi,rfl⟩
    exact (orderedMarkerHeight_actual D ξ hac hFin i.val hi).1

theorem orderedMarkerHeight_roster_ae {n s:ℕ}{a c:ℝ}(D:Fin s→FiberChainData n a c)(hac:a<c):
    ∀ᵐξ:Ambient n∂volume,actualFiberMarkers D ξ={u|∃i:Fin (s*(n+1)^2),
      orderedMarkerHeight D ξ (i.val+1)<c∧orderedMarkerHeight D ξ (i.val+1)=u}:=by
  filter_upwards [actualFiberMarkers_uniform_count_ae D hac] with ξ h
  let hF:=finite_of_encard_le_coe h
  apply orderedMarkerHeight_all D ξ hac _ hF
  have H:((hF.toFinset.card:ℕ):ℕ∞)≤((s*(n+1)^2:ℕ):ℕ∞):=by rwa [hF.encard_eq_coe_toFinset_card] at h
  exact_mod_cast H

end
end R604
