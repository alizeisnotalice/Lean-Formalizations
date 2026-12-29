module
public import R532.ActualWWCoarseShadeCard
public import R532.ActualWWNiceIncidenceRefinement

@[expose] public section
namespace R532.OS29
open Set Finset
open scoped Classical Topology BigOperators
noncomputable section
set_option maxHeartbeats 6000000

/-- Actual coarser incidence configuration in a fixed near-parallel
parent, with exactly the common profile's coarse shade cardinality.
A chosen coarse label retains a uniformly positive fraction of its
true original fine leaves. All original point KT and coarse row
bounds are transported on the same selected family. -/
theorem ww_actual_near_parallel_coarse {m N M:ℕ}{s A C t K β Γ ρ β₀ B L:ℝ}
    {D:NiceConfig (m*N) s A C M}(H:WWUniformGridShade D){b:ℕ}(hb:b ≤ N)
    (hC:0 ≤ C)(hβ:0 ≤ β)(hΓ:0 ≤ Γ)(hβ₀:0 ≤ β₀)(hβ₀₁:β₀ ≤ 1)(hB:0 ≤ B)(hL:0 ≤ L)
    (hMass:(M:ℝ) ≤ L*wwLeafProduct H.g N)
    (hKT:wwPointKT (delta (m*N)) t K D.P)
    (hRow:∀p∈D.P,wwRowCoarse ρ (delta (m*N)) β₀ B (D.rows p))
    (hGamma:∀p∈H.P,∀a r:ℝ,delta (m*b) ≤ r → r ≤ 1 →
      (((wwNodeSet (2^m) (H.S p) (N-b)).filter (fun i:ℕ=>|delta (m*b)*(i:ℝ)-a| ≤ r)).card:ℝ) ≤ Γ*(r/delta (m*b))^β)
    (q:GridPoint)(hq:q∈H.P.image (coarseLabel (m*b))):
    let n:=m*(N-b)
    let l:=m*b
    let R:=pointFiber l H.P q
    let f:=localTube n l q
    ∃E:NiceConfig l 0 1 (C+2) (H.coarseCard b),
      E.P=R.image (localLabel l) ∧ E.P.card=R.card ∧ E.U=E.used ∧
      wwPointKT (delta l) t K E.P ∧
      (∀p∈E.P,wwRowKT (delta l) β Γ (E.rows p)) ∧
      (∀p∈E.P,wwRowCoarse (max ρ (delta l)) (delta l) β₀ (2*B*L) (E.rows p)) ∧
      ∀p∈R,E.rows (localLabel l p)⊆(H.rows p).image f ∧
        ∀T∈E.rows (localLabel l p),
          (wwLeafProduct H.g (N-b):ℝ) ≤ (2*(C+2)+1)*(((H.rows p).filter (fun U=>f U=T)).card:ℝ):=by
  intro n l R f
  have he:m*N=n+l:=by dsimp[n,l];rw[←Nat.mul_add];congr;omega
  have hkEq:m*N=l+n:=he.trans (Nat.add_comm _ _)
  have hR:∀p∈R,p∈H.P∧coarseLabel l p=q:=by intro p hp;exact Finset.mem_filter.mp hp
  have hRpos:R.Nonempty:=by
    obtain ⟨p,hp,he⟩:=Finset.mem_image.mp hq
    exact ⟨p,Finset.mem_filter.mpr ⟨hp,he⟩⟩
  have hf:∀p∈R,∀T∈H.rows p,(f T).1=(coarseLabel n T).1:=by intros;rfl
  have hInc:∀p∈R,∀T∈H.rows p,incidence (delta l) (C+2) (localLabel l p) (f T) ∧ |gridX (delta l) (f T)| ≤ 1:=by
    intro p hp T hT
    obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hT
    have H':=D.row_inc p (H.P_sub (hR p hp).1) (H.F p i) (H.F_mem p (hR p hp).1 i hi)
    have hI:incidence (delta (n+l)) C p (H.F p i):=by rw[←he];exact H'.1
    have hS:|gridX (delta (n+l)) (H.F p i)| ≤ 1:=by rw[←he];exact H'.2
    have hLocal:=localTube_incidence n l hI
    rw[(hR p hp).2] at hLocal
    exact ⟨hLocal,localTube_slope_bound n l q hS⟩
  have hEx:∀p∈R,∃W⊆(H.rows p).image f,W.Nonempty∧W.card=H.coarseCard b∧
      Set.InjOn Prod.fst (↑W:Set TubeLabel) ∧
      W.image Prod.fst=(wwNodeSet (2^m) (H.S p) (N-b)).image (fun i:ℕ=>H.q p*gridBase l+(i:ℤ)) ∧
      ∀T∈W,(wwLeafProduct H.g (N-b):ℝ) ≤ (2*(C+2)+1)*(((H.rows p).filter (fun U=>f U=T)).card:ℝ):=by
    intro p hp
    obtain ⟨W,hW,hPos,hCard,hInj,hProj,hFib⟩:=ww_actual_coarse_profile_representatives H (hR p hp).1 hb
      (show 0 ≤ C+2 by linarith) (localLabel l p) f (hf p hp) (fun T hT=>(hInc p hp T hT).1)
    rw[H.coarse_card (hR p hp).1 hb] at hCard
    exact ⟨W,hW,hPos,hCard,hInj,hProj,hFib⟩
  let W:=fun p:GridPoint=>if hp:p∈R then (hEx p hp).choose else ∅
  have hW:∀p∈R,W p⊆(H.rows p).image f∧(W p).Nonempty∧(W p).card=H.coarseCard b∧
      Set.InjOn Prod.fst (↑(W p):Set TubeLabel) ∧
      (W p).image Prod.fst=(wwNodeSet (2^m) (H.S p) (N-b)).image (fun i:ℕ=>H.q p*gridBase l+(i:ℤ)) ∧
      ∀T∈W p,(wwLeafProduct H.g (N-b):ℝ) ≤ (2*(C+2)+1)*(((H.rows p).filter (fun U=>f U=T)).card:ℝ):=by
    intro p hp
    dsimp[W];rw[dif_pos hp];exact (hEx p hp).choose_spec
  let P':=R.image (localLabel l)
  have hInj:Set.InjOn (localLabel l) (↑R:Set GridPoint):=fun p hp p' hp' he=>
    localLabel_injective ((hR p hp).2.trans (hR p' hp').2.symm) he
  let orig:=fun p:GridPoint=>if hp:p∈P' then (Finset.mem_image.mp hp).choose else 0
  have hOrig:∀p∈P',orig p∈R∧localLabel l (orig p)=p:=by
    intro p hp;dsimp[orig];rw[dif_pos hp];exact (Finset.mem_image.mp hp).choose_spec
  have hInv:∀p∈R,orig (localLabel l p)=p:=by
    intro p hp;have H':=hOrig _ (Finset.mem_image_of_mem _ hp)
    exact hInj H'.1 hp H'.2
  let V:=fun p=>W (orig p)
  let E:NiceConfig l 0 1 (C+2) (H.coarseCard b):=
    {P:=P',U:=P'.biUnion V,rows:=V,P_pos:=hRpos.image _,P_box:=by
      intro p hp;obtain ⟨r,hr,rfl⟩:=Finset.mem_image.mp hp;exact localLabel_box l r
     row_sub:=fun p hp T hT=>Finset.mem_biUnion.mpr ⟨p,hp,hT⟩
     row_card:=fun p hp=>(hW (orig p) (hOrig p hp).1).2.2.1
     row_nc:=by intro p hp a r hr;rw[Real.rpow_zero,one_mul,one_mul];exact_mod_cast Finset.card_filter_le _ _
     row_inc:=by
       intro p hp T hT
       have H':=(hW (orig p) (hOrig p hp).1).1 hT
       obtain ⟨U,hU,rfl⟩:=Finset.mem_image.mp H'
       have hI:=hInc (orig p) (hOrig p hp).1 U hU
       rw[(hOrig p hp).2] at hI
       exact hI}
  refine ⟨E,rfl,Finset.card_image_of_injOn hInj,rfl,?_,?_,?_,?_⟩
  · change wwPointKT (delta l) t K P'
    apply wwPointKT_local n l q R (fun p hp=>(hR p hp).2)
    rw[←he]
    exact wwPointKT_subset hKT (fun p hp=>H.P_sub (hR p hp).1)
  · intro p hp
    let z:=orig p
    have hz:z∈R:=(hOrig p hp).1
    exact ww_actual_coarse_shade_KT H (hR z hz).1 hb hβ hΓ (W z)
      (hW z hz).2.2.2.2.1 (hW z hz).2.2.2.1 (hGamma z (hR z hz).1)
  · intro p hp
    let z:=orig p
    have hz:z∈R:=(hOrig p hp).1
    have hM':(M:ℝ) ≤ L*(wwLeafProduct H.g (N-b):ℝ)*(W z).card:=by
      rw[(hW z hz).2.2.1,show L*(wwLeafProduct H.g (N-b):ℝ)*(H.coarseCard b:ℝ)=L*↑(H.coarseCard b*wwLeafProduct H.g (N-b)) by push_cast;ring,
        ←H.coarse_mass hb]
      exact hMass
    exact ww_actual_coarse_shade_relative H (hR z hz).1 hb hβ₀ hβ₀₁ hB hL (W z)
      (hW z hz).2.2.2.2.1 (hW z hz).2.2.2.1 hM' (hRow z (H.P_sub (hR z hz).1))
  · intro p hp
    change W (orig (localLabel l p))⊆(H.rows p).image f ∧ ∀T∈W (orig (localLabel l p)), _
    rw[hInv p hp]
    exact ⟨(hW p hp).1,(hW p hp).2.2.2.2.2⟩

end
end R532.OS29
