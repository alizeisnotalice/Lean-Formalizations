module
public import R532.OS29.ScaleNice

@[expose] public section
namespace R532.OS29
open Set Finset Filter
open scoped Classical BigOperators Topology
noncomputable section
set_option maxHeartbeats 2900000

def localCoarsePool (m:ℕ)(U V:Finset TubeLabel):Finset TubeLabel:=
    U.filter fun T=>coarseLabel m T∈V

theorem localCoarsePool_count (m:ℕ)(U V:Finset TubeLabel)(hV:V⊆U.image (coarseLabel m)):
    (localCoarsePool m U V).card=∑T∈V,(tubeFiber m U T).card:=by
  have he:((localCoarsePool m U V).image (coarseLabel m))=V:=by
    ext T; simp only [Finset.mem_image,localCoarsePool,Finset.mem_filter]
    constructor
    · rintro ⟨t,⟨ht,ht'⟩,rfl⟩; exact ht'
    · intro hT
      obtain ⟨t,ht,he⟩:=Finset.mem_image.mp (hV hT)
      exact ⟨t,⟨ht,he.symm ▸ hT⟩,he⟩
  rw [Finset.card_eq_sum_card_image (coarseLabel m) _,he]
  apply Finset.sum_congr rfl
  intro T hT
  have ee:(localCoarsePool m U V).filter (fun t=>coarseLabel m t=T)=tubeFiber m U T:=by
    ext t; simp only [localCoarsePool,tubeFiber,Finset.mem_filter]
    exact ⟨fun h=>⟨h.1.1,h.2⟩,fun h=>⟨⟨h.1,h.2.symm ▸ hT⟩,h.2⟩⟩
  rw [ee]

/-- Data from the real local refinement in 5.2(iv), including the
actual fine/local slope ancestor equality by image, and the local
count inequality (5.12). -/
structure ScaleLocalData {n m M:ℕ}{s A C K:ℝ}{D:NiceConfig (n+m) s A C M}
    (B:ScaleCoarseData (K:=K) D)(q:GridPoint) where
  P : Finset GridPoint
  fine : GridPoint→Finset TubeLabel
  Ml : ℕ
  Ml_pos : 0<Ml
  Local : NiceConfig m s (A*K^7) (C+2) Ml
  P_pos : P.Nonempty
  P_sub : P⊆B.Good q
  P_mass : ((pointFiber m D.P q).card:ℝ)≤K^5*P.card
  fine_sub : ∀p∈P,fine p⊆restrictCoarse m (B.V q) (D.rows p)
  fine_mass : ∀p∈P,(M:ℝ)/K^6≤(fine p).card
  local_points : Local.P=P.image (localLabel m)
  local_rows : ∀p∈P,Local.rows (localLabel m p)=(fine p).image (localTube n m q)
  local_ratio : (Local.U.card:ℝ)*M≤K^6*Ml*(localCoarsePool m D.U (B.V q)).card

theorem actual_local_scale {n m J M:ℕ}{s A C K:ℝ}
    (hs:0≤s)(hs1:s≤1)(hA:1≤A)(hK:4≤K)(hJ:(J+1:ℝ)≤K)(hM:0<M)
    (D:NiceConfig (n+m) s A C M)(hUcard:D.U.card≤2^J)
    (B:ScaleCoarseData (K:=K) D)(q:GridPoint)(hq:q∈B.Q):
    Nonempty (ScaleLocalData B q):=by
  let d:=delta (n+m)
  let r:=delta m
  let f:=localTube n m q
  let P₀:=B.Good q
  let F:=fun p=>restrictCoarse m (B.V q) (D.rows p)
  let Uq:=localCoarsePool m D.U (B.V q)
  have hK1:1≤K:=by linarith
  have hKp:0<K:=by linarith
  have hAp:0<A:=by linarith
  have hMp:0<(M:ℝ):=by exact_mod_cast hM
  have hP₀:∀p∈P₀,p∈D.P∧coarseLabel m p=q:=fun p hp=>Finset.mem_filter.mp (B.Good_sub q hq hp)
  have hFsub:∀p∈P₀,F p⊆D.rows p:=fun p hp=>Finset.filter_subset _ _
  have hFupper:∀p∈P₀,(F p).card≤M:=fun p hp=>(Finset.card_le_card (hFsub p hp)).trans_eq (D.row_card p (hP₀ p hp).1)
  have hF_U:∀p∈P₀,F p⊆Uq:=by
    intro p hp T hT
    obtain ⟨hT',hT''⟩:=Finset.mem_filter.mp hT
    exact Finset.mem_filter.mpr ⟨D.row_sub p (hP₀ p hp).1 hT',hT''⟩
  have hFnc:∀p∈P₀,slopeNC d s (A*K^4) (F p):=by
    intro p hp
    have hh:(D.rows p).card≤K^4*((F p).card:ℝ):=by
      have h: (M:ℝ)≤((F p).card:ℝ)*K^4:=(div_le_iff₀ (by positivity)).1 (B.retained_mass q hq p hp)
      rw [D.row_card p (hP₀ p hp).1]
      linarith
    exact slopeNC_subset (hFsub p hp) hAp.le (fun r hr=>(delta_pos (n+m)).le.trans hr) hh (D.row_nc p (hP₀ p hp).1)
  have hRows:∀p:GridPoint,∃V:Finset TubeLabel,∃W:Finset TubeLabel,∀hp:p∈P₀,
      V.Nonempty ∧ slopeNC r s (A*K^6) V ∧ W⊆F p ∧ W.image f=V ∧
      (M:ℝ)/K^5≤W.card ∧
      ∀T∈V,(M:ℝ)/K^4≤(2*K*V.card)*((W.filter fun t=>f t=T).card:ℝ):=by
    intro p; by_cases hp:p∈P₀
    · have hFp:0<((F p).card:ℝ):=(by positivity : 0<(M:ℝ)/K^4).trans_le (B.retained_mass q hq p hp)
      have hF0: (F p).Nonempty:=Finset.card_pos.mp (by exact_mod_cast hFp)
      have hFc:(F p).card≤2^J:=(Finset.card_le_card (hF_U p hp)).trans ((Finset.card_filter_le _ _).trans hUcard)
      obtain ⟨V,hVsub,hV0,hVnc,W,hWsub,hWimage,hWmass,hWpacket⟩:=local_packet_select n m J hs (one_le_mul_of_one_le_of_one_le hA (loss_one_le hK1 4))
        q (F p) hF0 hFc (hFnc p hp)
      have hCoef:2*(J+1:ℝ)*(A*K^4)*2^s≤A*K^6:=by
        calc
          _ ≤ 2*K*(A*K^4)*2:=by gcongr; simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2) hs1
          _ = A*K^5*4:=by ring
          _ ≤ A*K^5*K:=mul_le_mul_of_nonneg_left hK (by positivity)
          _ = _:=by ring
      refine ⟨V,W,fun _=>⟨hV0,slopeNC_enlarge (delta_pos m) hCoef hVnc,hWsub,hWimage,?_,?_⟩⟩
      · have hh: (M:ℝ)/K^4≤K*W.card:=(B.retained_mass q hq p hp).trans (hWmass.trans
          (mul_le_mul_of_nonneg_right hJ (by positivity)))
        rw [show K^5=K^4*K by ring,←div_div]
        exact (div_le_iff₀ hKp).2 (by simpa [mul_comm] using hh)
      · intro T hT
        exact (B.retained_mass q hq p hp).trans ((hWpacket T hT).trans (by gcongr))
    · exact ⟨∅,∅,fun hp'=>False.elim (hp hp')⟩
  choose V W hVW using hRows
  have hVbound:∀p∈P₀,0<(V p).card∧(V p).card≤2^J:=by
    intro p hp
    refine ⟨(hVW p hp).1.card_pos,?_⟩
    rw [←(hVW p hp).2.2.2.1]
    exact Finset.card_image_le.trans ((Finset.card_le_card (hVW p hp).2.2.1).trans
      ((Finset.card_le_card (hF_U p hp)).trans ((Finset.card_filter_le _ _).trans hUcard)))
  obtain ⟨P,hPsub,hP0,hPmass,Ml,hMl,hVl⟩:=uniform_cardinality_bucket P₀ (B.Good_pos q hq) (fun p=>(V p).card) J hVbound
  have hMlp:0<(Ml:ℝ):=by exact_mod_cast hMl
  have hTrim:∀p:GridPoint,∃V':Finset TubeLabel,∀hp:p∈P,V'⊆V p∧V'.card=Ml:=by
    intro p; by_cases hp:p∈P
    · obtain ⟨S,hS,hSc⟩:=Finset.exists_subset_card_eq (hVl p hp).1
      exact ⟨S,fun _=>⟨hS,hSc⟩⟩
    · exact ⟨∅,fun hp'=>False.elim (hp hp')⟩
  choose V' hV' using hTrim
  let W':=fun p=>(W p).filter fun t=>f t∈V' p
  have hW'img:∀p∈P,(W' p).image f=V' p:=by
    intro p hp
    ext T
    simp only [W',Finset.mem_image,Finset.mem_filter]
    constructor
    · rintro ⟨t,⟨ht,h⟩,rfl⟩; exact h
    · intro hT
      have hVt: T∈V p:=(hV' p hp).1 hT
      rw [←(hVW p (hPsub hp)).2.2.2.1] at hVt
      obtain ⟨t,ht,he⟩:=Finset.mem_image.mp hVt
      exact ⟨t,⟨ht,he.symm ▸ hT⟩,he⟩
  have hPacket:∀p∈P,∀T∈V' p,(M:ℝ)/(K^6*Ml)≤(((W' p).filter fun t=>f t=T).card:ℝ):=by
    intro p hp T hT
    have hEq:(W' p).filter (fun t=>f t=T)=(W p).filter (fun t=>f t=T):=by
      ext t; simp only [W',Finset.mem_filter]
      exact ⟨fun h=>⟨h.1.1,h.2⟩,fun h=>⟨⟨h.1,h.2.symm ▸ hT⟩,h.2⟩⟩
    rw [hEq]
    have hh: (M:ℝ)/K^4≤(2*K*(V p).card)*((W p).filter fun t=>f t=T).card:=
      (hVW p (hPsub hp)).2.2.2.2.2 T ((hV' p hp).1 hT)
    have hVup:((V p).card:ℝ)≤2*Ml:=by exact_mod_cast (hVl p hp).2.le
    have hCoef:2*K*(V p).card≤K^2*Ml:=by
      calc
        _ ≤ 2*K*(2*Ml):=mul_le_mul_of_nonneg_left hVup (by positivity)
        _ ≤ _:=by nlinarith [mul_le_mul_of_nonneg_right (show 4*K≤K^2 by nlinarith) hMlp.le]
    apply (div_le_iff₀ (by positivity : 0<K^6*(Ml:ℝ))).2
    have hh':(M:ℝ)/K^4≤(K^2*Ml)*((W p).filter fun t=>f t=T).card:=
      hh.trans (mul_le_mul_of_nonneg_right hCoef (by positivity))
    have he: (M:ℝ)/K^4*K^4=M:=by field_simp
    rw [←he]
    calc
      _ ≤ ((K^2*Ml)*((W p).filter fun t=>f t=T).card)*K^4:=mul_le_mul_of_nonneg_right hh' (by positivity)
      _ = _:=by ring
  have hW'mass:∀p∈P,(M:ℝ)/K^6≤(W' p).card:=by
    intro p hp
    have hSum:(W' p).card=∑T∈V' p,((W' p).filter fun t=>f t=T).card:=by
      rw [Finset.card_eq_sum_card_image f _,hW'img p hp]
    have hSum':((W' p).card:ℝ)=∑T∈V' p,(((W' p).filter fun t=>f t=T).card:ℝ):=by exact_mod_cast hSum
    calc
      _ = (Ml:ℝ)*((M:ℝ)/(K^6*Ml)):=by field_simp <;> ring
      _ = ∑T∈V' p,((M:ℝ)/(K^6*Ml)):=by rw [Finset.sum_const,nsmul_eq_mul,(hV' p hp).2]
      _ ≤ _:=by rw [hSum']; exact Finset.sum_le_sum (hPacket p hp)
  have hVNC:∀p∈P,slopeNC r s (A*K^7) (V' p):=by
    intro p hp
    have hcard:((V p).card:ℝ)≤K*(V' p).card:=by
      rw [(hV' p hp).2]
      calc
        _ ≤ (2:ℝ)*Ml:=by exact_mod_cast (hVl p hp).2.le
        _ ≤ K*Ml:=mul_le_mul_of_nonneg_right (by linarith) hMlp.le
    have h:=slopeNC_subset (hV' p hp).1 (show 0≤A*K^6 by positivity) (fun r' hr'=>(delta_pos m).le.trans hr')
      hcard (hVW p (hPsub hp)).2.1
    simpa only [show A*K^6*K=A*K^7 by ring] using h
  let Pl:=P.image (localLabel m)
  let Ul:=P.biUnion V'
  have hPl:∀p∈Pl,∃p'∈P,localLabel m p'=p:=fun p hp=>Finset.mem_image.mp hp
  have hLocalInj:Set.InjOn (localLabel m) P:=fun x hx y hy h=>
    localLabel_injective ((hP₀ x (hPsub hx)).2.trans (hP₀ y (hPsub hy)).2.symm) h
  let rep:GridPoint→GridPoint:=fun p=>if hp:p∈Pl then (hPl p hp).choose else 0
  have hrep:∀p∈Pl,rep p∈P∧localLabel m (rep p)=p:=by
    intro p hp; dsimp [rep]; rw [dif_pos hp]; exact (hPl p hp).choose_spec
  have hRepInv:∀p∈P,rep (localLabel m p)=p:=by
    intro p hp
    have hh:=hrep (localLabel m p) (Finset.mem_image.mpr ⟨p,hp,rfl⟩)
    exact hLocalInj hh.1 hp hh.2
  have hVshape:∀p∈P,∀T∈V' p,incidence (delta m) (C+2) (localLabel m p) T∧|gridX (delta m) T|≤1:=by
    intro p hp T hT
    rw [←hW'img p hp] at hT
    obtain ⟨t,ht,rfl⟩:=Finset.mem_image.mp hT
    have htW: t∈W p:=(Finset.mem_filter.mp ht).1
    have htF: t∈F p:=(hVW p (hPsub hp)).2.2.1 htW
    have hh:=D.row_inc p (hP₀ p (hPsub hp)).1 t (hFsub p (hPsub hp) htF)
    exact ⟨by simpa [f,(hP₀ p (hPsub hp)).2] using localTube_incidence n m hh.1,localTube_slope_bound n m q hh.2⟩
  let Local:NiceConfig m s (A*K^7) (C+2) Ml:=
    { P:=Pl, U:=Ul, rows:=fun p=>V' (rep p), P_pos:=hP0.image _,
      P_box:=fun p hp=>by obtain ⟨p',hp',rfl⟩:=Finset.mem_image.mp hp; exact localLabel_box m p',
      row_sub:=fun p hp T hT=>Finset.mem_biUnion.mpr ⟨rep p,(hrep p hp).1,hT⟩,
      row_card:=fun p hp=>(hV' (rep p) (hrep p hp).1).2,
      row_nc:=fun p hp=>hVNC (rep p) (hrep p hp).1,
      row_inc:=fun p hp T hT=>by simpa only [(hrep p hp).2] using hVshape (rep p) (hrep p hp).1 T hT }
  have hPcard:((pointFiber m D.P q).card:ℝ)≤K^5*P.card:=by
    calc
      _ ≤ K^4*P₀.card:=B.Good_mass q hq
      _ ≤ K^4*(K*P.card):=mul_le_mul_of_nonneg_left (hPmass.trans (mul_le_mul_of_nonneg_right (by simpa using hJ) (by positivity))) (by positivity)
      _ = _:=by ring
  have hFineSub:∀p∈P,W' p⊆F p:=fun p hp=>(Finset.filter_subset _ _).trans (hVW p (hPsub hp)).2.2.1
  have hUl:∀T∈Ul,(M:ℝ)/(K^6*Ml)≤((Uq.filter fun t=>f t=T).card:ℝ):=by
    intro T hT
    obtain ⟨p,hp,hT'⟩:=Finset.mem_biUnion.mp hT
    have hsub:(W' p).filter (fun t=>f t=T)⊆Uq.filter (fun t=>f t=T):=by
      intro t ht; exact Finset.mem_filter.mpr ⟨hF_U p (hPsub hp) (hFineSub p hp (Finset.mem_filter.mp ht).1),(Finset.mem_filter.mp ht).2⟩
    exact (hPacket p hp T hT').trans (by exact_mod_cast Finset.card_le_card hsub)
  have hUlSub:Ul⊆Uq.image f:=by
    intro T hT
    obtain ⟨p,hp,hT'⟩:=Finset.mem_biUnion.mp hT
    rw [←hW'img p hp] at hT'
    exact Finset.image_subset_image ((hFineSub p hp).trans (hF_U p (hPsub hp))) hT'
  have hSum:∑T∈Ul,((Uq.filter fun t=>f t=T).card:ℝ)≤Uq.card:=by
    calc
      _ ≤ ∑T∈Uq.image f,((Uq.filter fun t=>f t=T).card:ℝ):=Finset.sum_le_sum_of_subset_of_nonneg hUlSub (fun _ _ _=>by positivity)
      _ = _:=by exact_mod_cast (Finset.card_eq_sum_card_image f Uq).symm
  have hRatio:(Ul.card:ℝ)*M≤K^6*Ml*Uq.card:=by
    have hl:(Ul.card:ℝ)*((M:ℝ)/(K^6*Ml))≤∑T∈Ul,((Uq.filter fun t=>f t=T).card:ℝ):=by
      simpa [nsmul_eq_mul] using Finset.sum_le_sum (s:=Ul) (f:=fun _=>(M:ℝ)/(K^6*Ml)) (g:=fun T=>((Uq.filter fun t=>f t=T).card:ℝ)) hUl
    have h:=hl.trans hSum
    have hh:=(mul_le_mul_of_nonneg_right h (show 0≤K^6*(Ml:ℝ) by positivity))
    have he: (Ul.card:ℝ)*((M:ℝ)/(K^6*Ml))*(K^6*Ml)=(Ul.card:ℝ)*M:=by field_simp
    rw [he] at hh
    linarith
  exact ⟨{
    P := P
    fine := W'
    Ml := Ml
    Ml_pos := hMl
    Local := Local
    P_pos := hP0
    P_sub := hPsub
    P_mass := hPcard
    fine_sub := hFineSub
    fine_mass := hW'mass
    local_points := rfl
    local_rows := fun p hp=>by
      change V' (rep (localLabel m p))=_
      rw [hRepInv p hp,hW'img p hp]
    local_ratio := hRatio }⟩

end
end R532.OS29
