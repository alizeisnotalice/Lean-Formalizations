module
public import R532.ActualWWGlobalRetainRows
public import R532.ActualWWNearParallelMultiplicity

@[expose] public section
namespace R532.OS29
open Set Finset
open scoped Classical Topology BigOperators
noncomputable section
set_option maxHeartbeats 5000000

theorem ww_actual_variable_equalize {n M:ℕ}{s A C L:ℝ}(D:NiceConfig n s A C M)
    (hM:0 < M)(hL:0 < L)(V:GridPoint → Finset TubeLabel)
    (hV:∀p∈D.P,V p⊆D.rows p)(hMass:(M:ℝ)*D.P.card  ≤  L*∑p∈D.P,((V p).card:ℝ)):
    ∃m:ℕ,0 < m∧∃E:NiceConfig n 0 1 C m,E.P⊆D.P ∧
      (D.P.card:ℝ) ≤ 2*L*E.P.card∧(M:ℝ) ≤ 2*L*m∧m ≤ M∧
      (∀p∈E.P,E.rows p⊆V p) ∧ E.U=E.used:=by
  have hMpos:0 < (M:ℝ):=by exact_mod_cast hM
  obtain ⟨P,hP,hPM,hRows⟩:=ww_actual_retain_rows D.P V hMpos hL
    (fun p hp=>by exact_mod_cast (Finset.card_le_card (hV p hp)).trans_eq (D.row_card p hp)) hMass
  have hP0:P.Nonempty:=Finset.card_pos.mp (by
    by_contra! h
    have he:P.card=0:=by omega
    rw[he,Nat.cast_zero,mul_zero] at hPM
    have hDp:0 < (D.P.card:ℝ):=by exact_mod_cast Finset.card_pos.mpr D.P_pos
    linarith)
  let m:=⌈(M:ℝ)/(2*L)⌉₊
  have hm:0 < m:=Nat.ceil_pos.mpr (div_pos hMpos (by positivity))
  have hMret:(M:ℝ) ≤ 2*L*m:=(by
    have H: (M:ℝ)/(2*L) ≤ (m:ℝ):=Nat.le_ceil _
    exact (by simpa[mul_comm] using (div_le_iff₀ (show 0 < 2*L by positivity)).mp H))
  have hVcard:∀p∈P,m ≤ (V p).card:=fun p hp=>Nat.ceil_le.mpr ((div_le_iff₀ (show 0 < 2*L by positivity)).mpr (by simpa[mul_comm] using hRows p hp))
  let W:=fun p:GridPoint=>if hp:p∈P then (Finset.exists_subset_card_eq (hVcard p hp)).choose else ∅
  have hW:∀p∈P,W p⊆V p∧(W p).card=m:=by
    intro p hp;dsimp[W];rw[dif_pos hp];exact (Finset.exists_subset_card_eq (hVcard p hp)).choose_spec
  let E:NiceConfig n 0 1 C m:=
    {P:=P,U:=P.biUnion W,rows:=W,P_pos:=hP0,P_box:=fun p hp=>D.P_box p (hP hp),
     row_card:=fun p hp=>(hW p hp).2,row_sub:=fun p hp T hT=>Finset.mem_biUnion.mpr ⟨p,hp,hT⟩,
     row_nc:=by
       intro p hp a r hr
       simp only [Real.rpow_zero,mul_one,one_mul]
       exact_mod_cast Finset.card_filter_le _ _,
     row_inc:=fun p hp T hT=>D.row_inc p (hP hp) T (hV p (hP hp) ((hW p hp).1 hT))}
  obtain ⟨p,hp⟩:=hP0
  have hmM:m ≤ M:=(hVcard p hp).trans ((Finset.card_le_card (hV p (hP hp))).trans_eq (D.row_card p (hP hp)))
  exact ⟨m,hm,E,hP,hPM,hMret,hmM,fun p hp=>(hW p hp).1,rfl⟩

theorem ww_actual_narrow_sub {d θ:ℝ}{P P':Finset GridPoint}{Y Y':GridPoint → Finset TubeLabel}{T:TubeLabel}
    (hP:P'⊆P)(hY:∀p∈P',Y' p⊆Y p)(h:wwNarrowFiber d θ P Y T):
    wwNarrowFiber d θ P' Y' T:=by
  intro p hp q hq
  have Hp:p∈P'∧T∈Y' p:=by simpa only [fiber,Finset.mem_filter] using hp
  have Hq:q∈P'∧T∈Y' q:=by simpa only [fiber,Finset.mem_filter] using hq
  apply h p (by simp only [fiber,Finset.mem_filter];exact ⟨hP Hp.1,hY p Hp.1 Hp.2⟩) q
  simp only [fiber,Finset.mem_filter]
  exact ⟨hP Hq.1,hY q Hq.1 Hq.2⟩

theorem ww_actual_uniform_narrow_recursion {n m M J:ℕ}{s A C t K β Γ ρ β₀ B e c:ℝ}
    (D:NiceConfig (n+m) s A C M)(hM:0 < M)(hC:0 ≤ C)(hJ:2*C+3 ≤ J)
    (hβ:0 ≤ β)(hβ1:β ≤ 1)(hβt:β ≤ t)(hβ₀:0 ≤ β₀)(hβ₀1:β₀ ≤ 1)(hB:0 ≤ B)
    (hΓ:0 < Γ)(hc:0 ≤ c)(hKT:wwPointKT (delta (n+m)) t K D.P)
    (hRow:∀p∈D.P,wwRowKT (delta (n+m)) β Γ (D.rows p))
    (hCoarse:∀p∈D.P,wwRowCoarse ρ (delta (n+m)) β₀ B (D.rows p))
    (hN:∀T∈D.used,wwNarrowFiber (delta (n+m)) (delta n) D.P D.rows T)
    (hRec:∀μ k:ℕ,0 < μ  →  0 < k  →  ∀E:NiceConfig m 0 1 (C+2) k,
      wwPointKT (delta m) t K E.P  → 
      (∀p∈E.P,wwRowKT (delta m) β (2*Γ/((μ:ℝ)*(delta n)^β)) (E.rows p))  → 
      (∀p∈E.P,wwRowCoarse (max ρ (delta m)) (delta m) β₀ (4*B*((Nat.log 2 M:ℝ)+1)) (E.rows p))  → 
      c*(delta m)^e*wwIncidenceQuantity (delta m) t (2*Γ/((μ:ℝ)*(delta n)^β)) k E.P.card  ≤  (E.U.card:ℝ)):
    c*(delta m)^e*wwIncidenceQuantity (delta (n+m)) t Γ M D.P.card  ≤ 
      (4*((Nat.log 2 M:ℝ)+1)^3)*((2*J+1:ℕ)^2:ℝ)*D.U.card:=by
  let P:=D.P.image (coarseLabel m)
  let E:=fun q:P=>wwParentNice D q.val q.property
  have hEq:∀q:P,(E q).P=pointFiber m D.P q.val:=fun q=>rfl
  have hSum:∑q:P,((E q).P.card:ℝ)=D.P.card:=by
    change (∑q∈P.attach,((pointFiber m D.P q.val).card:ℝ))=_
    calc
      _=∑q∈P,((pointFiber m D.P q).card:ℝ):=Finset.sum_attach P (fun q=>((pointFiber m D.P q).card:ℝ))
      _=_:=by exact_mod_cast (Finset.card_eq_sum_card_image (coarseLabel m) D.P).symm
  have hLocal:∀q:P,c*(delta m)^e*wwIncidenceQuantity (delta (n+m)) t Γ M (E q).P.card ≤ 
      (4*((Nat.log 2 M:ℝ)+1)^3)*((E q).U.card:ℝ):=by
    intro q
    have hSub:(E q).P⊆D.P:=Finset.filter_subset _ _
    exact ww_actual_anisotropic_recursive n m q.val hM hβ hβ1 hβ₀ hβ₀1 hB hβt hΓ hc (E q)
      (fun p hp=>(Finset.mem_filter.mp hp).2) (wwPointKT_subset hKT hSub)
      (fun p hp=>hRow p (hSub hp)) (fun p hp=>hCoarse p (hSub hp)) hRec
  have hFine:∀q:P,(E q).U=(pointFiber m D.P q.val).biUnion (fun p=>D.rows p∩D.used):=by
    intro q
    change (pointFiber m D.P q.val).biUnion D.rows=_
    apply Finset.biUnion_congr rfl
    intro p hp
    exact (Finset.inter_eq_left.mpr (show D.rows p⊆D.used from fun T hT=>Finset.mem_biUnion.mpr ⟨p,(Finset.mem_filter.mp hp).1,hT⟩)).symm
  have hSumU:∑q:P,((E q).U.card:ℝ) ≤ ((2*J+1:ℕ)^2:ℝ)*D.U.card:=by
    rw[Finset.sum_congr rfl (fun q hq=>show ((E q).U.card:ℝ)=(((pointFiber m D.P q.val).biUnion (fun p=>D.rows p∩D.used)).card:ℝ) by rw[hFine q])]
    change (∑q∈P.attach,(((pointFiber m D.P q.val).biUnion (fun p=>D.rows p∩D.used)).card:ℝ))≤_
    have he:=Finset.sum_attach P (fun q=>(((pointFiber m D.P q).biUnion (fun p=>D.rows p∩D.used)).card:ℝ))
    exact he.le.trans ((ww_actual_narrow_group_sum n m J hC hJ D D.used Finset.Subset.rfl hN).trans
      (mul_le_mul_of_nonneg_left (by exact_mod_cast Finset.card_le_card D.used_subset) (by positivity)))
  calc
    _=∑q:P,c*(delta m)^e*wwIncidenceQuantity (delta (n+m)) t Γ M (E q).P.card:=by
      unfold wwIncidenceQuantity
      simp only [mul_assoc,←Finset.mul_sum]
      rw[hSum]
    _ ≤ ∑q:P,(4*((Nat.log 2 M:ℝ)+1)^3)*((E q).U.card:ℝ):=Finset.sum_le_sum (fun q hq=>hLocal q)
    _ ≤ _:=by rw[←Finset.mul_sum];exact (mul_le_mul_of_nonneg_left hSumU (show 0≤4*((Nat.log 2 M:ℝ)+1)^3 by positivity)).trans_eq (by ring)

end
end R532.OS29
