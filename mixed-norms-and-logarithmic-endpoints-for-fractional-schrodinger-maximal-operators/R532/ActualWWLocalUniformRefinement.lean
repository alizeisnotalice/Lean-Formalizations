module
public import R532.ActualWWGridUniformFamily
public import R532.ActualRWBadPrune

@[expose] public section
namespace R532.OS29
open Set Finset
open scoped Classical Topology BigOperators
noncomputable section
set_option maxHeartbeats 7000000

theorem ww_rel_card_rows (R:Finset (GridPoint×TubeLabel))(P:Finset GridPoint)(hP:∀x∈R,x.1∈P):
    R.card=∑p∈P,(rwTubeRow R p).card:=by
  rw[Finset.sum_congr rfl (fun p hp=>rwTubeRow_card R p)]
  simpa only [Finset.sum_const_nat,mul_one] using (Finset.sum_fiberwise_of_maps_to hP (fun _=>1:GridPoint×TubeLabel→ℕ)).symm

theorem ww_rel_card_cols (R:Finset (GridPoint×TubeLabel))(U:Finset TubeLabel)(hU:∀x∈R,x.2∈U):
    R.card=∑v∈U,(rwTubeDegree R v):=by
  simp only [rwTubeDegree]
  simpa only [Finset.sum_const_nat,mul_one] using (Finset.sum_fiberwise_of_maps_to hU (fun _=>1:GridPoint×TubeLabel→ℕ)).symm

theorem ww_uniform_cover_retained {d:ℕ}{P Q:Finset GridPoint}{L:ℝ}(hQ:Q⊆P)(hL:0 ≤ L)
    (hP:branchUniformAt P d)(hMass:(P.card:ℝ) ≤ L*Q.card):
    ((P.image (coarseLabel d)).card:ℝ) ≤ L*((Q.image (coarseLabel d)).card:ℝ):=by
  obtain ⟨b,hb,hFib⟩:=hP
  have hbR:0 < (b:ℝ):=by exact_mod_cast hb
  have h1:P.card=(P.image (coarseLabel d)).card*b:=branch_uniform_card hFib
  have h2:Q.card ≤ (Q.image (coarseLabel d)).card*b:=by
    rw[Finset.card_eq_sum_card_image (coarseLabel d) Q]
    calc
      _ ≤ ∑q∈Q.image (coarseLabel d),(pointFiber d P q).card:=Finset.sum_le_sum (fun q hq=>
        Finset.card_le_card (Finset.filter_subset_filter _ hQ))
      _=_:=Finset.sum_const_nat (fun q hq=>hFib q (Finset.image_subset_image hQ hq))
  have h1R:(P.card:ℝ)=((P.image (coarseLabel d)).card:ℝ)*b:=by exact_mod_cast h1
  have h2R:(Q.card:ℝ) ≤ ((Q.image (coarseLabel d)).card:ℝ)*b:=by exact_mod_cast h2
  apply (mul_le_mul_iff_of_pos_right hbR).mp
  rw[←h1R,mul_assoc]
  exact hMass.trans (mul_le_mul_of_nonneg_left h2R hL)

def wwLocalRefinementLoss (w N:ℕ)(ξ:ℝ)(P:Finset GridPoint):ℝ:=
  2*((Nat.log 2 P.card:ℝ)+1)*((2*(2*w+1):ℝ)^N)^2*(delta (w*N))^(-ξ)

/-- Exact actual local refinement for WW3.10: first equalize
columns, uniformize the larger carrier, uniformly refine actual
rows with a shared exact cardinality, then uniformize the
point family. No assumed common branching or relative
multiplicity. All losses are explicit in the original data. -/
theorem ww_actual_local_uniform_refinement {ξ:ℝ}(hξ:0 < ξ):
    ∃w₀:ℕ,∀w≥w₀,∀N M:ℕ,0 < M → ∀s A C:ℝ,0 ≤ A → ∀D:NiceConfig (w*N) s A C M,
      (∀T∈D.used,inBox (w*N) T) →
      ∃k:ℕ,0 < k ∧ ∃F:NiceConfig (w*N) s (A*wwLocalRefinementLoss w N ξ D.P) C k,
      ∃E:Finset TubeLabel,
        F.P⊆D.P ∧ (∀p∈F.P,F.rows p⊆D.rows p)∧F.U=F.used∧F.used⊆E∧E⊆D.used∧
        (∀j≤N,branchUniformAt F.P (w*j))∧
        (∀j≤N,branchUniformAt E (w*j))∧
        (∀p∈F.P,∀j≤N,branchUniformAt (F.rows p) (w*j))∧
        (D.P.card:ℝ)*M ≤ wwLocalRefinementLoss w N ξ D.P*(F.P.card:ℝ)*k∧
        (M:ℝ) ≤ wwLocalRefinementLoss w N ξ D.P*k ∧
        (D.P.card:ℝ) ≤ wwLocalRefinementLoss w N ξ D.P*F.P.card ∧
        ∀v∈F.used,((fiber F.P F.rows v).card:ℝ) ≤ wwLocalRefinementLoss w N ξ D.P*(k:ℝ)*F.P.card/F.U.card:=by
  obtain ⟨w₀,HW⟩:=ww_actual_grid_uniform_family (I:=GridPoint) hξ
  refine ⟨w₀,?_⟩
  intro w hw N M hM s A C hA D hBox
  let I:=D.P.biUnion (fun p=>(D.rows p).image (Prod.mk p))
  have hI:∀p:GridPoint,∀v:TubeLabel,(p,v)∈I↔p∈D.P ∧ v∈D.rows p:=by
    intro p v
    simp only [I,Finset.mem_biUnion,Finset.mem_image]
    constructor
    · rintro ⟨q,hq,u,hu,he⟩
      obtain ⟨rfl,rfl⟩:=Prod.mk.inj he
      exact ⟨hq,hu⟩
    · rintro ⟨hp,hv⟩;exact ⟨p,hp,v,hv,rfl⟩
  have hIC:I.card=D.P.card*M:=by
    rw[ww_rel_card_rows I D.P (by rintro ⟨p,v⟩ ha;exact (hI p v).mp ha |>.1)]
    rw[Finset.sum_congr rfl (fun p hp=>show (rwTubeRow I p).card=M by
      rw[show rwTubeRow I p=D.rows p by ext v;rw[rwTubeRow_mem_iff,hI];exact and_iff_right hp,D.row_card p hp])]
    simp
  have hIpos:I.Nonempty:=Finset.card_pos.mp (by rw[hIC];exact Nat.mul_pos (Finset.card_pos.mpr D.P_pos) hM)
  have hColBound:∀v∈I.image Prod.snd,(I.filter (fun e=>e.2=v)).card≤D.P.card:=by
    intro v hv
    let R:=I.filter (fun e=>e.2=v)
    have hinj:Set.InjOn Prod.fst (↑R:Set (GridPoint×TubeLabel)):=fun a ha b hb he=>Prod.ext he
      ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm)
    have hSub:R.image Prod.fst⊆D.P:=by
      intro p hp
      obtain ⟨a,ha,rfl⟩:=Finset.mem_image.mp hp
      exact (hI a.1 a.2).mp (Finset.mem_filter.mp ha).1 |>.1
    rw[←Finset.card_image_of_injOn hinj]
    exact Finset.card_le_card hSub
  obtain ⟨T,hT,j,hj,hRet,hCol⟩:=ww_uniform_fiber_dyadic I Prod.snd D.P.card hColBound
  let μ:=2^j
  let Z:=T.image Prod.snd
  have hTpos:T.Nonempty:=Finset.card_pos.mp (by
    by_contra! h
    rw[show T.card=0 by omega,mul_zero] at hRet
    exact (not_lt_of_ge hRet) (Finset.card_pos.mpr hIpos))
  have hTC:T.card=Z.card*μ:=by
    rw[Finset.card_eq_sum_card_image Prod.snd T]
    exact Finset.sum_const_nat hCol
  obtain ⟨E,hE,hEpos,hERet,hEU⟩:=actual_branch_uniform_tree w N Z (hTpos.image _)
  let S:=T.filter (fun a=>a.2∈E)
  let P₀:=S.image Prod.fst
  let V:=fun p=>rwTubeRow S p
  have hSF:∀v∈E,(S.filter (fun a=>a.2=v)).card=μ:=by
    intro v hv
    have he:S.filter (fun a=>a.2=v)=T.filter (fun a=>a.2=v):=by
      ext a;simp only [S,Finset.mem_filter];constructor
      · tauto
      · rintro ⟨ha,he⟩;exact ⟨⟨ha,he.symm ▸ hv⟩,he⟩
    rw[he];exact hCol v (hE hv)
  have hSC:S.card=E.card*μ:=by
    rw[ww_rel_card_cols S E (fun a ha=>(Finset.mem_filter.mp ha).2)]
    exact Finset.sum_const_nat hSF
  have hSP:S.Nonempty:=Finset.card_pos.mp (by rw[hSC];exact Nat.mul_pos (Finset.card_pos.mpr hEpos) (by dsimp[μ];positivity))
  have hSsub:S⊆I:=(Finset.filter_subset _ _).trans hT
  have hPE:P₀⊆D.P:=by
    intro p hp;obtain ⟨a,ha,rfl⟩:=Finset.mem_image.mp hp
    exact (hI a.1 a.2).mp (hSsub ha) |>.1
  have hVSub:∀p∈P₀,V p⊆D.rows p:=by
    intro p hp v hv
    exact (hI p v).mp (hSsub ((rwTubeRow_mem_iff S p v).mp hv)) |>.2
  have hVbox:∀p∈P₀,∀v∈V p,inBox (w*N) v:=fun p hp v hv=>
    hBox v (Finset.mem_biUnion.mpr ⟨p,hPE hp,hVSub p hp hv⟩)
  have hVsum:S.card=∑p∈P₀,(V p).card:=ww_rel_card_rows S P₀ (fun a ha=>Finset.mem_image_of_mem _ ha)
  obtain ⟨P₁,hP₁,hP₁pos,k,hk,W,hW,hWRet⟩:=HW w hw N P₀ V hVbox (by rw[←hVsum];exact Finset.card_pos.mpr hSP)
  obtain ⟨P',hP',hP'pos,hP'Ret,hP'Uni⟩:=actual_branch_uniform_tree w N P₁ hP₁pos
  let Pcut:P'⊆D.P:=hP'.trans (hP₁.trans hPE)
  have hWSub:∀p∈P',W p⊆D.rows p:=fun p hp=>(hW p (hP' hp)).1.trans (hVSub p (hP₁ (hP' hp)))
  let X:=P'.biUnion W
  let tree:ℝ:=(2*(2*w+1):ℝ)^N
  let L:=wwLocalRefinementLoss w N ξ D.P
  have hL:0 ≤ L:=by unfold L wwLocalRefinementLoss;exact mul_nonneg (by positivity) (Real.rpow_nonneg (delta_pos _).le _)
  have hTree:0 ≤ tree:=by dsimp[tree];positivity
  have hMass:(D.P.card:ℝ)*M ≤ L*(P'.card:ℝ)*k:=by
    have h1:(I.card:ℝ) ≤ 2*((Nat.log 2 D.P.card:ℝ)+1)*T.card:=by exact_mod_cast hRet
    have h2:(T.card:ℝ) ≤ tree*S.card:=by
      rw[hTC,hSC];dsimp[tree]
      have H:=Nat.mul_le_mul_right μ hERet
      rw[Nat.mul_assoc] at H
      exact_mod_cast H
    have h3:(S.card:ℝ) ≤ (delta (w*N))^(-ξ)*(k:ℝ)*P₁.card:=by
      rw[hVsum,Nat.cast_sum]
      have hEq:∑p∈P₁,((W p).card:ℝ)=(k:ℝ)*P₁.card:=by
        rw[Finset.sum_congr rfl (fun p hp=>show ((W p).card:ℝ)=(k:ℝ) by rw[(hW p hp).2.1])]
        simp[nsmul_eq_mul,mul_comm]
      exact hWRet
    have h4:(P₁.card:ℝ) ≤ tree*P'.card:=by dsimp[tree];exact_mod_cast hP'Ret
    rw[hIC,Nat.cast_mul] at h1
    calc
      _ ≤ 2*((Nat.log 2 D.P.card:ℝ)+1)*T.card:=h1
      _ ≤ 2*((Nat.log 2 D.P.card:ℝ)+1)*(tree*S.card):=mul_le_mul_of_nonneg_left h2 (by positivity)
      _ ≤ 2*((Nat.log 2 D.P.card:ℝ)+1)*(tree*((delta (w*N))^(-ξ)*(k:ℝ)*P₁.card)):=mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 hTree) (by positivity)
      _ ≤ 2*((Nat.log 2 D.P.card:ℝ)+1)*(tree*((delta (w*N))^(-ξ)*(k:ℝ)*(tree*P'.card))):=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h4
          (mul_nonneg (Real.rpow_nonneg (delta_pos _).le _) (Nat.cast_nonneg _))) hTree) (by positivity)
      _=_:=by dsimp[L,tree,wwLocalRefinementLoss];ring
  have hkM:k ≤ M:=by
    obtain ⟨p,hp⟩:=hP'pos
    have H:k ≤ (D.rows p).card:=by rw[←(hW p (hP' hp)).2.1];exact Finset.card_le_card (hWSub p hp)
    exact H.trans_eq (D.row_card p (Pcut hp))
  have hPC:P'.card ≤ D.P.card:=Finset.card_le_card Pcut
  have hMret:(M:ℝ) ≤ L*k:=by
    have hD0:0 < (D.P.card:ℝ):=by exact_mod_cast Finset.card_pos.mpr D.P_pos
    apply (mul_le_mul_iff_of_pos_right hD0).mp
    calc
      _=(D.P.card:ℝ)*M:=by ring
      _ ≤ L*(P'.card:ℝ)*k:=hMass
      _ ≤ L*(k:ℝ)*D.P.card:=by
        rw[show L*(P'.card:ℝ)*k=L*(k:ℝ)*P'.card by ring]
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast hPC) (by positivity)
  have hPret:(D.P.card:ℝ) ≤ L*P'.card:=by
    apply (mul_le_mul_iff_of_pos_right (show 0 < (M:ℝ) by exact_mod_cast hM)).mp
    exact hMass.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hkM) (by positivity))
  have hNC:∀p∈P',slopeNC (delta (w*N)) s (A*L) (W p):=by
    intro p hp
    have hRet':((D.rows p).card:ℝ) ≤ L*(W p).card:=by rw[D.row_card p (Pcut hp),(hW p (hP' hp)).2.1];exact hMret
    exact slopeNC_subset (hWSub p hp) hA (fun r hr=>(delta_pos _).le.trans hr) hRet' (D.row_nc p (Pcut hp))
  let F:NiceConfig (w*N) s (A*L) C k:=
    {P:=P',U:=X,rows:=W,P_pos:=hP'pos,P_box:=fun p hp=>D.P_box p (Pcut hp),
     row_sub:=fun p hp v hv=>Finset.mem_biUnion.mpr ⟨p,hp,hv⟩,
     row_card:=fun p hp=>(hW p (hP' hp)).2.1,
     row_nc:=hNC,row_inc:=fun p hp v hv=>D.row_inc p (Pcut hp) v (hWSub p hp hv)}
  have hFE:F.used⊆E:=by
    intro v hv
    obtain ⟨p,hp,hv⟩:=Finset.mem_biUnion.mp hv
    have hv':v∈rwTubeRow S p:=(hW p (hP' hp)).1 hv
    exact (Finset.mem_filter.mp ((rwTubeRow_mem_iff _ _ _).mp hv')).2
  have hED:E⊆D.used:=by
    intro v hv
    obtain ⟨a,ha,rfl⟩:=Finset.mem_image.mp (hE hv)
    exact Finset.mem_biUnion.mpr ⟨a.1, (hI a.1 a.2).mp (hT ha) |>.1,(hI a.1 a.2).mp (hT ha) |>.2⟩
  refine ⟨k,hk,F,E,Pcut,hWSub,rfl,hFE,hED,hP'Uni,hEU,fun p hp=>(hW p (hP' hp)).2.2,hMass,hMret,hPret,?_⟩
  intro v hv
  let Q:=fiber F.P F.rows v
  have hQ:Q.image (fun p=> (p,v))⊆T.filter (fun a=>a.2=v):=by
    intro a ha;obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp ha
    simp only [Q,fiber,Finset.mem_filter] at hp
    have hv':v∈rwTubeRow S p:=(hW p (hP' hp.1)).1 hp.2
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ((rwTubeRow_mem_iff _ _ _).mp hv')).1,rfl⟩
  have hFCol:(Q.card:ℝ) ≤ μ:=by
    rw[←Finset.card_image_of_injective Q (show Function.Injective (fun p:GridPoint=>(p,v)) from fun a b h=>congrArg Prod.fst h)]
    exact_mod_cast (Finset.card_le_card hQ).trans_eq (hCol v (hE (hFE hv)))
  have hU0:0 < (F.U.card:ℝ):=by
    obtain ⟨p,hp⟩:=F.P_pos
    have H:k ≤ F.U.card:=(F.row_card p hp).symm.le.trans (Finset.card_le_card (F.row_sub p hp))
    exact_mod_cast hk.trans_le H
  have hFC:(F.U.card:ℝ) ≤ Z.card:=by exact_mod_cast Finset.card_le_card (hFE.trans hE)
  have hTC':(T.card:ℝ) ≤ (D.P.card:ℝ)*M:=by rw[←Nat.cast_mul,←hIC];exact_mod_cast Finset.card_le_card hT
  apply (le_div_iff₀ hU0).2
  calc
    (Q.card:ℝ)*F.U.card ≤ (μ:ℝ)*Z.card:=mul_le_mul hFCol hFC (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    _=T.card:=by rw[hTC,Nat.cast_mul,mul_comm]
    _ ≤ (D.P.card:ℝ)*M:=hTC'
    _ ≤ L*(k:ℝ)*F.P.card:=by change (D.P.card:ℝ)*M ≤ L*(k:ℝ)*P'.card; rw[show L*(k:ℝ)*P'.card=L*(P'.card:ℝ)*k by ring]; exact hMass

end
end R532.OS29
