module
public import R532.ActualWWLiftCoarseSelection

@[expose] public section
namespace R532.OS29
open Set Finset
open scoped Classical Topology BigOperators
noncomputable section
set_option maxHeartbeats 8000000

def wwStepOneLoss {n M:ℕ}{s A C:ℝ}(D:NiceConfig n s A C M):ℝ:=
  4*((Nat.log 2 D.P.card:ℝ)+1)*((Nat.log 2 D.used.card:ℝ)+1)

def wwStepOneColumnLoss {n M:ℕ}{s A C:ℝ}(D:NiceConfig n s A C M):ℝ:=
  2*((Nat.log 2 D.used.card:ℝ)+1)

theorem wwRowCoarse_mono {ρ d β B B':ℝ}{W:Finset TubeLabel}(hρ:0 ≤ ρ)(hB:B≤B')
    (h:wwRowCoarse ρ d β B W):wwRowCoarse ρ d β B' W:=by
  intro a r hr
  exact (h a r hr).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hB (Real.rpow_nonneg (hρ.trans hr) _)) (Nat.cast_nonneg _))

/-- Actual lifted rows within each original near-parallel parent.
Uniform global loss only uses the number of original labels.
Every retained horizontal block has positive fine mass with the
selected common terminal leaf cardinality as its reference. -/
theorem ww_actual_step_one_lift {m N M:ℕ}{s A C t K β Γ ρ β₀ B L c e:ℝ}
    {D:NiceConfig (m*N) s A C M}(H:WWUniformGridShade D){b:ℕ}(hb:b ≤ N)
    (hC:0 ≤ C)(hβ:0 ≤ β)(hΓ:0 < Γ)(hβ₀:0 ≤ β₀)(hβ₀₁:β₀ ≤ 1)(hB:0 ≤ B)(hL:0 ≤ L)(hc:0 < c)
    (hMass:(M:ℝ) ≤ L*wwLeafProduct H.g N)
    (hKT:wwPointKT (delta (m*N)) t K D.P)
    (hRow:∀p∈D.P,wwRowCoarse ρ (delta (m*N)) β₀ B (D.rows p))
    (hGamma:∀p∈H.P,∀a r:ℝ,delta (m*b) ≤ r → r ≤ 1 →
      (((wwNodeSet (2^m) (H.S p) (N-b)).filter (fun i:ℕ=>|delta (m*b)*(i:ℝ)-a| ≤ r)).card:ℝ) ≤ Γ*(r/delta (m*b))^β)
    (hRec:∀k:ℕ,0 < k → ∀E:NiceConfig (m*b) 0 1 (C+2) k,
      wwPointKT (delta (m*b)) t K E.P →
      (∀p∈E.P,wwRowKT (delta (m*b)) β Γ (E.rows p)) →
      (∀p∈E.P,wwRowCoarse (max ρ (delta (m*b))) (delta (m*b)) β₀ (2*B*L*wwStepOneLoss D) (E.rows p)) →
      c*(delta (m*b))^e*wwIncidenceQuantity (delta (m*b)) t Γ k E.P.card ≤ (E.U.card:ℝ)):
    let n:=m*(N-b)
    let l:=m*b
    let μ:=wwStepOneColumnLoss D/(c*(delta l)^e)*
      Real.sqrt (Γ*wwStepOneLoss D/((H.coarseCard b:ℝ)*(delta l)^t))
    ∃Y:GridPoint→Finset TubeLabel,
      (∀p∈H.P,Y p⊆H.rows p) ∧
      (wwLeafProduct H.g N:ℝ)*H.P.card ≤
        (2*(C+2)+1)*wwStepOneLoss D*(∑p∈H.P,((Y p).card:ℝ)) ∧
      (∀p∈H.P,∀T∈Y p,(wwLeafProduct H.g (N-b):ℝ) ≤ (2*(C+2)+1)*
        (((Y p).filter (fun U=>(coarseLabel n U).1=(coarseLabel n T).1)).card:ℝ)) ∧
      (∀q:GridPoint,∀v:TubeLabel,
        ((H.P.filter (fun p=>coarseLabel l p=q∧∃T∈Y p,localTube n l q T=v)).card:ℝ) ≤ μ):=by
  intro n l μ
  let P:=H.P.image (coarseLabel l)
  let R:=fun q=>pointFiber l H.P q
  let K₀:=wwLeafProduct H.g (N-b)
  let M₀:=H.coarseCard b
  let L₀:=2*(C+2)+1
  have hK₀:0 < (K₀:ℝ):=by exact_mod_cast wwLeafProduct_pos H.g (N-b)
  have hM₀:0 < M₀:=H.coarse_pos hb
  have hM₀R:0 < (M₀:ℝ):=by exact_mod_cast hM₀
  have hL₀:0 < L₀:=by dsimp[L₀];linarith
  have hLoss:0 < wwStepOneLoss D:=by unfold wwStepOneLoss;positivity
  have hJ:0 < wwStepOneColumnLoss D:=by unfold wwStepOneColumnLoss;positivity
  have hρ:0 ≤ max ρ (delta l):=(delta_pos l).le.trans (le_max_right _ _)
  have hCd:0 < c*(delta l)^e:=mul_pos hc (Real.rpow_pos_of_pos (delta_pos l) _)
  have hμ:0 ≤ μ:=mul_nonneg (div_nonneg hJ.le hCd.le) (Real.sqrt_nonneg _)
  have hLocal:∀q∈P,∃Y:GridPoint→Finset TubeLabel,
      (∀p∈R q,Y p⊆H.rows p)∧
      (wwLeafProduct H.g N:ℝ)*(R q).card ≤ L₀*wwStepOneLoss D*(∑p∈R q,((Y p).card:ℝ))∧
      (∀p∈R q,∀T∈Y p,(K₀:ℝ) ≤ L₀*(((Y p).filter (fun U=>(coarseLabel n U).1=(coarseLabel n T).1)).card:ℝ)) ∧
      ∀v:TubeLabel,(((R q).filter (fun p=>∃T∈Y p,localTube n l q T=v)).card:ℝ) ≤ μ:=by
    intro q hq
    let f:=localTube n l q
    have hRf:∀p∈R q,p∈H.P∧coarseLabel l p=q:=fun p hp=>Finset.mem_filter.mp hp
    obtain ⟨E,hEP,hCard,hUsed,hEKT,hER,hEC,hEF⟩:=ww_actual_near_parallel_coarse H hb hC hβ hΓ.le
      hβ₀ hβ₀₁ hB hL hMass hKT hRow hGamma q hq
    have hECard:E.P.card ≤ D.P.card:=hCard.le.trans (Finset.card_le_card (fun p hp=>H.P_sub (hRf p hp).1))
    have hEU:E.used⊆D.used.image f:=by
      intro v hv
      obtain ⟨p,hp,hv⟩:=Finset.mem_biUnion.mp hv
      rw[hEP] at hp
      obtain ⟨z,hz,rfl⟩:=Finset.mem_image.mp hp
      obtain ⟨T,hT,rfl⟩:=Finset.mem_image.mp ((hEF z hz).1 hv)
      obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hT
      exact Finset.mem_image_of_mem _ (Finset.mem_biUnion.mpr ⟨z,H.P_sub (hRf z hz).1,H.F_mem z (hRf z hz).1 i hi⟩)
    have hUcard:E.used.card ≤ D.used.card:=(Finset.card_le_card hEU).trans Finset.card_image_le
    have hLogP:(Nat.log 2 E.P.card:ℝ) ≤ Nat.log 2 D.P.card:=by exact_mod_cast Nat.log_mono_right hECard
    have hLogU:(Nat.log 2 E.used.card:ℝ) ≤ Nat.log 2 D.used.card:=by exact_mod_cast Nat.log_mono_right hUcard
    have hL':wwStepOneLoss E ≤ wwStepOneLoss D:=by
      unfold wwStepOneLoss
      gcongr
    have hJ':wwStepOneColumnLoss E ≤ wwStepOneColumnLoss D:=by
      unfold wwStepOneColumnLoss
      linarith
    have hRec':∀k:ℕ,0 < k → ∀F:NiceConfig l 0 1 (C+2) k,
        wwPointKT (delta l) t K F.P →
        (∀p∈F.P,wwRowKT (delta l) β Γ (F.rows p)) →
        (∀p∈F.P,wwRowCoarse (max ρ (delta l)) (delta l) β₀ (2*B*L*wwStepOneLoss E) (F.rows p)) →
        c*(delta l)^e*wwIncidenceQuantity (delta l) t Γ k F.P.card ≤ (F.U.card:ℝ):=by
      intro k hk F hF1 hF2 hF3
      exact hRec k hk F hF1 hF2 (fun p hp=>wwRowCoarse_mono hρ
        (mul_le_mul_of_nonneg_left hL' (by positivity)) (hF3 p hp))
    obtain ⟨k,z,hk,hz,F,hFP,hFR,hRet,hFCol,hZ⟩:=ww_actual_near_parallel_multiplicity E hM₀ hΓ hc hρ
      (show 0 ≤ 2*B*L by positivity) hEKT hER hEC hRec'
    have hInj:Set.InjOn (localLabel l) (↑(R q):Set GridPoint):=fun p hp z hz he=>
      localLabel_injective ((hRf p hp).2.trans (hRf z hz).2.symm) he
    obtain ⟨Y,hY,hYMass,hYFine,hYCol⟩:=ww_actual_lift_coarse_selection hK₀ hL₀.le (R q) H.rows f E F hEP
      hInj hFP hFR (fun p hp T hT=>(hEF p hp).2 T hT)
    have hRetR:((R q).card:ℝ)*M₀ ≤ wwStepOneLoss E*(F.P.card:ℝ)*k:=by
      rw[←hCard];unfold wwStepOneLoss
      exact_mod_cast hRet
    have hMassY:(wwLeafProduct H.g N:ℝ)*(R q).card ≤ L₀*wwStepOneLoss D*(∑p∈R q,((Y p).card:ℝ)):=by
      calc
        _=(K₀:ℝ)*((R q).card*M₀):=by
          dsimp[K₀,M₀]
          rw[H.coarse_mass hb,Nat.cast_mul]
          ring
        _ ≤ (K₀:ℝ)*(wwStepOneLoss E*(F.P.card:ℝ)*k):=mul_le_mul_of_nonneg_left hRetR hK₀.le
        _=wwStepOneLoss E*((K₀:ℝ)*k*F.P.card):=by ring
        _ ≤ wwStepOneLoss E*(L₀*(∑p∈R q,((Y p).card:ℝ))):=mul_le_mul_of_nonneg_left hYMass (by unfold wwStepOneLoss;positivity)
        _ ≤ wwStepOneLoss D*(L₀*(∑p∈R q,((Y p).card:ℝ))):=mul_le_mul_of_nonneg_right hL' (by positivity)
        _=_:=by ring
    have hZ':(z:ℝ) ≤ μ:=by
      refine hZ.trans ?_
      change wwStepOneColumnLoss E/(c*(delta l)^e)*Real.sqrt (Γ*wwStepOneLoss E/((M₀:ℝ)*(delta l)^t)) ≤ _
      apply mul_le_mul
      · exact div_le_div_of_nonneg_right hJ' hCd.le
      · exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hL' hΓ.le) (mul_nonneg hM₀R.le (Real.rpow_nonneg (delta_pos l).le _)))
      · exact Real.sqrt_nonneg _
      · exact div_nonneg hJ.le hCd.le
    refine ⟨Y,hY,hMassY,?_,?_⟩
    · intro p hp T hT
      have hs:(Y p).filter (fun U=>f U=f T)⊆(Y p).filter (fun U=>(coarseLabel n U).1=(coarseLabel n T).1):=by
        intro U hU
        obtain ⟨hU,he⟩:=Finset.mem_filter.mp hU
        refine Finset.mem_filter.mpr ⟨hU,?_⟩
        change (f U).1=(f T).1
        exact congrArg Prod.fst he
      have hC':(((Y p).filter (fun U=>f U=f T)).card:ℝ) ≤ (((Y p).filter (fun U=>(coarseLabel n U).1=(coarseLabel n T).1)).card:ℝ):=by exact_mod_cast Finset.card_le_card hs
      exact (hYFine p hp T hT).trans (mul_le_mul_of_nonneg_left hC' hL₀.le)
    · intro v
      by_cases hv:v∈F.used
      · have hB':(((R q).filter (fun p=>∃T∈Y p,f T=v)).card:ℝ) ≤ z:=by exact_mod_cast (hYCol v).trans (hFCol v hv)
        exact hB'.trans hZ'
      · have hEmpty:fiber F.P F.rows v=∅:=by
          apply Finset.eq_empty_iff_forall_notMem.mpr
          intro p hp
          simp only [fiber,Finset.mem_filter] at hp
          exact hv (Finset.mem_biUnion.mpr ⟨p,hp.1,hp.2⟩)
        have H':=hYCol v
        rw[hEmpty,Finset.card_empty] at H'
        exact (by exact_mod_cast H' : (_:ℝ) ≤ 0).trans hμ
  let Yq:=fun q:GridPoint=>if hq:q∈P then (hLocal q hq).choose else fun _=>∅
  have hYq:∀q∈P,
      (∀p∈R q,Yq q p⊆H.rows p)∧
      (wwLeafProduct H.g N:ℝ)*(R q).card ≤ L₀*wwStepOneLoss D*(∑p∈R q,((Yq q p).card:ℝ))∧
      (∀p∈R q,∀T∈Yq q p,(K₀:ℝ) ≤ L₀*(((Yq q p).filter (fun U=>(coarseLabel n U).1=(coarseLabel n T).1)).card:ℝ)) ∧
      ∀v:TubeLabel,(((R q).filter (fun p=>∃T∈Yq q p,localTube n l q T=v)).card:ℝ) ≤ μ:=by
    intro q hq
    simpa only [Yq,dif_pos hq] using (hLocal q hq).choose_spec
  let Y:=fun p:GridPoint=>Yq (coarseLabel l p) p
  have hEq:∀q∈P,∀p∈R q,Y p=Yq q p:=by
    intro q hq p hp
    dsimp[Y]
    rw[(Finset.mem_filter.mp hp).2]
  refine ⟨Y,?_,?_,?_,?_⟩
  · intro p hp
    exact (hYq (coarseLabel l p) (Finset.mem_image_of_mem _ hp)).1 p (Finset.mem_filter.mpr ⟨hp,rfl⟩)
  · have hPC:H.P.card=∑q∈P,(R q).card:=Finset.card_eq_sum_card_image (coarseLabel l) H.P
    have hSum:(∑q∈P,∑p∈R q,((Y p).card:ℝ))=∑p∈H.P,((Y p).card:ℝ):=
      Finset.sum_fiberwise_of_maps_to (fun p hp=>Finset.mem_image_of_mem _ hp) _
    calc
      _=∑q∈P,(wwLeafProduct H.g N:ℝ)*(R q).card:=by rw[←Finset.mul_sum,←Nat.cast_sum,←hPC]
      _ ≤ ∑q∈P,L₀*wwStepOneLoss D*(∑p∈R q,((Y p).card:ℝ)):=by
        apply Finset.sum_le_sum
        intro q hq
        rw[Finset.sum_congr rfl (fun p hp=>congrArg (fun U:Finset TubeLabel=>(U.card:ℝ)) (hEq q hq p hp))]
        exact (hYq q hq).2.1
      _=_:=by rw[←Finset.mul_sum,hSum]
  · intro p hp T hT
    exact (hYq (coarseLabel l p) (Finset.mem_image_of_mem _ hp)).2.2.1 p (Finset.mem_filter.mpr ⟨hp,rfl⟩) T hT
  · intro q v
    by_cases hq:q∈P
    · have he:H.P.filter (fun p=>coarseLabel l p=q∧∃T∈Y p,localTube n l q T=v)=
        (R q).filter (fun p=>∃T∈Yq q p,localTube n l q T=v):=by
        ext p
        simp only [R,pointFiber,Finset.mem_filter]
        constructor
        · rintro ⟨hp,he,hT⟩;rw[hEq q hq p (Finset.mem_filter.mpr ⟨hp,he⟩)] at hT;exact ⟨⟨hp,he⟩,hT⟩
        · rintro ⟨⟨hp,he⟩,hT⟩;rw[←hEq q hq p (Finset.mem_filter.mpr ⟨hp,he⟩)] at hT;exact ⟨hp,he,hT⟩
      rw[he]
      exact (hYq q hq).2.2.2 v
    · have he:H.P.filter (fun p=>coarseLabel l p=q∧∃T∈Y p,localTube n l q T=v)=∅:=by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro p hp
        obtain ⟨hp,he,_⟩:=Finset.mem_filter.mp hp
        exact hq (Finset.mem_image.mpr ⟨p,hp,he⟩)
      rw[he,Finset.card_empty,Nat.cast_zero]
      exact hμ

end
end R532.OS29
